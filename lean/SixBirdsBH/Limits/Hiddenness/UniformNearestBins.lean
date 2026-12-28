import SixBirdsBH.Limits.Hiddenness.CatalogueIidReturn
import Mathlib.NumberTheory.Real.Irrational

/-! A single open-bin radius for every critical clock at fixed precision.
The signed normalized floor is translated back to the original nearest-up
index only after both the mean drift and the native error have been paid. -/
noncomputable section
open Filter
open scoped Topology
namespace SixBirdsBH.Limits.Hiddenness.UniformNearestBins
open NativeNearestGrid

def center (g : ℕ) : ℝ := 1 + 1/(2:ℝ)^g
def coord (j : ℕ) (x : ℝ) : ℝ := (j:ℝ)*(-Real.log x / Real.log 2)+1/2
def label (j : ℕ) (x : ℝ) : ℤ := ⌊coord j x⌋

theorem no_tie (j : ℕ) (p : ℚ) (hp : 0 < (p:ℝ)) (k : ℤ) :
    coord j p ≠ k := by
  intro h
  have hh : (j:ℝ) * Real.log (p:ℝ) + (k:ℝ) * Real.log 2 = Real.log 2 / 2 := by
    have hl := Real.log_pos (by norm_num : (1:ℝ) < 2)
    unfold coord at h
    field_simp at h
    linarith
  have he : (p:ℝ)^j * (2:ℝ)^k = Real.sqrt 2 := by
    apply Real.log_injOn_pos (by rw [Set.mem_Ioi]; positivity) (by rw [Set.mem_Ioi]; positivity)
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_zpow,
      Real.log_sqrt (by norm_num)]
    exact hh
  apply irrational_sqrt_two.ne_rat (p^j * (2:ℚ)^k)
  push_cast
  exact he.symm

theorem local_cell (j : ℕ) (p : ℚ) (hp : 0 < (p:ℝ)) :
    ∃ r : ℝ, 0 < r ∧ ∀ x : ℝ, |x-p| < r → 0 < x ∧ label j x = label j p := by
  have hlo : (⌊coord j p⌋:ℝ) < coord j p :=
    lt_of_le_of_ne (Int.floor_le _) (Ne.symm (no_tie j p hp _))
  have hf : ContinuousAt (coord j) (p:ℝ) := by
    unfold coord
    fun_prop (disch := positivity)
  have he := hf.eventually (Ioo_mem_nhds hlo (Int.lt_floor_add_one (coord j p)))
  obtain ⟨r,hr,hd⟩ := Metric.eventually_nhds_iff.mp
    (he.and (eventually_gt_nhds hp))
  refine ⟨r,hr,fun x hx => ?_⟩
  have ht := hd (y:=x) (by rwa [Real.dist_eq])
  exact ⟨ht.2,Int.floor_eq_iff.mpr ⟨ht.1.1.le, ht.1.2⟩⟩

private theorem finite_head (j G : ℕ) :
    ∃ r : ℝ, 0 < r ∧ ∀ g < G, ∀ x : ℝ,
      |x - center g| < r → 0 < x ∧ label j x = label j (center g) := by
  induction G with
  | zero => exact ⟨1,by norm_num, by intro g hg; omega⟩
  | succ G ih =>
    obtain ⟨s,hs,h⟩ := ih
    obtain ⟨r,hr,hg⟩ := local_cell j (1+1/(2:ℚ)^G) (by positivity)
    push_cast at hg
    refine ⟨min s r, lt_min hs hr, fun g hle x hx => ?_⟩
    rw [lt_min_iff] at hx
    by_cases he : g = G
    · subst g
      exact hg x hx.2
    exact h g (by omega) x hx.1

def Margin (j : ℕ) (q : ℝ) : Prop :=
  ∀ (g : ℕ) (x : ℝ), |x-center g| < 2*q → 0 < x ∧ label j x = label j (center g)

theorem uniform (j : ℕ) : ∃ q : ℝ, 0 < q ∧ Margin j q := by
  obtain ⟨s,hs,h⟩ := local_cell j 1 (by norm_num)
  norm_num only [Rat.cast_one] at h
  have hlim : Tendsto center atTop (𝓝 1) := by
    have h0 : Tendsto (fun n : ℕ => (1/2:ℝ)^n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    unfold center
    simpa [div_pow] using (tendsto_const_nhds (x:=(1:ℝ))).add h0
  obtain ⟨G,hG⟩ := eventually_atTop.1 ((Metric.tendsto_nhds.mp hlim) (s/2) (by positivity))
  obtain ⟨r,hr,hr'⟩ := finite_head j G
  let q := min r (s/2) / 2
  have hq : 0 < q := by unfold q; positivity
  have hqr : 2*q ≤ r := by unfold q; linarith [min_le_left r (s/2)]
  have hqs : 2*q ≤ s/2 := by unfold q; linarith [min_le_right r (s/2)]
  refine ⟨q,hq,fun g x hx => ?_⟩
  rcases lt_or_ge g G with hg|hg
  · exact hr' g hg x (hx.trans_le hqr)
  have hc := hG g hg
  rw [Real.dist_eq] at hc
  have hy : |x - 1| < s := by
    have := abs_sub_le x (center g) 1
    linarith
  exact ⟨(h x hy).1, (h x hy).2.trans (h _ (by linarith : |center g - 1| < s)).2.symm⟩

theorem translate (j k : ℕ) (p : ℝ) (hp : 0 < (2:ℝ)^k*p) :
    nearestGridIndex j (-Real.log p / Real.log 2) =
      (label j ((2:ℝ)^k*p) + (↑(j*k):ℤ)).toNat := by
  have hp0 : p ≠ 0 := by intro h; simp [h] at hp
  have he : (j:ℝ)*(-Real.log p / Real.log 2)+1/2 = coord j ((2:ℝ)^k*p) + (↑(j*k):ℝ) := by
    unfold coord
    rw [Real.log_mul (by positivity) hp0, Real.log_pow]
    have hl := Real.log_pos (by norm_num : (1:ℝ) < 2)
    push_cast
    field_simp
    ring
  rw [nearestGridIndex, ← Int.floor_toNat, he, Int.floor_add_natCast]
  rfl

theorem same {j g k : ℕ} {q p μ : ℝ} (hq : 0 < q) (h : Margin j q)
    (hc : |(2:ℝ)^k*μ - center g| ≤ q) (hp : |p-μ| < q/(2:ℝ)^k) :
    nearestGridIndex j (-Real.log p / Real.log 2) =
      nearestGridIndex j (-Real.log μ / Real.log 2) := by
  have hd : |(2:ℝ)^k*p - (2:ℝ)^k*μ| < q := by
    rw [← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < (2:ℝ)^k), mul_comm]
    exact (lt_div_iff₀ (by positivity)).mp hp
  have h1 := h g ((2:ℝ)^k*p) (by linarith [abs_sub_le ((2:ℝ)^k*p) ((2:ℝ)^k*μ) (center g)])
  have h2 := h g ((2:ℝ)^k*μ) (by linarith)
  rw [translate j k _ h1.1, translate j k _ h2.1, h1.2, h2.2]

#print axioms no_tie
#print axioms local_cell
#print axioms uniform
#print axioms translate
#print axioms same
end SixBirdsBH.Limits.Hiddenness.UniformNearestBins
