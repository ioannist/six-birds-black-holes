import SixBirdsBH.Closure.Smoothness.MatchedPortReadouts
import SixBirdsBH.Closure.Smoothness.SelectiveReadout

/-! Primitive replacements for the actual readout. Finite spectral
components may carry arbitrary complementary vectors. The bound is
independent of how many sectors are present at a cutoff. -/
noncomputable section
open scoped InnerProductSpace
namespace SixBirdsBH.Closure.Smoothness.CalibratedPulses
open FieldPortCalibration SelectiveReadout
set_option maxHeartbeats 900000

def phase (a : ℝ) : ℂ := Complex.exp (a * Complex.I)
theorem phase_one (a : ℝ) : ‖phase a‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem phase_error {a b : ℝ} (h : |a| ≤ b/2) (hb : b ≤ 1) :
    ‖phase a - 1‖ ≤ b := by
  have he : ‖(a:ℂ) * Complex.I‖ = |a| := by simp
  have hp := Complex.norm_exp_sub_one_le (x := (a:ℂ) * Complex.I)
    (by rw [he]; linarith)
  rw [he] at hp
  exact hp.trans (by linarith)

theorem timing {a t b : ℝ} (ha : |a| * |t| ≤ b/2) (hb : b ≤ 1) :
    ‖phase (a*t) - 1‖ ≤ b := phase_error (by rw [abs_mul]; exact ha) hb

def periods (b : ℝ) : ℕ := 4 * (⌈1/b⌉₊ + 1)

theorem period_budget {b : ℝ} (hb : 0 < b) :
    0 < periods b ∧ 4 ∣ periods b ∧ Real.pi / (4 * (periods b:ℝ)) ≤ b/2 := by
  have h : 0 < periods b := by unfold periods; omega
  have h1 := (div_le_iff₀ hb).mp (Nat.le_ceil (1/b))
  refine ⟨h,dvd_mul_right _ _,(div_le_iff₀ (by positivity)).mpr ?_⟩
  unfold periods
  push_cast
  nlinarith [Real.pi_lt_four]

def residual (n j : ℕ) (b : ℝ) (s : Bool) : ℝ :=
  if n=j then 0 else
    let a := phaseShift ((n:ℝ)-j) (periods b)
    if s then a else -a

theorem every_selector (n j : ℕ) (s : Bool) {b : ℝ} (hb : 0 < b) (hu : b ≤ 1) :
    ‖phase (residual n j b s) - 1‖ ≤ b := by
  apply phase_error _ hu
  by_cases hn : n=j
  · simp [residual,hn]; positivity
  · have hq := period_budget hb
    have hh := uniform_phase_bound _ (periods b) (by exact_mod_cast hq.1)
      (integer_detuning_gap n j hn)
    cases s <;> simpa [residual,hn,abs_of_nonneg hh.1] using hh.2.trans hq.2.2

/-- An independent faithful copy target. Its two weights are implemented
by a finite positive thermal splitting. The error concerns the whole
unconditional output of the unchanged suffix. -/
def flip (b : ℝ) := b/4

theorem thermal {b : ℝ} (hb : 0 < b) (hu : b ≤ 1) :
    0 < flip b ∧ flip b < 1/2 ∧
    ∃ d : ℝ, 0 < d ∧ 1/(1+Real.exp d) = flip b := by
  have hd : 0 < flip b := by unfold flip; positivity
  have ht : flip b < 1/2 := by unfold flip; linarith
  have hs : 1 < (1-flip b)/flip b := (one_lt_div hd).mpr (by linarith)
  refine ⟨hd,ht,Real.log ((1-flip b)/flip b),Real.log_pos hs,?_⟩
  rw [Real.exp_log (by linarith : 0 < (1-flip b)/flip b)]
  field_simp
  ring

def mixture (δ x y : ℝ) := (1-δ)*x + δ*y

theorem copy (x y δ b : ℝ) (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hd : 0 ≤ δ) (hu : δ ≤ b) :
    |mixture δ x y - x| ≤ 2*b := by
  rw [show mixture δ x y - x = δ*(y-x) by unfold mixture; ring,
    abs_mul,abs_of_nonneg hd]
  have h := abs_sub y x
  nlinarith [mul_le_mul_of_nonneg_left (h.trans (add_le_add hy hx)) hd]

variable {H J : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [Fintype J] [DecidableEq J]

def packet (w : J → ℂ) (v : J → H) := ∑ i, w i • v i

omit [DecidableEq J] in
theorem sectors (w : J → ℂ) (v : J → H) (ho : ∀ i j, i ≠ j → ⟪v i,v j⟫_ℂ = 0) :
    ‖packet w v‖ ^ 2 = ∑ i, ‖w i‖ ^ 2 * ‖v i‖ ^ 2 := by
  rw [@norm_sq_eq_re_inner ℂ,packet,sum_inner, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_sum,Finset.sum_eq_single i]
  · rw [← norm_sq_eq_re_inner, norm_smul,mul_pow]
  · intro j _ hj
    rw [inner_smul_left,inner_smul_right,ho i j (Ne.symm hj),mul_zero,mul_zero]
  · simp

theorem rotated (w : J → ℂ) (v : J → H) (ho : ∀ i j, i ≠ j → ⟪v i,v j⟫_ℂ = 0)
    (hn : ∑ j, ‖v j‖ ^ 2 = 1) (hw : ∀ j, ‖w j‖ = 1) :
    ‖packet w v‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  simp [sectors w v ho,hw,hn]

theorem deviation (w : J → ℂ) (v : J → H) (ho : ∀ i j, i ≠ j → ⟪v i,v j⟫_ℂ = 0)
    (hn : ∑ j, ‖v j‖ ^ 2 = 1) {b : ℝ} (hb : 0 ≤ b) (hw : ∀ j, ‖w j-1‖ ≤ b) :
    ‖packet w v - packet (fun _ => 1) v‖ ≤ b := by
  have he : packet w v - packet (fun _ => 1) v = packet (fun j => w j-1) v := by
    simp [packet, sub_smul, Finset.sum_sub_distrib]
  rw [he]
  apply le_of_sq_le_sq _ hb
  rw [sectors _ _ ho]
  apply le_trans (b := ∑ i, b^2 * ‖v i‖^2)
  · exact Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hw i) 2) (sq_nonneg _)
  · rw [← Finset.mul_sum,hn,mul_one]

theorem test_loss (T : H →L[ℂ] H) (hT : ‖T‖ ≤ 1)
    (x y : H) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) {b : ℝ} (hd : ‖x-y‖ ≤ b) :
    |(⟪x,T x⟫_ℂ).re - (⟪y,T y⟫_ℂ).re| ≤ 2*b := by
  have hu : ‖x+y‖ ≤ 2 := by simpa [hx,hy,one_add_one_eq_two] using norm_add_le x y
  have hm := mul_le_mul hd hu (norm_nonneg _) ((norm_nonneg _).trans hd)
  have hyx := vector_bound y x T hT
  rw [norm_sub_rev,add_comm y x] at hyx
  exact abs_le.mpr ⟨by linarith, by linarith [vector_bound x y T hT]⟩

#print axioms phase_one
#print axioms phase_error
#print axioms timing
#print axioms period_budget
#print axioms every_selector
#print axioms thermal
#print axioms copy
#print axioms sectors
#print axioms rotated
#print axioms deviation
#print axioms test_loss
end SixBirdsBH.Closure.Smoothness.CalibratedPulses
