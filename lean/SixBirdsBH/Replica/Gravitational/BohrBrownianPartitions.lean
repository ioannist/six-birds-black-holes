import SixBirdsBH.Replica.Gravitational.BohrRrvComparison
import Mathlib.Algebra.Order.Floor.Semiring

noncomputable section
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology
namespace SixBirdsBH.Replica.Gravitational.BohrRrvComparison

private def gridLast (p : ℕ) := 2^p-1
private def gridCount (p : ℕ) := gridLast p+1

private theorem grid_count_eq (p : ℕ) : gridCount p = 2^p :=
  Nat.sub_add_cancel (Nat.succ_le_of_lt (by positivity : 0 < (2:ℕ)^p))

private theorem grid_count_pos (p : ℕ) : 0 < gridCount p := Nat.succ_pos _

private def mesh (p : ℕ) : ℝ := 2/(gridCount p:ℝ)
private def gridPoint (p : ℕ) (k : ℕ) := (k:ℝ)*mesh p
private def gridTime (p : ℕ) (i : Fin (gridLast p+1)) := gridPoint p (i.val+1)

private theorem mesh_pos (p : ℕ) : 0 < mesh p :=
  div_pos two_pos (by exact_mod_cast grid_count_pos p)

private theorem gridPoint_nonneg (p k : ℕ) : 0 ≤ gridPoint p k :=
  mul_nonneg (Nat.cast_nonneg _) (mesh_pos p).le

private theorem gridPoint_monotone (p : ℕ) : Monotone (gridPoint p) :=
  fun _ _ h => mul_le_mul_of_nonneg_right (by exact_mod_cast h) (mesh_pos p).le

private theorem gridPoint_last (p : ℕ) : gridPoint p (gridCount p) = 2 := by
  have h : (gridCount p:ℝ) ≠ 0 := by exact_mod_cast (grid_count_pos p).ne'
  unfold gridPoint mesh
  field_simp [h]

private theorem grid_nested : Monotone (fun p => range (gridTime p)) := by
  intro p q hpq
  rintro _ ⟨i,rfl⟩
  let k := (i.val+1)*2^(q-p)
  have hk : 0 < k := by unfold k; positivity
  have hkp : k ≤ gridCount q := by
    have hb : i.val+1 ≤ gridCount p := i.isLt
    rw [grid_count_eq,← Nat.add_sub_of_le hpq, pow_add]
    exact Nat.mul_le_mul_right _ (grid_count_eq p ▸ hb)
  let j : Fin (gridLast q+1) := ⟨k-1, by change k-1 < gridCount q; omega⟩
  refine ⟨j,?_⟩
  have hj : j.val+1 = k := Nat.sub_add_cancel hk
  have hs : (2:ℝ)^(q-p) ≠ 0 := pow_ne_zero _ two_ne_zero
  rw [gridTime,gridTime,hj]
  unfold gridPoint mesh k
  have hpow : (2:ℕ)^q = 2^p*2^(q-p) := by rw [← pow_add,Nat.add_sub_of_le hpq]
  rw [grid_count_eq q,grid_count_eq p,hpow]
  push_cast
  field_simp [hs,pow_ne_zero p two_ne_zero]

private theorem grid_dense : Icc (0:ℝ) 2 ⊆ closure (⋃ p, range (gridTime p)) := by
  intro x hx
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨p,hp⟩ := pow_unbounded_of_one_lt (2/ε) (by norm_num : (1:ℝ)<2)
  have hm : 0 < (gridCount p:ℝ) := by exact_mod_cast grid_count_pos p
  have hmesh : mesh p < ε := by
    rw [mesh,div_lt_iff₀ hm,mul_comm]
    apply (div_lt_iff₀ hε).mp
    rwa [grid_count_eq,Nat.cast_pow,Nat.cast_ofNat]
  let z := x/mesh p
  have hz : 0 ≤ z := div_nonneg hx.1 (mesh_pos p).le
  have hzmax : z ≤ (gridCount p:ℝ) := (div_le_iff₀ (mesh_pos p)).mpr
    (by change x ≤ gridPoint p (gridCount p); rw [gridPoint_last]; exact hx.2)
  let k := max 1 (⌈z⌉₊)
  have hk : 0 < k := (show 0 < 1 by decide).trans_le (le_max_left _ _)
  have hkmax : k ≤ gridCount p := max_le (grid_count_pos p) (Nat.ceil_le.mpr hzmax)
  let j : Fin (gridLast p+1) := ⟨k-1, by change k-1 < gridCount p; omega⟩
  refine ⟨gridTime p j,mem_iUnion.mpr ⟨p,mem_range_self j⟩,?_⟩
  have hj : j.val+1 = k := Nat.sub_add_cancel hk
  have hbelow : z ≤ (k:ℝ) := (Nat.le_ceil z).trans (by exact_mod_cast le_max_right 1 ⌈z⌉₊)
  have habove : (k:ℝ) ≤ z+1 := by
    change ((max 1 ⌈z⌉₊ : ℕ):ℝ) ≤ z+1
    push_cast
    exact max_le (by linarith) (Nat.ceil_lt_add_one hz).le
  have hmul : z*mesh p = x := div_mul_cancel₀ _ (mesh_pos p).ne'
  have h₀ := mul_le_mul_of_nonneg_right hbelow (mesh_pos p).le
  have h₁ := mul_le_mul_of_nonneg_right habove (mesh_pos p).le
  rw [hmul] at h₀
  rw [add_mul,hmul,one_mul] at h₁
  rw [gridTime,hj,Real.dist_eq]
  change |x-(k:ℝ)*mesh p| < ε
  rw [abs_of_nonpos (sub_nonpos.mpr h₀)]
  linarith

private theorem sum_grid_steps {m : ℕ} (f : ℕ → ℝ) (j : Fin m) :
    ∑ i ∈ Finset.Iic j, (f (i.val+1)-f i.val) = f (j.val+1)-f 0 := by
  calc _ = ∑ k ∈ (Finset.Iic j).map Fin.valEmbedding, (f (k+1)-f k) := by
         rw [Finset.sum_map]
         rfl
       _ = _ := by
         rw [Fin.map_valEmbedding_Iic,← Nat.range_succ_eq_Iic,Finset.sum_range_sub]

/-- The Brownian definition supplies the exact finite partitions needed
by the hard-clipping tube estimate. The endpoint change of measure is
derived on those partitions by the existing Gaussian tilt proof. -/
theorem standard_brownian_tube {Ω : Type} [MeasurableSpace Ω]
    (μ : ProbabilityMeasure Ω) (B : ℝ → Ω → ℝ) (hB : StandardBrownian (μ : Measure Ω) B) :
    ENNReal.ofReal (Real.exp (-430))/9 ≤ (μ : Measure Ω) {ω |
      ∀ t ∈ Icc (0:ℝ) 2, |B t ω+20*t| ≤ 3/2} := by
  let β (t : ℝ) (ω : Ω) := B (max 0 t) ω-B 0 ω
  have hb (t : ℝ) (ht : 0 ≤ t) (ω : Ω) : β t ω = B t ω-B 0 ω := by simp [β,ht]
  have hPath (ω : Ω) : Continuous (fun t => β t ω) := by
    unfold β
    exact ((hB.continuous_paths ω).comp_continuous (continuous_const.max continuous_id)
      (fun x => le_max_left 0 x)).sub continuous_const
  have hMeas (t : ℝ) : Measurable (β t) := (hB.measurable_eval _).sub (hB.measurable_eval _)
  have hTerminal : (μ : Measure Ω).map (β 2) = gaussianReal 0 2 := by
    simpa [β,max_eq_right (by norm_num : (0:ℝ) ≤ 2)] using hB.increments 0 2 le_rfl (by norm_num)
  let v (p : ℕ) (_ : Fin (gridLast p+1)) := Real.toNNReal (mesh p)
  let inc (p : ℕ) (ω : Ω) (i : Fin (gridLast p+1)) := B (gridPoint p (i.val+1)) ω-B (gridPoint p i.val) ω
  have hInc (p : ℕ) (i : Fin (gridLast p+1)) : Measurable (fun ω => inc p ω i) :=
    (hB.measurable_eval _).sub (hB.measurable_eval _)
  have hf (p : ℕ) (i : Fin (gridLast p+1)) : (μ : Measure Ω).map (fun ω => inc p ω i) = gaussianReal 0 (v p i) := by
    have H := hB.increments (gridPoint p i.val) (gridPoint p (i.val+1))
      (gridPoint_nonneg p _) (gridPoint_monotone p (Nat.le_succ _))
    have he : gridPoint p (i.val+1)-gridPoint p i.val = mesh p := by
      unfold gridPoint
      push_cast
      ring
    rw [he] at H
    exact H
  have hLaw (p : ℕ) : (μ : Measure Ω).map (inc p) = Measure.pi (fun i => gaussianReal 0 (v p i)) := by
    have hi := hB.independent (fun i : Fin (gridLast p+1+1) => gridPoint p i.val)
      (fun _ _ h => gridPoint_monotone p h) (fun i => gridPoint_nonneg p i.val)
    have H := (iIndepFun_iff_map_fun_eq_pi_map (fun i => (hInc p i).aemeasurable)).mp hi
    simpa only [hf] using H
  have hV (p : ℕ) (i : Fin (gridLast p+1)) : (v p i : ℝ) = mesh p :=
    Real.coe_toNNReal _ (mesh_pos p).le
  have hTimes (p : ℕ) (j : Fin (gridLast p+1)) : gridTime p j = ∑ i ∈ Finset.Iic j, (v p i : ℝ) := by
    simp only [hV,Finset.sum_const,Fin.card_Iic,nsmul_eq_mul,gridTime,gridPoint]
  have hLast (p : ℕ) : gridTime p (Fin.last (gridLast p)) = 2 := gridPoint_last p
  have hValid (p : ℕ) (j : Fin (gridLast p+1)) : gridTime p j ∈ Icc (0:ℝ) 2 := by
    exact ⟨gridPoint_nonneg _ _,(gridPoint_monotone p (show j.val+1 ≤ gridCount p from j.isLt)).trans_eq (gridPoint_last p)⟩
  have hTrack (p : ℕ) (j : Fin (gridLast p+1)) (ω : Ω) :
      β (gridTime p j) ω = ∑ i ∈ Finset.Iic j, inc p ω i := by
    rw [gridTime,hb _ (gridPoint_nonneg _ _) ω]
    simpa only [inc,gridPoint,Nat.cast_zero,zero_mul] using
      (sum_grid_steps (fun k => B (gridPoint p k) ω) j).symm
  have H := bohr_airy_wiener_tube_of_partitions hPath hMeas hTerminal
    (fun p => measurable_pi_lambda _ (hInc p)) (fun p i => (Real.toNNReal_pos.mpr (mesh_pos p)).ne')
    hTimes hLast hValid hTrack hLaw grid_nested grid_dense
  have hEvent : {ω | ∀ t ∈ Icc (0:ℝ) 2, |β t ω+20*t| ≤ 3/2} =ᵐ[(μ : Measure Ω)]
      {ω | ∀ t ∈ Icc (0:ℝ) 2, |B t ω+20*t| ≤ 3/2} := by
    filter_upwards [hB.starts_zero] with ω hω
    apply propext
    change (∀ t ∈ Icc (0:ℝ) 2, |β t ω+20*t| ≤ 3/2) ↔ _
    constructor <;> intro H t ht <;> simpa only [hb t ht.1 ω,hω,sub_zero] using H t ht
  exact (measure_congr hEvent) ▸ H

#print axioms standard_brownian_tube
end SixBirdsBH.Replica.Gravitational.BohrRrvComparison
