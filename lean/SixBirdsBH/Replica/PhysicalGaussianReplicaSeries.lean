import SixBirdsBH.Replica.PhysicalReplicaSeries

/-! Integrated Taylor series of the independent Gaussian comparator for
the actual two lists of sewn slots. -/
noncomputable section
open Finset NormedSpace MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal

namespace SixBirdsBH.Replica

private theorem integrable_gaussian_exp_abs (v : ℝ≥0) (c : ℝ) :
    Integrable (fun x : ℝ => Real.exp (c * |x|)) (gaussianReal 0 v) := by
  have h := (integrable_exp_mul_gaussianReal (μ := 0) (v := v) c).add
    (integrable_exp_mul_gaussianReal (μ := 0) (v := v) (-c))
  apply h.mono' (by fun_prop)
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
    exact le_add_of_nonneg_right (Real.exp_pos _).le
  · rw [abs_of_nonpos hx, mul_neg, ← neg_mul]
    exact le_add_of_nonneg_left (Real.exp_pos _).le

private theorem integrable_gaussian_product_majorant {I : Type*} [Fintype I] (v : I → ℝ≥0) (c : ℝ) :
    Integrable (fun g : I → ℝ => Real.exp (c * ∑ i, |g i|))
      (Measure.pi (fun i => gaussianReal 0 (v i))) := by
  simp_rw [Finset.mul_sum, Real.exp_sum]
  exact Integrable.fintype_prod (f := fun _ x => Real.exp (c * |x|))
    (fun i => integrable_gaussian_exp_abs (v i) c)

theorem physical_gaussian_slot_integrated_series {n m r : ℕ} (f h : Fin r → Fin r × Fin r)
    (J Jhat : ℝ) (z w : ℂ) :
    let b1 := physicalSYKFirstBankVariance n m J Jhat
    let b2 := physicalSYKSecondBankVariance n m J Jhat
    let bV := physicalSYKCouplingBankVariance n m J Jhat
    let ν := Measure.pi (fun i : PhysicalGaussianColours r =>
      gaussianReal 0 (physicalGaussianColourVariance b1 b2 bV i))
    HasSum (fun p : Σ d, ReplicaDegreeWord r d =>
      replicaDegreeWordComplexWeight z w p.2 *
        physicalSYKSlotGaussianTrace (n := n) (m := m)
          (fun i => (replicaDegreeWordSlots f h p.2 i).1)
          (fun i => (replicaDegreeWordSlots f h p.2 i).2) J Jhat)
      ((Fintype.card (Fin r → PhysicalSYKBasis n m) : ℂ) *
        (∫ g, Complex.exp (z * ∑ i, (physicalGaussianSlot (f i).1 (f i).2 g : ℂ) +
          w * ∑ i, (physicalGaussianSlot (h i).1 (h i).2 g : ℂ)) ∂ν)) := by
  classical
  let V := physicalGaussianColourVariance (r := r)
    (physicalSYKFirstBankVariance n m J Jhat) (physicalSYKSecondBankVariance n m J Jhat)
    (physicalSYKCouplingBankVariance n m J Jhat)
  let ν := Measure.pi (fun i => gaussianReal 0 (V i))
  let F (g : PhysicalGaussianColours r → ℝ) (a : Fin r × Fin r) : ℂ :=
    physicalGaussianSlot a.1 a.2 g
  let T (g : PhysicalGaussianColours r → ℝ) (p : Σ d, ReplicaDegreeWord r d) :=
    replicaDegreeWordComplexWeight z w p.2 *
      ∏ i : Fin p.1, F g (replicaDegreeWordSlots f h p.2 i)
  let P (g : PhysicalGaussianColours r → ℝ) := 3 * ∑ i, |g i|
  let W (p : Σ d, ReplicaDegreeWord r d) (g : PhysicalGaussianColours r → ℝ) :=
    replicaDegreeWordWeight ‖z‖ ‖w‖ p.2 * (P g)^p.1
  have hP (g) : 0 ≤ P g := by dsimp [P]; positivity
  have hW (g) := replica_degree_word_majorant r (norm_nonneg z) (norm_nonneg w) (hP g)
  have hF (g) (a : Fin r × Fin r) : ‖F g a‖ ≤ P g := by
    have hsingle (i : PhysicalGaussianColours r) : |g i| ≤ ∑ j, |g j| :=
      Finset.single_le_sum (fun j _ => abs_nonneg (g j)) (Finset.mem_univ _)
    change ‖Complex.ofReal (g (.inl a.1) + g (.inr (.inl a.2)) + g (.inr (.inr a)))‖ ≤ _
    rw [Complex.norm_real, Real.norm_eq_abs]
    have h := abs_add_le (g (.inl a.1) + g (.inr (.inl a.2))) (g (.inr (.inr a)))
    have h' := abs_add_le (g (.inl a.1)) (g (.inr (.inl a.2)))
    dsimp [P]
    linarith [hsingle (.inl a.1), hsingle (.inr (.inl a.2)), hsingle (.inr (.inr a))]
  have hB (p) (g) : ‖T g p‖ ≤ W p g := by
    have h := replica_degree_word_norm_le (fun i => F g (f i)) (fun i => F g (h i))
      z w p.2 (P g) (fun i => hF g (f i)) (fun i => hF g (h i))
    simpa only [T,W,orderedFactors,List.prod_ofFn,smul_eq_mul,replicaDegreeWordSlots,apply_ite (F g)] using h
  have hS (g) : HasSum (T g)
      (Complex.exp (z * ∑ i, F g (f i) + w * ∑ i, F g (h i))) := by
    have h := replica_ordered_exponential_words (fun i => F g (f i)) (fun i => F g (h i)) z w
    simp only [← Complex.exp_eq_exp_ℂ, smul_eq_mul, ← Complex.exp_add] at h
    simpa only [T, orderedFactors, List.prod_ofFn, smul_eq_mul, replicaDegreeWordSlots, apply_ite (F g)] using h
  have hM (p : Σ d, ReplicaDegreeWord r d) : AEStronglyMeasurable (fun g => T g p) ν := by
    apply Continuous.aestronglyMeasurable
    unfold T F physicalGaussianSlot
    fun_prop
  have hI : Integrable (fun g => ∑' p, W p g) ν := by
    have he (g) : (∑' p, W p g) = Real.exp ((3*r*(‖z‖+‖w‖)) * ∑ i, |g i|) := by
      rw [(hW g).tsum_eq]
      dsimp only [P]
      congr 1
      ring
    simp_rw [he]
    exact integrable_gaussian_product_majorant V _
  have hMain := hasSum_integral_of_dominated_convergence W hM
    (fun p => Filter.Eventually.of_forall (hB p))
    (Filter.Eventually.of_forall fun g => (hW g).summable) hI (Filter.Eventually.of_forall hS)
  let D := (Fintype.card (Fin r → PhysicalSYKBasis n m) : ℂ)
  refine (hMain.mul_left D).congr_fun ?_
  intro p
  dsimp only [T]
  rw [integral_const_mul, physical_syk_slot_gaussian_integral]
  dsimp only [F]
  ring

def physicalGaussianSlotCount {r : ℕ} (f : Fin r → Fin r × Fin r) (c : PhysicalGaussianColours r) : ℂ :=
  ∑ i, if isSlotColour (f i).1 (f i).2 c then 1 else 0

theorem physical_gaussian_slot_sum {r : ℕ} (f : Fin r → Fin r × Fin r)
    (g : PhysicalGaussianColours r → ℝ) :
    (∑ i, (physicalGaussianSlot (f i).1 (f i).2 g : ℂ)) =
      ∑ c, physicalGaussianSlotCount f c * (g c : ℂ) := by
  unfold physicalGaussianSlotCount
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp [physicalGaussianSlot, isSlotColour, ite_mul, ite_and, add_assoc]

def physicalGaussianSlotExponential {r : ℕ} (b1 b2 bV : ℝ≥0)
    (f h : Fin r → Fin r × Fin r) (z w : ℂ) : ℂ :=
  Complex.exp (∑ c, (physicalGaussianColourVariance b1 b2 bV c : ℝ) *
    (z * physicalGaussianSlotCount f c + w * physicalGaussianSlotCount h c)^2 / 2)

theorem physical_gaussian_slot_exponential_eq {n m r : ℕ} (f h : Fin r → Fin r × Fin r)
    (J Jhat : ℝ) (z w : ℂ) :
    let b1 := physicalSYKFirstBankVariance n m J Jhat
    let b2 := physicalSYKSecondBankVariance n m J Jhat
    let bV := physicalSYKCouplingBankVariance n m J Jhat
    let ν := Measure.pi (fun i : PhysicalGaussianColours r =>
      gaussianReal 0 (physicalGaussianColourVariance b1 b2 bV i))
    (∫ g, Complex.exp (z * ∑ i, (physicalGaussianSlot (f i).1 (f i).2 g : ℂ) +
      w * ∑ i, (physicalGaussianSlot (h i).1 (h i).2 g : ℂ)) ∂ν) =
        physicalGaussianSlotExponential b1 b2 bV f h z w := by
  have he (g : PhysicalGaussianColours r → ℝ) :
      z * ∑ i, (physicalGaussianSlot (f i).1 (f i).2 g : ℂ) +
        w * ∑ i, (physicalGaussianSlot (h i).1 (h i).2 g : ℂ) =
        ∑ c, (z * physicalGaussianSlotCount f c + w * physicalGaussianSlotCount h c) * (g c : ℂ) := by
    rw [physical_gaussian_slot_sum, physical_gaussian_slot_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro c _
    ring
  dsimp only [physicalGaussianSlotExponential]
  simp_rw [he]
  exact gaussian_complex_linear_form _ _

private theorem physical_gaussian_cycle_slot_count {r : ℕ} (γ : Equiv.Perm (Fin r))
    (c : PhysicalGaussianColours r) :
    physicalGaussianSlotCount (fun i => (γ i,i)) c =
      match c with
      | .inl _ => 1
      | .inr (.inl _) => 1
      | .inr (.inr (i,j)) => if i = γ j then 1 else 0 := by
  classical
  rcases c with i | i | ⟨i,j⟩
  · unfold physicalGaussianSlotCount
    change (∑ j, if i = γ j then (1 : ℂ) else 0) = 1
    rw [Equiv.sum_comp γ (fun j => if i=j then (1 : ℂ) else 0)]
    simp
  · simp [physicalGaussianSlotCount, isSlotColour]
  · unfold physicalGaussianSlotCount
    change (∑ k, if i = γ k ∧ j = k then (1 : ℂ) else 0) = _
    have he (k : Fin r) : (i = γ k ∧ j = k) ↔ (j = k ∧ i = γ k) := and_comm
    simp_rw [he, ite_and]
    simp

theorem physical_gaussian_slot_gibbs {r : ℕ} (b1 b2 bV : ℝ≥0) (β : ℝ)
    (h : Fin r → Fin r × Fin r) :
    physicalGaussianSlotExponential b1 b2 bV (fun i => (i,i)) h (-(β : ℂ)) 0 =
      Complex.exp ((r : ℂ)*((b1 : ℝ)+(b2 : ℝ)+(bV : ℝ))*(β : ℂ)^2/2) := by
  unfold physicalGaussianSlotExponential
  congr 1
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type_right]
  have hg (c : PhysicalGaussianColours r) := physical_gaussian_cycle_slot_count (Equiv.refl _) c
  simp only [Equiv.refl_apply] at hg
  simp only [hg, physicalGaussianColourVariance, zero_mul, add_zero, mul_one]
  have hv (j : Fin r) :
      (∑ i : Fin r, ((bV : ℝ) : ℂ) * (-(β : ℂ) * (if i=j then 1 else 0))^2 / 2) =
        ((bV : ℝ) : ℂ) * (-(β : ℂ))^2 / 2 := by
    have hi (i : Fin r) :
        ((bV : ℝ) : ℂ) * (-(β : ℂ) * (if i=j then 1 else 0))^2 / 2 =
          if i=j then ((bV : ℝ) : ℂ) * (-(β : ℂ))^2 / 2 else 0 := by split <;> simp_all
    simp_rw [hi]
    simp
  simp_rw [hv]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

theorem physical_gaussian_slot_cycle {r : ℕ} (γ : Equiv.Perm (Fin r)) (hγ : ∀ i, γ i ≠ i)
    (b1 b2 bV : ℝ≥0) (β t : ℝ) :
    let z := Complex.ofReal (-β/2) - Complex.I*(t : ℂ)
    physicalGaussianSlotExponential b1 b2 bV (fun i => (i,i)) (fun i => (γ i,i)) z (star z) =
      physicalGaussianCycleMoment γ b1 b2 bV β t *
        Complex.exp ((r : ℂ)*((b1 : ℝ)+(b2 : ℝ)+(bV : ℝ))*(β : ℂ)^2/2) := by
  let z := Complex.ofReal (-β/2) - Complex.I*(t : ℂ)
  let Z := Complex.ofReal (β/2) + Complex.I*(t : ℂ)
  have hz : z = -Z := by simp [z,Z]; ring
  have hstar : star z = -star Z := by rw [hz, star_neg]
  have hsum : z + star z = -(β : ℂ) := by simp [z]
  have hcoeff (c : PhysicalGaussianColours r) :
    z * physicalGaussianSlotCount (fun i => (i,i)) c +
      star z * physicalGaussianSlotCount (fun i => (γ i,i)) c =
        physicalGaussianCycleCoeff γ β t c := by
    have h₀ := physical_gaussian_cycle_slot_count (Equiv.refl (Fin r)) c
    have h₁ := physical_gaussian_cycle_slot_count γ c
    simp only [Equiv.refl_apply] at h₀
    rw [h₀,h₁]
    rcases c with i | j | ⟨i,j⟩
    · simpa only [mul_one, physicalGaussianCycleCoeff] using hsum
    · simpa only [mul_one, physicalGaussianCycleCoeff] using hsum
    · change z * (if i=j then 1 else 0) + star z * (if i=γ j then 1 else 0) =
        if i=j then -Z else if i=γ j then -star Z else 0
      by_cases hj : i=j
      · subst i
        have hn : j ≠ γ j := (hγ j).symm
        simp [hz, hn]
      · by_cases hi : i=γ j <;> simp [hstar, hj, hi, hγ j]
  change physicalGaussianSlotExponential b1 b2 bV _ _ z (star z) = _
  dsimp only [physicalGaussianSlotExponential, physicalGaussianCycleMoment]
  rw [gaussian_complex_linear_form, div_mul_cancel₀ _ (Complex.exp_ne_zero _)]
  simp_rw [hcoeff]

#print axioms physical_gaussian_slot_integrated_series
#print axioms physical_gaussian_slot_exponential_eq
#print axioms physical_gaussian_slot_gibbs
#print axioms physical_gaussian_slot_cycle

end SixBirdsBH.Replica
