import SixBirdsBH.Replica.Gravitational.BohrMarkedHistory
import SixBirdsBH.Adequacy.QuantumLinear
import Mathlib.Analysis.CStarAlgebra.Matrix

/-! Finite first-visit estimate for the diagonal source preparation, using
the exact Born rows until the first visit to a clipped block. -/
noncomputable section
open Matrix Finset SixBirdsQGGR
open scoped Matrix BigOperators Matrix.Norms.L2Operator

namespace SixBirdsBH.Replica.Gravitational

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem bohr_tick_factor_bounds {δ r : ℝ} (hδ : 0 ≤ δ) (hr : 0 ≤ r) :
    δ / (1 + δ * r) ≤ emissionTickFactor δ r ∧ emissionTickFactor δ r ≤ δ := by
  rcases hr.eq_or_lt with he | hp
  · simp [← he, emissionTickFactor]
  · rw [emissionTickFactor, if_pos hp]
    have hpos : 0 < 1 + δ * r := by positivity
    have hex : Real.exp (-(δ * r)) ≤ 1 / (1 + δ * r) := by
      rw [Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le hpos (by linarith [Real.add_one_le_exp (δ * r)])
    constructor
    · apply (le_div_iff₀ hp).mpr
      have h := (le_div_iff₀ hpos).mp hex
      have heq : δ / (1 + δ * r) * r = δ * r / (1 + δ * r) := by ring
      rw [heq, div_le_iff₀ hpos]
      change Real.exp (-(δ * r)) * (1 + δ * r) ≤ 1 at h
      rw [← neg_mul] at h
      nlinarith only [h]
    · apply (div_le_iff₀ hp).mpr
      have h := Real.add_one_le_exp (-(δ * r))
      rw [← neg_mul] at h
      nlinarith only [h]

private theorem bohr_tick_factor_nonneg {δ r : ℝ} (hδ : 0 ≤ δ) (hr : 0 ≤ r) :
    0 ≤ emissionTickFactor δ r :=
  (div_nonneg hδ (by positivity)).trans (bohr_tick_factor_bounds hδ hr).1

def bohrTickPopulation (E : I → ℝ) (O : Matrix I I ℂ) (g Ω δ : ℝ) (i j : I) : ℝ :=
  (if j = i then Real.exp (-δ * bohrSimpleRate E O g Ω i) else 0) +
    emissionTickFactor δ (bohrSimpleRate E O g Ω i) * bohrSimpleTransitionRate E O g Ω i j

omit [Fintype I] [DecidableEq I] in
private theorem bohr_transition_nonneg (E : I → ℝ) (O : Matrix I I ℂ) (g : ℝ)
    {Ω : ℝ} (hΩ : 0 ≤ Ω) (i j : I) :
    0 ≤ bohrSimpleTransitionRate E O g Ω i j := by
  unfold bohrSimpleTransitionRate emissionBath
  exact mul_nonneg (mul_nonneg (sq_nonneg _) (div_nonneg (le_max_right _ _)
    (add_nonneg hΩ (le_max_right _ _)))) (Complex.normSq_nonneg _)

omit [DecidableEq I] in
private theorem bohr_total_rate_nonneg (E : I → ℝ) (O : Matrix I I ℂ) (g Ω : ℝ) (i : I) :
    0 ≤ bohrSimpleRate E O g Ω i :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

private theorem bohr_tick_nonneg (E : I → ℝ) (O : Matrix I I ℂ) (g : ℝ)
    {Ω δ : ℝ} (hΩ : 0 ≤ Ω) (hδ : 0 ≤ δ) (i j : I) : 0 ≤ bohrTickPopulation E O g Ω δ i j := by
  have hr := bohr_total_rate_nonneg E O g Ω i
  have hF := bohr_tick_factor_nonneg hδ hr
  have hr' := bohr_transition_nonneg E O g hΩ i j
  unfold bohrTickPopulation
  split <;> positivity

private theorem bohr_tick_column_bound (E : I → ℝ) (O : Matrix I I ℂ) (g : ℝ)
    {Ω δ C : ℝ} (hΩ : 0 ≤ Ω) (hδ : 0 ≤ δ)
    (hC : ∀ j, (∑ i, bohrSimpleTransitionRate E O g Ω i j) ≤ C)
    (j : I) :
    (∑ i, bohrTickPopulation E O g Ω δ i j) ≤ 1 + δ * C := by
  calc
    _ ≤ ∑ i, ((if j = i then 1 else 0) + δ * bohrSimpleTransitionRate E O g Ω i j) := by
      apply Finset.sum_le_sum
      intro i _
      unfold bohrTickPopulation
      have hr := bohr_total_rate_nonneg E O g Ω i
      apply add_le_add
      · split
        · exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hδ) hr)
        · rfl
      · exact mul_le_mul_of_nonneg_right (bohr_tick_factor_bounds hδ hr).2
          (bohr_transition_nonneg E O g hΩ i j)
    _ = 1 + δ * ∑ i, bohrSimpleTransitionRate E O g Ω i j := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      simp
    _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_left (hC j) hδ) 1

def bohrBeforeFirstVisit (E : I → ℝ) (O : Matrix I I ℂ) (g Ω δ : ℝ)
    (bad : Finset I) (prior : I → ℝ) : ℕ → I → ℝ
  | 0, j => if j ∈ bad then 0 else prior j
  | n + 1, j => if j ∈ bad then 0 else
      ∑ i, bohrBeforeFirstVisit E O g Ω δ bad prior n i * bohrTickPopulation E O g Ω δ i j

def bohrFirstVisitWeight (E : I → ℝ) (O : Matrix I I ℂ) (g Ω δ : ℝ)
    (bad : Finset I) (prior : I → ℝ) (N : ℕ) : ℝ :=
  (∑ j ∈ bad, prior j) + ∑ n ∈ range N, ∑ j ∈ bad,
    ∑ i, bohrBeforeFirstVisit E O g Ω δ bad prior n i * bohrTickPopulation E O g Ω δ i j

private theorem bohr_surviving_population_bound (E : I → ℝ) (O : Matrix I I ℂ) (g : ℝ)
    {Ω δ C P : ℝ} (hΩ : 0 ≤ Ω) (hδ : 0 ≤ δ) (hP : 0 ≤ P) (bad : Finset I) (prior : I → ℝ)
    (hprior : ∀ i, 0 ≤ prior i ∧ prior i ≤ P)
    (hC : ∀ j, (∑ i, bohrSimpleTransitionRate E O g Ω i j) ≤ C) (n : ℕ) (j : I) :
    0 ≤ bohrBeforeFirstVisit E O g Ω δ bad prior n j ∧
      bohrBeforeFirstVisit E O g Ω δ bad prior n j ≤ P * Real.exp ((n : ℝ) * δ * C) := by
  induction n generalizing j with
  | zero =>
      simp only [bohrBeforeFirstVisit, Nat.cast_zero, zero_mul, Real.exp_zero, mul_one]
      split
      · exact ⟨le_rfl, hP⟩
      · exact hprior j
  | succ n ih =>
      rw [bohrBeforeFirstVisit]
      split
      · exact ⟨le_rfl, by positivity⟩
      · constructor
        · exact Finset.sum_nonneg fun i _ =>
            mul_nonneg (ih i).1 (bohr_tick_nonneg E O g hΩ hδ i j)
        · calc
            _ ≤ ∑ i, (P * Real.exp ((n : ℝ) * δ * C)) * bohrTickPopulation E O g Ω δ i j :=
              Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (ih i).2
                (bohr_tick_nonneg E O g hΩ hδ i j)
            _ ≤ (P * Real.exp ((n : ℝ) * δ * C)) * (1 + δ * C) := by
              rw [← Finset.mul_sum]
              exact mul_le_mul_of_nonneg_left (bohr_tick_column_bound E O g hΩ hδ hC j) (by positivity)
            _ ≤ (P * Real.exp ((n : ℝ) * δ * C)) * Real.exp (δ * C) :=
              mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (δ * C)]) (by positivity)
            _ = _ := by
              rw [mul_assoc, ← Real.exp_add, Nat.cast_succ]
              congr 2
              ring

/-- First-visit mass for the selected finite transition rows. A thermal
prior with each entry bounded by `1 / (D * zmin)` uses that value of `P`.
The sum includes visits already present at the initial clock. -/
theorem bohr_first_visit_bound (E : I → ℝ) (O : Matrix I I ℂ) (g : ℝ)
    {Ω δ C P T : ℝ} (hΩ : 0 ≤ Ω) (hδ : 0 ≤ δ) (hC₀ : 0 ≤ C) (hP : 0 ≤ P)
    (bad : Finset I) (prior : I → ℝ) (hprior : ∀ i, 0 ≤ prior i ∧ prior i ≤ P)
    (hC : ∀ j, (∑ i, bohrSimpleTransitionRate E O g Ω i j) ≤ C)
    (N : ℕ) (hT : N * δ ≤ T) :
    bohrFirstVisitWeight E O g Ω δ bad prior N ≤ bad.card * P * (1 + C * T * Real.exp (T * C)) := by
  let W := bohrBeforeFirstVisit E O g Ω δ bad prior
  let F := P * Real.exp (T * C) * δ
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hinitial : (∑ j ∈ bad, prior j) ≤ bad.card * P := by
    simpa using (Finset.sum_le_sum (s := bad) fun j _ => (hprior j).2)
  have hnext (n) (hn : n ∈ range N) (j) (hj : j ∈ bad) :
      (∑ i, W n i * bohrTickPopulation E O g Ω δ i j) ≤ F * C := by
    rw [Finset.mem_range] at hn
    have htime : n * δ ≤ T :=
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hn.le) hδ).trans hT
    have hW (i) := bohr_surviving_population_bound E O g hΩ hδ hP bad prior hprior hC n i
    have hWmax (i) : W n i ≤ P * Real.exp (T * C) :=
      (hW i).2.trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right htime hC₀)) hP)
    have hzero : W n j = 0 := by cases n <;> simp [W, bohrBeforeFirstVisit, hj]
    calc
      _ ≤ ∑ i, F * bohrSimpleTransitionRate E O g Ω i j := by
        apply Finset.sum_le_sum
        intro i _
        have hr := bohr_transition_nonneg E O g hΩ i j
        by_cases he : j = i
        · subst i
          rw [hzero, zero_mul]
          positivity
        · rw [bohrTickPopulation, if_neg he, zero_add]
          calc
            _ = W n i * emissionTickFactor δ (bohrSimpleRate E O g Ω i) *
                bohrSimpleTransitionRate E O g Ω i j := by ring
            _ ≤ _ := by
              apply mul_le_mul_of_nonneg_right _ hr
              exact mul_le_mul (hWmax i)
                (bohr_tick_factor_bounds hδ (bohr_total_rate_nonneg E O g Ω i)).2
                (bohr_tick_factor_nonneg hδ (bohr_total_rate_nonneg E O g Ω i))
                (mul_nonneg hP (Real.exp_pos _).le)
      _ ≤ _ := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (hC j) hF
  calc
    _ ≤ bad.card * P + ∑ n ∈ range N, ∑ _j ∈ bad, F * C := by
      unfold bohrFirstVisitWeight
      exact add_le_add hinitial (Finset.sum_le_sum fun n hn =>
        Finset.sum_le_sum fun j hj => hnext n hn j hj)
    _ = bad.card * P + (bad.card * P * C * Real.exp (T * C)) * (N * δ) := by
      simp [F]
      ring
    _ ≤ bad.card * P + (bad.card * P * C * Real.exp (T * C)) * T :=
      add_le_add_right (mul_le_mul_of_nonneg_left hT
        (by positivity : 0 ≤ (bad.card : ℝ) * P * C * Real.exp (T * C))) _
    _ = _ := by ring

/-- The column bound in the stopping estimate uses the actual squared
operator norm of the selected coupling, with no frequency multiplicity
factor. The selected bath has supremum one. -/
theorem bohr_rate_column_operator_bound (E : I → ℝ) (O : Matrix I I ℂ) (g : ℝ)
    {Ω : ℝ} (hΩ : 0 < Ω) (j : I) :
    (∑ i, bohrSimpleTransitionRate E O g Ω i j) ≤ g ^ 2 * ‖O‖ ^ 2 := by
  have hrow : (∑ i, Complex.normSq (O j i)) ≤ ‖O‖ ^ 2 := by
    let b : EuclideanSpace ℂ I := EuclideanSpace.basisFun I ℂ j
    have hb : ‖b‖ = 1 := (EuclideanSpace.basisFun I ℂ).orthonormal.norm_eq_one j
    have hmul := Matrix.l2_opNorm_mulVec Oᴴ b
    have hfun : (b : I → ℂ) = Pi.single j 1 := by
      ext i
      simp [b, EuclideanSpace.basisFun_apply, EuclideanSpace.single_apply, Pi.single_apply]
    rw [hb, mul_one, Matrix.l2_opNorm_conjTranspose, hfun, Matrix.mulVec_single_one] at hmul
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hmul 2
    rw [EuclideanSpace.norm_sq_eq] at hsq
    simpa [EuclideanSpace.equiv, Matrix.conjTranspose_apply, norm_star, Complex.normSq_eq_norm_sq]
      using hsq
  have hb (x : ℝ) : emissionBath Ω x ≤ 1 := by
    unfold emissionBath
    exact (div_le_one (add_pos_of_pos_of_nonneg hΩ (le_max_right _ _))).mpr (by linarith)
  calc
    _ ≤ ∑ i, g ^ 2 * Complex.normSq (O j i) := by
      apply Finset.sum_le_sum
      intro i _
      unfold bohrSimpleTransitionRate
      simpa only [mul_one] using mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hb (E i - E j)) (sq_nonneg g)) (Complex.normSq_nonneg (O j i))
    _ ≤ _ := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hrow (sq_nonneg _)

def bohrRejectBad (bad : Finset I) (A : Matrix I I ℂ) : Matrix I I ℂ :=
  fun j l => if j ∈ bad ∨ l ∈ bad then 0 else A j l

def bohrBeforeFirstVisitQuantum (E : I → ℝ) (O : Matrix I I ℂ) (g Ω δ : ℝ)
    (bad : Finset I) (prior : I → ℝ) : ℕ → Matrix I I ℂ
  | 0 => bohrRejectBad bad (diagonal fun i => (prior i : ℂ))
  | n + 1 => bohrRejectBad bad (krausMap (finiteEmissionOperations E O g Ω δ)
      (bohrBeforeFirstVisitQuantum E O g Ω δ bad prior n))

private theorem bohr_rejected_population_diagonal (E : I → ℝ) (O : Matrix I I ℂ)
    {g Ω δ : ℝ} (hΩ : 0 < Ω) (hδ : 0 ≤ δ) (bad : Finset I)
    (hs : ∀ i ∉ bad, ∀ j, E j = E i → j = i)
    (p : I → ℝ) (hp : ∀ i ∈ bad, p i = 0) :
    bohrRejectBad bad (krausMap (finiteEmissionOperations E O g Ω δ)
      (diagonal fun i => (p i : ℂ))) =
      diagonal (fun j =>
        ((if j ∈ bad then 0 else ∑ i, p i * bohrTickPopulation E O g Ω δ i j : ℝ) : ℂ)) := by
  let D := diagonal fun i => (p i : ℂ)
  let K := finiteEmissionOperations E O g Ω δ
  have hD : Dᴴ = D := by simp [D, Matrix.diagonal_conjTranspose, Pi.star_apply]
  have hH : (krausMap K D).IsHermitian := by
    change (krausMap K D)ᴴ = _
    rw [Adequacy.krausMap_adjoint, hD]
  ext j l
  by_cases hjl : j = l
  · subst l
    rw [Matrix.diagonal_apply_eq]
    by_cases hj : j ∈ bad
    · simp [bohrRejectBad, hj]
    · simp only [bohrRejectBad, hj, false_or, if_false]
      have h := finite_emission_simple_population_update E O (g := g) hΩ hδ p
        (fun i hi => hs i (fun hb => hi (hp i hb))) j
      change (krausMap K D j j).re = ∑ i, p i * bohrTickPopulation E O g Ω δ i j at h
      rw [← h]
      exact (Complex.conj_eq_iff_re.mp (hH.apply j j)).symm
  · rw [Matrix.diagonal_apply_ne _ hjl]
    by_cases h : j ∈ bad ∨ l ∈ bad
    · simp [bohrRejectBad, h]
    · have hEl : E j ≠ E l := fun he => hjl (hs l (fun hl => h (Or.inr hl)) j he)
      simp only [bohrRejectBad, if_neg h, krausMap, Matrix.sum_apply]
      exact Finset.sum_eq_zero fun k _ => finite_emission_simple_output_diagonal E O g Ω δ k p hEl

/-- Rejecting the full bad block after each tick keeps the unnormalized
surviving density diagonal and yields the same killed population recurrence.
The branch entering the bad block is still charged on the entering tick. -/
theorem bohr_quantum_before_first_visit (E : I → ℝ) (O : Matrix I I ℂ)
    {g Ω δ : ℝ} (hΩ : 0 < Ω) (hδ : 0 ≤ δ) (bad : Finset I)
    (hs : ∀ i ∉ bad, ∀ j, E j = E i → j = i) (prior : I → ℝ) (n : ℕ) :
    bohrBeforeFirstVisitQuantum E O g Ω δ bad prior n =
      diagonal (fun j => (bohrBeforeFirstVisit E O g Ω δ bad prior n j : ℂ)) := by
  induction n with
  | zero =>
      ext j l
      by_cases hjl : j = l
      · subst l; by_cases h : j ∈ bad <;> simp [bohrBeforeFirstVisitQuantum, bohrRejectBad,
          bohrBeforeFirstVisit, h]
      · simp [bohrBeforeFirstVisitQuantum, bohrRejectBad, Matrix.diagonal_apply_ne _ hjl]
  | succ n ih =>
      rw [bohrBeforeFirstVisitQuantum, ih]
      exact bohr_rejected_population_diagonal E O hΩ hδ bad hs _
        (fun j hj => by cases n <;> simp [bohrBeforeFirstVisit, hj])

def bohrQuantumFirstVisitWeight (E : I → ℝ) (O : Matrix I I ℂ) (g Ω δ : ℝ)
    (bad : Finset I) (prior : I → ℝ) (N : ℕ) : ℝ :=
  (∑ j ∈ bad, prior j) + ∑ n ∈ range N, ∑ j ∈ bad,
    (krausMap (finiteEmissionOperations E O g Ω δ)
      (bohrBeforeFirstVisitQuantum E O g Ω δ bad prior n) j j).re

/-- The first-visit bound for the actual quantum instrument, with the
selected bath and its exact column rate ceiling. `P` is the maximum
per-level entry of the initial diagonal prior. -/
theorem bohr_quantum_first_visit_bound (E : I → ℝ) (O : Matrix I I ℂ)
    {g Ω δ P T : ℝ} (hΩ : 0 < Ω) (hδ : 0 ≤ δ) (hP : 0 ≤ P) (bad : Finset I)
    (hs : ∀ i ∉ bad, ∀ j, E j = E i → j = i) (prior : I → ℝ)
    (hprior : ∀ i, 0 ≤ prior i ∧ prior i ≤ P) (N : ℕ) (hT : N * δ ≤ T) :
    let C := g ^ 2 * ‖O‖ ^ 2
    bohrQuantumFirstVisitWeight E O g Ω δ bad prior N ≤ bad.card * P * (1 + C * T * Real.exp (T * C)) := by
  dsimp only
  have he : bohrQuantumFirstVisitWeight E O g Ω δ bad prior N =
      bohrFirstVisitWeight E O g Ω δ bad prior N := by
    unfold bohrQuantumFirstVisitWeight bohrFirstVisitWeight
    congr 1
    apply Finset.sum_congr rfl
    intro n _
    rw [bohr_quantum_before_first_visit E O hΩ hδ bad hs prior n]
    apply Finset.sum_congr rfl
    intro j _
    exact finite_emission_simple_population_update E O hΩ hδ _
      (fun i hi => hs i (fun hb => hi (by cases n <;> simp [bohrBeforeFirstVisit, hb]))) j
  rw [he]
  exact bohr_first_visit_bound E O g hΩ.le hδ (by positivity) hP bad prior hprior
    (bohr_rate_column_operator_bound E O g hΩ) N hT

#print axioms bohr_tick_factor_bounds
#print axioms bohr_first_visit_bound
#print axioms bohr_rate_column_operator_bound
#print axioms bohr_quantum_before_first_visit
#print axioms bohr_quantum_first_visit_bound

end SixBirdsBH.Replica.Gravitational
