import SixBirdsBH.Replica.Gravitational.BohrRetainedHistory
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Probability.Distributions.Exponential

/-! The selected finite source parameters and the positive waiting times
associated to its exact quantum tick. -/
noncomputable section
open Matrix Finset MeasureTheory ProbabilityTheory Set
open scoped Matrix BigOperators

namespace SixBirdsBH.Replica.Gravitational

variable {I : Type*} [Fintype I] [DecidableEq I]

def selectedBohrEnergy (q Φ : ℝ) (z : I → ℝ) (i : I) : ℝ :=
  (1 - z i / (2 / Real.sqrt (1 - q))) / (2 * Φ * (-Real.log q) ^ 2)

def selectedBohrCouplingScale (q : ℝ) : ℝ :=
  (Real.sqrt ((-Real.log q) * (1 - q) ^ 3))⁻¹

def selectedBohrCoupling (q : ℝ) (B : Matrix I I ℂ) : Matrix I I ℂ :=
  (selectedBohrCouplingScale q : ℂ) • B

omit [Fintype I] [DecidableEq I] in
theorem selected_bohr_transition_rate (q Φ g Ω : ℝ) (z : I → ℝ) (B : Matrix I I ℂ)
    (i j : I) :
    bohrSimpleTransitionRate (selectedBohrEnergy q Φ z) (selectedBohrCoupling q B) g Ω i j =
      g ^ 2 * selectedBohrCouplingScale q ^ 2 *
        emissionBath Ω (selectedBohrEnergy q Φ z i - selectedBohrEnergy q Φ z j) *
        Complex.normSq (B j i) := by
  simp only [bohrSimpleTransitionRate, selectedBohrCoupling, Matrix.smul_apply, smul_eq_mul,
    Complex.normSq_mul, Complex.normSq_ofReal]
  ring

theorem finite_bohr_labelled_born_probability (E : I → ℝ) (O : Matrix I I ℂ)
    {g Ω δ : ℝ} (hΩ : 0 < Ω) (hδ : 0 ≤ δ) {i : I}
    (hsimple : ∀ j, E j = E i → j = i) (j : I) (k : Option (EmissionFrequency E)) :
    Complex.normSq (finiteEmissionOperations E O g Ω δ k j i) =
      match k with
      | none => if j = i then Real.exp (-δ * bohrSimpleRate E O g Ω i) else 0
      | some ω => if E i - E j = ω.val then
          emissionTickFactor δ (bohrSimpleRate E O g Ω i) *
            bohrSimpleTransitionRate E O g Ω i j else 0 := by
  let r := bohrSimpleRate E O g Ω i
  have hphase (x : ℝ) : Complex.normSq (Complex.exp ((-(δ * x) : ℝ) * Complex.I)) = 1 := by
    rw [Complex.normSq_eq_norm_sq, Complex.norm_exp]
    simp
  obtain ⟨h0, h1⟩ := finite_emission_simple_columns E O g Ω δ hsimple j
  cases k with
  | none =>
      rw [h0]
      by_cases hj : j = i
      · simp only [if_pos hj, Complex.normSq_mul, hphase, one_mul, Complex.normSq_ofReal]
        rw [← pow_two, emissionSurvivalWeight, pow_two, ← Real.exp_add]
        congr 1
        ring
      · simp [hj]
  | some ω =>
      rw [h1 ω]
      change _ = if E i - E j = ω.val then emissionTickFactor δ r *
        bohrSimpleTransitionRate E O g Ω i j else 0
      by_cases h : E i - E j = ω.val
      · have hb : 0 ≤ emissionBath Ω ω.val := by unfold emissionBath; positivity
        rw [if_pos h, bohrEmissionOperator, if_pos h, Complex.normSq_mul,
          Complex.normSq_mul, hphase, one_mul, Complex.normSq_mul, Complex.normSq_ofReal,
          Complex.normSq_ofReal, ← pow_two (emissionKickWeight δ r)]
        have hsq : emissionKickWeight δ r ^ 2 = emissionTickFactor δ r := by
          by_cases hr : 0 < r
          · rw [emissionKickWeight, emissionTickFactor, if_pos hr, if_pos hr, Real.sq_sqrt]
            exact div_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr
              (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hδ) hr.le))) hr.le
          · simp [emissionKickWeight, emissionTickFactor, hr, Real.sq_sqrt hδ]
        rw [hsq, bohrSimpleTransitionRate, h]
        rw [← pow_two (g * Real.sqrt (emissionBath Ω ω.val)), mul_pow, Real.sq_sqrt hb]
        ring
      · simp [bohrEmissionOperator, h]

/-- In the continuous clock the wait is exponential and the emission
destination is drawn independently at probability equal to its rate
divided by the total rate. This interval identity is the exact weight for
the same marked jump after `n` vacuum ticks of length `δ`. -/
theorem bohr_rounded_exponential_mark {δ r : ℝ} (hδ : 0 < δ) (hr : 0 < r)
    (rate : ℝ) (n : ℕ) :
    (Real.exp (-δ * r)) ^ n * (emissionTickFactor δ r * rate) =
      (expMeasure r).real (Ioc ((n : ℝ) * δ) ((n + 1 : ℝ) * δ)) * (rate / r) := by
  let μ := expMeasure r
  haveI : IsProbabilityMeasure μ := isProbabilityMeasure_expMeasure hr
  let a := (n : ℝ) * δ
  let b := ((n : ℝ) + 1) * δ
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hab : a ≤ b := by dsimp [a, b]; nlinarith
  have hb : 0 ≤ b := ha.trans hab
  have hunion : Iic a ∪ Ioc a b = Iic b := by
    ext t
    simp only [mem_union, Set.mem_Iic, Set.mem_Ioc]
    constructor
    · rintro (ht | ht)
      · exact ht.trans hab
      · exact ht.2
    · intro ht
      rcases le_or_gt t a with h | h
      · exact Or.inl h
      · exact Or.inr ⟨h, ht⟩
  have hd : Disjoint (Iic a) (Ioc a b) := Set.disjoint_left.mpr fun _ h h' =>
    (not_lt_of_ge h) h'.1
  have hμ : μ.real (Ioc a b) = Real.exp (-(r * a)) - Real.exp (-(r * b)) := by
    have h := measureReal_union (μ := μ) hd measurableSet_Ioc
    rw [hunion, ← cdf_eq_real, ← cdf_eq_real, cdf_expMeasure_eq hr, cdf_expMeasure_eq hr,
      if_pos ha, if_pos hb] at h
    linarith
  change _ = μ.real (Ioc a b) * (rate / r)
  rw [hμ, emissionTickFactor, if_pos hr, ← Real.exp_nat_mul]
  have h₀ : (n : ℝ) * (-δ * r) = -(r * a) := by dsimp [a]; ring
  have h₁ : -(r * b) = -(r * a) + (-δ * r) := by dsimp [a, b]; ring
  rw [h₀, h₁, Real.exp_add]
  ring

def bohrRoundedWait (δ t : ℝ) : ℝ := (⌈t / δ⌉₊ : ℝ) * δ

theorem bohr_rounded_wait_bounds {δ t : ℝ} (hδ : 0 < δ) (ht : 0 ≤ t) :
    t ≤ bohrRoundedWait δ t ∧ bohrRoundedWait δ t < t + δ := by
  constructor
  · exact (div_le_iff₀ hδ).mp (Nat.le_ceil _)
  · apply (lt_div_iff₀ hδ).mp
    rw [add_div, div_self hδ.ne']
    exact Nat.ceil_lt_add_one (div_nonneg ht hδ.le)

theorem bohr_rounded_arrival_bounds {δ : ℝ} (hδ : 0 < δ) (wait : ℕ → ℝ)
    (hwait : ∀ j, 0 ≤ wait j) (n : ℕ) :
    let t := ∑ j ∈ range n, wait j
    let rounded := ∑ j ∈ range n, bohrRoundedWait δ (wait j)
    t ≤ rounded ∧ rounded - t ≤ n * δ := by
  dsimp only
  constructor
  · exact Finset.sum_le_sum fun j _ => (bohr_rounded_wait_bounds hδ (hwait j)).1
  · rw [← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ j ∈ range n, δ := Finset.sum_le_sum fun j _ => by
        linarith [(bohr_rounded_wait_bounds hδ (hwait j)).2]
      _ = _ := by simp

#print axioms selected_bohr_transition_rate
#print axioms finite_bohr_labelled_born_probability
#print axioms bohr_rounded_exponential_mark
#print axioms bohr_rounded_wait_bounds
#print axioms bohr_rounded_arrival_bounds

end SixBirdsBH.Replica.Gravitational
