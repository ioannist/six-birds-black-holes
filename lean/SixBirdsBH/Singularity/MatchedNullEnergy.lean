import SixBirdsBH.Singularity.MatchedHistoryAssembly

/-! Null contraction of the Einstein equation on one physical metric.
The stress is the total source on that metric. -/

namespace SixBirdsBH.Singularity.MatchedHistory

/-- In the physical null directions the scalar curvature term vanishes.
This statement permits every tangent fiber to have its own type. -/
theorem matched_null_convergence_iff_energy {P : Type*} {V : P → Type*}
    (metric ricci stress : ∀ p, V p → V p → ℝ)
    (scalarCurvature : P → ℝ) {κ : ℝ} (hκ : 0 < κ)
    (einstein : ∀ p v w, ricci p v w - (scalarCurvature p / 2) * metric p v w =
      κ * stress p v w) :
    (∀ p v, metric p v v = 0 → 0 ≤ ricci p v v) ↔
      (∀ p v, metric p v v = 0 → 0 ≤ stress p v v) := by
  have contraction (p : P) (v : V p) (hnull : metric p v v = 0) :
      ricci p v v = κ * stress p v v := by
    simpa only [hnull, mul_zero, sub_zero] using einstein p v v
  constructor
  · intro hn p v hv
    have h := hn p v hv
    rw [contraction p v hv] at h
    exact nonneg_of_mul_nonneg_right h hκ
  · intro he p v hv
    rw [contraction p v hv]
    exact mul_nonneg hκ.le (he p v hv)

/-- The same-metric Penrose implication transports the hypothesis
disjunction to the total-source null energy condition. -/
theorem matched_penrose_null_energy_disjunction {P : Type*} {V : P → Type*}
    (metric ricci stress : ∀ p, V p → V p → ℝ)
    (scalarCurvature : P → ℝ) {κ : ℝ} (hκ : 0 < κ)
    (einstein : ∀ p v w, ricci p v w - (scalarCurvature p / 2) * metric p v w =
      κ * stress p v w)
    (NoncompactCauchy ClosedFutureTrapped FutureNullComplete : Prop)
    (hPenrose : (NoncompactCauchy ∧ ClosedFutureTrapped ∧
      (∀ p v, metric p v v = 0 → 0 ≤ ricci p v v)) → ¬FutureNullComplete)
    (hTrapped : ClosedFutureTrapped) (hComplete : FutureNullComplete) :
    ¬NoncompactCauchy ∨ ¬(∀ p v, metric p v v = 0 → 0 ≤ stress p v v) := by
  have h := (matched_penrose_hypothesis_negation_disjunction
    NoncompactCauchy ClosedFutureTrapped (∀ p v, metric p v v = 0 → 0 ≤ ricci p v v)
    FutureNullComplete hPenrose hTrapped hComplete).1
  exact h.imp_right fun hRicci hStress => hRicci
    ((matched_null_convergence_iff_energy metric ricci stress scalarCurvature hκ einstein).mpr hStress)

#print axioms matched_null_convergence_iff_energy
#print axioms matched_penrose_null_energy_disjunction

end SixBirdsBH.Singularity.MatchedHistory
