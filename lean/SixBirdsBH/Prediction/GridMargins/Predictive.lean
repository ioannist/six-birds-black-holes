import SixBirdsBH.Prediction.GridMargins.Original

noncomputable section
open scoped BigOperators ENNReal
namespace SixBirdsBH.Prediction.GridMargins
open SixBirdsBH.Evaporation SixBirdsBH.Information SixBirdsBH.Prediction

variable {N r : ℕ} {L : Type*} [Fintype L] [DecidableEq L]

theorem emitting_two_level (μ : FiniteLaw L) (c : EvaporationClock N) (hc : c.val<N)
    (q : EvaporationClock N × L → State N r) (hq : ∀ h,(q h).1=h.1)
    (η : ℝ) (hη : 0<η) (hη1 : η<1) :
    ∀ h,0<(μ.atClock c).mass h → ∀ z,
      (FiniteLaw.point (q (scheduleMicroNext h))).mass z≠0 →
      (kernel η hη hη1 (q h)).mass z=
        if z=(hawkNext ∘ q) h then 1-η+η/(r*N+1:ℕ) else η/(r*N+1:ℕ) := by
  intro h hh z hz
  have ha := emitting_support μ c hc q hq h hh
  have he := clockRegularized_two_level
    (FiniteLaw.point (q (scheduleMicroNext h))) (nextClock (q h).1) (hawkEntropy (q h).2)
    η hη hη1 (clock_support _ q hq h hh) z hz
  simpa only [kernel,if_neg ha,Function.comp_apply,hawkNext,Fintype.card_fin] using he

theorem emitting_predictive_finite (μ : FiniteLaw L) (c : EvaporationClock N) (hc : c.val<N)
    (q : EvaporationClock N × L → State N r) (hq : ∀ h,(q h).1=h.1)
    (η : ℝ) (hη : 0<η) (hη1 : η<1) :
    predictiveLoss (μ.atClock c) q
      (fun h=>FiniteLaw.point (q (scheduleMicroNext h))) (kernel η hη hη1)≠∞ := by
  apply (weightedKL_ne_top_iff _ _ _).mpr
  intro h hh z hz
  by_contra hp
  have he := emitting_two_level μ c hc q hq η hη hη1 h hh z hp
  rw [hz] at he
  have hn : (0:ℝ)<(r*N+1:ℕ) := by positivity
  have hl := div_pos hη hn
  split_ifs at he <;> linarith

theorem emitting_predictive_formula (μ : FiniteLaw L) (c : EvaporationClock N) (hc : c.val<N)
    (q : EvaporationClock N × L → State N r) (hq : ∀ h,(q h).1=h.1)
    (η : ℝ) (hη : 0<η) (hη1 : η<1) :
    (predictiveLoss (μ.atClock c) q
      (fun h=>FiniteLaw.point (q (scheduleMicroNext h))) (kernel η hη hη1)).toReal=
    mismatchProbability (μ.atClock c) (fun h=>FiniteLaw.point (q (scheduleMicroNext h)))
      (hawkNext ∘ q)*mismatchCost (r*N+1) η+
    (1-mismatchProbability (μ.atClock c) (fun h=>FiniteLaw.point (q (scheduleMicroNext h)))
      (hawkNext ∘ q))*matchCost (r*N+1) η := by
  have hn : (0:ℝ)<(r*N+1:ℕ) := by positivity
  have hl := div_pos hη hn
  have he := weightedKL_two_level_toReal (μ.atClock c)
    (fun h=>FiniteLaw.point (q (scheduleMicroNext h))) (fun h=>kernel η hη hη1 (q h))
    (hawkNext ∘ q) (η/(r*N+1:ℕ)) (1-η+η/(r*N+1:ℕ)) hl
    (add_pos (sub_pos.mpr hη1) hl) (emitting_two_level μ c hc q hq η hη hη1)
  change (predictiveLoss (μ.atClock c) q
    (fun h=>FiniteLaw.point (q (scheduleMicroNext h))) (kernel η hη hη1)).toReal=_ at he
  rw [mismatchCost_eq_neg_log _ (by omega) η hη]
  simpa only [averageEntropy,FiniteLaw.entropy_point,mul_zero,Finset.sum_const_zero,sub_zero,matchCost] using he

variable {D F Z I : Type*} [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]
  [Fintype Z] [DecidableEq Z] [Fintype I] [DecidableEq I]
  {order : ClassicalWires D F Z ≃ Fin N}

theorem classical_last_predictive (S : I→LegalSchedule order)
    (μ : FiniteLaw (I × ((D→Bool)×(F→Bool)))) (hN : 0<N) (hr : 0<r)
    (η : ℝ) (hη : 0<η) (hη1 : η<1) :
    (predictiveLoss (μ.atClock (lastClock N)) (classicalHidden S r)
      (fun h=>FiniteLaw.point (classicalHidden S r (scheduleMicroNext h)))
      (kernel η hη hη1)).toReal=Real.log ((r*N+1:ℕ)/η) := by
  rw [emitting_predictive_formula μ (lastClock N) (lastClock_emits hN)
    (classicalHidden S r) (fun _=>rfl) η hη hη1,classical_last_mismatch S μ hN hr]
  simp [mismatchCost]

variable {n : ℕ} {order1 : ClassicalWires D F Z ≃ Fin (n+1)}

theorem original_classical_predictive (c : EvaporationClock (n+1)) (hc : c.val<n+1)
    (η : ℝ) (hη : 0<η) (hη1 : η<1) :
    let q := classicalHidden (originalSchedules (order:=order1)) r
    let μ := (originalClassicalLaw order1).atClock c
    (predictiveLoss μ q (fun h=>FiniteLaw.point (q (scheduleMicroNext h))) (kernel η hη hη1)).toReal=
      mismatchProbability μ (fun h=>FiniteLaw.point (q (scheduleMicroNext h))) (hawkNext ∘ q)*
        mismatchCost (r*(n+1)+1) η+
      (1-mismatchProbability μ (fun h=>FiniteLaw.point (q (scheduleMicroNext h))) (hawkNext ∘ q))*
        matchCost (r*(n+1)+1) η :=
  emitting_predictive_formula (originalClassicalLaw order1) c hc _ (fun _=>rfl) η hη hη1

theorem original_quantum_predictive (c : EvaporationClock (n+1)) (hc : c.val<n+1)
    (η : ℝ) (hη : 0<η) (hη1 : η<1) :
    let q := quantumHidden (originalSchedules (order:=order1)) r
    let μ := (originalQuantumLaw order1).atClock c
    (predictiveLoss μ q (fun h=>FiniteLaw.point (q (scheduleMicroNext h))) (kernel η hη hη1)).toReal=
      mismatchProbability μ (fun h=>FiniteLaw.point (q (scheduleMicroNext h))) (hawkNext ∘ q)*
        mismatchCost (r*(n+1)+1) η+
      (1-mismatchProbability μ (fun h=>FiniteLaw.point (q (scheduleMicroNext h))) (hawkNext ∘ q))*
        matchCost (r*(n+1)+1) η :=
  emitting_predictive_formula (originalQuantumLaw order1) c hc _ (fun _=>rfl) η hη hη1

#print axioms emitting_two_level
#print axioms emitting_predictive_finite
#print axioms emitting_predictive_formula
#print axioms classical_last_predictive
#print axioms original_classical_predictive
#print axioms original_quantum_predictive
end SixBirdsBH.Prediction.GridMargins
