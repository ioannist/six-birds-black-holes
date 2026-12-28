import SixBirdsBH.Prediction.GridRegularization
import SixBirdsBH.Information.PointMismatch

noncomputable section
open scoped ENNReal
namespace SixBirdsBH.Prediction
open SixBirdsBH.Evaporation SixBirdsBH.Information

variable {n : ℕ} {L : Type*} [Fintype L] [DecidableEq L]

/-- Terminal absorption is a separate zero-loss law, including smoothed kernels. -/
theorem schedule_grid_terminal_loss (μ : FiniteLaw L)
    (q : EvaporationClock n × L → GridState n) (hq : ∀ h,(q h).1=h.1)
    (K : GridState n → FiniteLaw (GridState n))
    (hK : ∀ s,K (terminalClock n,s)=FiniteLaw.point (terminalClock n,s)) :
    predictiveLoss (μ.atClock (terminalClock n)) q
      (fun h => FiniteLaw.point (q (scheduleMicroNext h))) K=0 := by
  apply (weightedKL_eq_zero_iff _ _ _).mpr
  intro h hh
  have hc := μ.atClock_support (terminalClock n) h hh
  have hm : scheduleMicroNext h=h := by
    rcases h with ⟨c,l⟩
    dsimp only at hc
    subst c
    exact scheduleMicroNext_terminal l
  have hy : q h=(terminalClock n,(q h).2) := by
    apply Prod.ext
    · exact (hq h).trans hc
    · rfl
  rw [hm,hy,hK]

theorem grid_hawking_top_iff (μ : FiniteLaw (EvaporationClock n × L))
    (q : EvaporationClock n × L → GridState n) :
    predictiveLoss μ q (fun h => FiniteLaw.point (q (scheduleMicroNext h))) hawkingKernel=∞ ↔
      0 < mismatchProbability μ (fun h => FiniteLaw.point (q (scheduleMicroNext h))) (hawkingNext ∘ q) :=
  point_prediction_top_iff μ q _ hawkingNext

theorem grid_hawking_zero_iff (μ : FiniteLaw (EvaporationClock n × L))
    (q : EvaporationClock n × L → GridState n) :
    predictiveLoss μ q (fun h => FiniteLaw.point (q (scheduleMicroNext h))) hawkingKernel=0 ↔
      mismatchProbability μ (fun h => FiniteLaw.point (q (scheduleMicroNext h))) (hawkingNext ∘ q)=0 :=
  point_prediction_zero_iff μ q _ hawkingNext

variable {D F Z : Type*} [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]
  [Fintype Z] [DecidableEq Z] {order : ClassicalWires D F Z ≃ Fin n}

theorem classical_grid_hawking_misspecification_top (S : LegalSchedule order)
    (μ : FiniteLaw (EvaporationClock n × ((D → Bool) × (F → Bool)))) :
    misspecification μ (classicalGridObservation S)
      (fun h => FiniteLaw.point (classicalGridObservation S (scheduleMicroNext h))) hawkingKernel=∞ ↔
      0 < mismatchProbability μ
        (fun h => FiniteLaw.point (classicalGridObservation S (scheduleMicroNext h)))
        (hawkingNext ∘ classicalGridObservation S) := by
  have he := markov_kl_decomposition μ (classicalGridObservation S)
    (fun h => FiniteLaw.point (classicalGridObservation S (scheduleMicroNext h))) hawkingKernel
  rw [classical_grid_intrinsic_zero,zero_add] at he
  rw [← he]
  exact grid_hawking_top_iff μ _

theorem quantum_grid_hawking_misspecification_top (S : LegalSchedule order)
    (μ : FiniteLaw (EvaporationClock n × (F → Bool))) :
    misspecification μ (quantumGridObservation S)
      (fun h => FiniteLaw.point (quantumGridObservation S (scheduleMicroNext h))) hawkingKernel=∞ ↔
      0 < mismatchProbability μ
        (fun h => FiniteLaw.point (quantumGridObservation S (scheduleMicroNext h)))
        (hawkingNext ∘ quantumGridObservation S) := by
  have he := markov_kl_decomposition μ (quantumGridObservation S)
    (fun h => FiniteLaw.point (quantumGridObservation S (scheduleMicroNext h))) hawkingKernel
  rw [quantum_grid_intrinsic_zero,zero_add] at he
  rw [← he]
  exact grid_hawking_top_iff μ _

theorem classical_grid_hawking_misspecification_zero (S : LegalSchedule order)
    (μ : FiniteLaw (EvaporationClock n × ((D → Bool) × (F → Bool)))) :
    misspecification μ (classicalGridObservation S)
      (fun h => FiniteLaw.point (classicalGridObservation S (scheduleMicroNext h))) hawkingKernel=0 ↔
      mismatchProbability μ
        (fun h => FiniteLaw.point (classicalGridObservation S (scheduleMicroNext h)))
        (hawkingNext ∘ classicalGridObservation S)=0 := by
  have he := markov_kl_decomposition μ (classicalGridObservation S)
    (fun h => FiniteLaw.point (classicalGridObservation S (scheduleMicroNext h))) hawkingKernel
  rw [classical_grid_intrinsic_zero,zero_add] at he
  rw [← he]
  exact grid_hawking_zero_iff μ _

theorem quantum_grid_hawking_misspecification_zero (S : LegalSchedule order)
    (μ : FiniteLaw (EvaporationClock n × (F → Bool))) :
    misspecification μ (quantumGridObservation S)
      (fun h => FiniteLaw.point (quantumGridObservation S (scheduleMicroNext h))) hawkingKernel=0 ↔
      mismatchProbability μ
        (fun h => FiniteLaw.point (quantumGridObservation S (scheduleMicroNext h)))
        (hawkingNext ∘ quantumGridObservation S)=0 := by
  have he := markov_kl_decomposition μ (quantumGridObservation S)
    (fun h => FiniteLaw.point (quantumGridObservation S (scheduleMicroNext h))) hawkingKernel
  rw [quantum_grid_intrinsic_zero,zero_add] at he
  rw [← he]
  exact grid_hawking_zero_iff μ _

end SixBirdsBH.Prediction
