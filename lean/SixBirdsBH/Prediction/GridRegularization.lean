import SixBirdsBH.Prediction.GridKernels
import SixBirdsBH.Foundation.ClockLaw
import SixBirdsBH.Information.RegularizedMargins

noncomputable section
open scoped BigOperators ENNReal
namespace SixBirdsBH.Prediction
open SixBirdsBH.Evaporation SixBirdsBH.Information

variable {X : Type*} [Fintype X] {n : ℕ}

theorem grid_regularized_ne_top (μ : FiniteLaw X) (q : X → GridState n)
    (P : X → FiniteLaw (GridState n)) (η : ℝ) (hη : 0<η) (hη1 : η<1)
    (hactive : ∀ x,0<μ.mass x → (q x).1≠terminalClock n)
    (hclock : ∀ x,0<μ.mass x → ∀ z,(P x).mass z≠0 → z.1=nextClock (q x).1) :
    misspecification μ q P (regularizedHawkingKernel η hη hη1)≠∞ := by
  exact clock_regularized_misspecification_ne_top μ q P _ _ _ η hη hη1 hclock
    (fun y hy => regularizedHawking_emission η hη hη1 y
      (μ.push_support q (fun y => y.1≠terminalClock n) hactive y hy))

/-- Emitting laws only. The separately defined terminal rows are absorbing. -/
theorem grid_regularized_formula (μ : FiniteLaw X) (q : X → GridState n)
    (P : X → FiniteLaw (GridState n)) (η : ℝ) (hη : 0<η) (hη1 : η<1)
    (hactive : ∀ x,0<μ.mass x → (q x).1≠terminalClock n)
    (hclock : ∀ x,0<μ.mass x → ∀ z,(P x).mass z≠0 → z.1=nextClock (q x).1) :
    (misspecification μ q P (regularizedHawkingKernel η hη hη1)).toReal=
      mismatchProbability μ P (hawkingNext ∘ q)*mismatchCost (n+1) η+
        (1-mismatchProbability μ P (hawkingNext ∘ q))*matchCost (n+1) η-
          conditionalEntropy μ q P := by
  have hk := μ.push_support q (fun y => y.1≠terminalClock n) hactive
  have hr := clock_regularized_misspecification μ q P
    (regularizedHawkingKernel η hη hη1) (fun y => nextClock y.1)
    (fun y => hawkingEntropy y.2) η hη hη1 hclock
    (fun y hy => regularizedHawking_emission η hη hη1 y (hk y hy))
  have hp : mismatchProbability μ P (hawkingNext ∘ q)=
      mismatchProbability μ P (fun x => (nextClock (q x).1,hawkingEntropy (q x).2)) := by
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : μ.mass x=0
    · simp [hx]
    · simp [hawkingNext,hactive x (lt_of_le_of_ne (μ.nonneg x) (Ne.symm hx))]
  simpa only [hp,Fintype.card_fin] using hr

theorem grid_regularized_eq (μ : FiniteLaw X) (q : X → GridState n)
    (P : X → FiniteLaw (GridState n)) (η : ℝ) (hη : 0<η) (hη1 : η<1)
    (hactive : ∀ x,0<μ.mass x → (q x).1≠terminalClock n)
    (hclock : ∀ x,0<μ.mass x → ∀ z,(P x).mass z≠0 → z.1=nextClock (q x).1) :
    misspecification μ q P (regularizedHawkingKernel η hη hη1)=
      ENNReal.ofReal (mismatchProbability μ P (hawkingNext ∘ q)*mismatchCost (n+1) η+
        (1-mismatchProbability μ P (hawkingNext ∘ q))*matchCost (n+1) η-
          conditionalEntropy μ q P) := by
  rw [← grid_regularized_formula μ q P η hη hη1 hactive hclock]
  exact (ENNReal.ofReal_toReal (grid_regularized_ne_top μ q P η hη hη1 hactive hclock)).symm

theorem schedule_grid_clock {L : Type*} [Fintype L] (μ : FiniteLaw (EvaporationClock n × L))
    (q : EvaporationClock n × L → GridState n) (hq : ∀ h,(q h).1=h.1) :
    ∀ h,0<μ.mass h → ∀ z,(FiniteLaw.point (q (scheduleMicroNext h))).mass z≠0 →
      z.1=nextClock (q h).1 := by
  intro h _ z hz
  have he : z=q (scheduleMicroNext h) := by
    by_contra hn
    exact hz (by simp [FiniteLaw.point,hn])
  rw [he,hq,hq]
  rfl

theorem schedule_grid_active {L : Type*} [Fintype L] [DecidableEq L] (μ : FiniteLaw L)
    (c : EvaporationClock n) (hc : c.val<n)
    (q : EvaporationClock n × L → GridState n) (hq : ∀ h,(q h).1=h.1) :
    ∀ h,0<(μ.atClock c).mass h → (q h).1≠terminalClock n := by
  intro h hh he
  rw [hq,μ.atClock_support c h hh] at he
  have hv := congrArg Fin.val he
  dsimp [terminalClock] at hv
  omega

variable {D F Z : Type*} [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]
  [Fintype Z] [DecidableEq Z] {order : ClassicalWires D F Z ≃ Fin n}

theorem classical_grid_regularized (S : LegalSchedule order)
    (μ : FiniteLaw ((D → Bool) × (F → Bool))) (c : EvaporationClock n) (hc : c.val<n)
    (η : ℝ) (hη : 0<η) (hη1 : η<1) :
    (predictiveLoss (μ.atClock c) (classicalGridObservation S)
      (fun h => FiniteLaw.point (classicalGridObservation S (scheduleMicroNext h)))
      (regularizedHawkingKernel η hη hη1)).toReal=
      mismatchProbability (μ.atClock c)
        (fun h => FiniteLaw.point (classicalGridObservation S (scheduleMicroNext h)))
        (hawkingNext ∘ classicalGridObservation S)*mismatchCost (n+1) η+
      (1-mismatchProbability (μ.atClock c)
        (fun h => FiniteLaw.point (classicalGridObservation S (scheduleMicroNext h)))
        (hawkingNext ∘ classicalGridObservation S))*matchCost (n+1) η := by
  rw [markov_kl_decomposition,classical_grid_intrinsic_zero,zero_add,
    grid_regularized_formula _ _ _ η hη hη1
      (schedule_grid_active μ c hc _ (fun _ => rfl))
      (schedule_grid_clock _ _ (fun _ => rfl)),
    conditionalEntropy_zero_of_intrinsic_zero _ _ _ (classical_grid_intrinsic_zero S _),sub_zero]

theorem quantum_grid_regularized (S : LegalSchedule order)
    (μ : FiniteLaw (F → Bool)) (c : EvaporationClock n) (hc : c.val<n)
    (η : ℝ) (hη : 0<η) (hη1 : η<1) :
    (predictiveLoss (μ.atClock c) (quantumGridObservation S)
      (fun h => FiniteLaw.point (quantumGridObservation S (scheduleMicroNext h)))
      (regularizedHawkingKernel η hη hη1)).toReal=
      mismatchProbability (μ.atClock c)
        (fun h => FiniteLaw.point (quantumGridObservation S (scheduleMicroNext h)))
        (hawkingNext ∘ quantumGridObservation S)*mismatchCost (n+1) η+
      (1-mismatchProbability (μ.atClock c)
        (fun h => FiniteLaw.point (quantumGridObservation S (scheduleMicroNext h)))
        (hawkingNext ∘ quantumGridObservation S))*matchCost (n+1) η := by
  rw [markov_kl_decomposition,quantum_grid_intrinsic_zero,zero_add,
    grid_regularized_formula _ _ _ η hη hη1
      (schedule_grid_active μ c hc _ (fun _ => rfl))
      (schedule_grid_clock _ _ (fun _ => rfl)),
    conditionalEntropy_zero_of_intrinsic_zero _ _ _ (quantum_grid_intrinsic_zero S _),sub_zero]

end SixBirdsBH.Prediction
