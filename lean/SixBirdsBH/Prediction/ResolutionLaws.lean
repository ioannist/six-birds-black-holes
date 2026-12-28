/- Original A.6 resolution packet. Canonical adoption preserves the reviewed working Source body; Root owns execution and acceptance. -/
import SixBirdsBH.Prediction.GridLoss
import SixBirdsBH.Prediction.GridEnsemble

/-! Actual remnant macro-law returns on the ORIGINAL legal evaporation
schedule/catalog. The source, clock, radiation and hole are unchanged.
Only the proposed entropy successor freezes after n-r. No physical remnant
substrate, stopped emission, or desired source law is assumed or constructed.
Source author Tightness; no execution or acceptance claim.
-/
noncomputable section
open scoped ENNReal
namespace SixBirdsBH.Prediction.Resolutions
open SixBirdsBH.Evaporation SixBirdsBH.Information

variable {n : ℕ}

private theorem remnant_next_before (r : ℕ) (y : GridState n)
    (hc : y.1.val<n-r) : remnantNext r y=hawkingNext y := by
  simp [remnantNext,hawkingNext,hc]

private theorem remnant_next_after (r : ℕ) (y : GridState n)
    (hc : n-r≤y.1.val) : remnantNext r y=(nextClock y.1,y.2) := by
  rcases y with ⟨c,s⟩
  by_cases ht : c=terminalClock n
  · subst c
    simp [remnantNext,nextClock_terminal]
  · simp [remnantNext,ht,Nat.not_lt.mpr hc]

/-- Terminal absorption on every supported label, including all unreachable
entropy rows in the total remnant kernel. The two actual source observations
below satisfy hq definitionally. No emission occurs at this endpoint. -/
theorem remnant_terminal_loss {L : Type*} [Fintype L] [DecidableEq L]
    (μ : FiniteLaw L) (q : EvaporationClock n × L → GridState n)
    (hq : ∀ h,(q h).1=h.1) (r : ℕ) :
    predictiveLoss (μ.atClock (terminalClock n)) q
      (fun h => FiniteLaw.point (q (scheduleMicroNext h))) (remnantKernel r)=0 :=
  schedule_grid_terminal_loss μ q hq (remnantKernel r)
    (fun s => remnant_terminal n r s)

variable {D F Z : Type*} [Fintype D] [DecidableEq D]
  [Fintype F] [DecidableEq F] [Fintype Z] [DecidableEq Z]
  {order : ClassicalWires D F Z ≃ Fin n}

/-- Before the declared freeze cut, actual classical remnant mismatch is
EXACTLY actual Hawking mismatch, for this same source and physical schedule. -/
theorem classical_remnant_mismatch_before (S : LegalSchedule order)
    (r : ℕ) (c : EvaporationClock n) (d : D → Bool) (f : F → Bool)
    (hc : c.val<n-r) :
    classicalGridObservation S (scheduleMicroNext (c,(d,f))) ≠
      remnantNext r (classicalGridObservation S (c,(d,f))) ↔
    classicalGridObservation S (scheduleMicroNext (c,(d,f))) ≠
      hawkingNext (classicalGridObservation S (c,(d,f))) := by
  rw [remnant_next_before r _ hc]

/-- The same pre-cut return for the original Bell-reference diary source,
conditioned on arbitrary formation data; Ref is not an emitted physical wire. -/
theorem quantum_remnant_mismatch_before (S : LegalSchedule order)
    (r : ℕ) (c : EvaporationClock n) (f : F → Bool) (hc : c.val<n-r) :
    quantumGridObservation S (scheduleMicroNext (c,f)) ≠
      remnantNext r (quantumGridObservation S (c,f)) ↔
    quantumGridObservation S (scheduleMicroNext (c,f)) ≠
      hawkingNext (quantumGridObservation S (c,f)) := by
  rw [remnant_next_before r _ hc]

/-- At/after the freeze cut the proposal predicts the CURRENT entropy.
Mismatch is therefore an actual entropy change, including the absorbing clock.
The equality with real entropy is earned by the original integral-grid return. -/
theorem classical_remnant_mismatch_after (S : LegalSchedule order)
    (r : ℕ) (c : EvaporationClock n) (d : D → Bool) (f : F → Bool)
    (hc : n-r≤c.val) :
    classicalGridObservation S (scheduleMicroNext (c,(d,f))) ≠
      remnantNext r (classicalGridObservation S (c,(d,f))) ↔
    S.entropy (classicalScheduleInitial d f) (nextClock c).val ≠
      S.entropy (classicalScheduleInitial d f) c.val := by
  rw [remnant_next_after r _ hc]
  change (nextClock c,entropyIndex n (S.entropy (classicalScheduleInitial d f) (nextClock c).val)) ≠
    (nextClock c,entropyIndex n (S.entropy (classicalScheduleInitial d f) c.val)) ↔ _
  constructor
  · intro hn he
    apply hn
    rw [he]
  · intro hn he
    apply hn
    have hg := congrArg (fun y : GridState n => (y.2.val : ℝ)) he
    change ((entropyIndex n (S.entropy (classicalScheduleInitial d f) (nextClock c).val)).val : ℝ)=
      ((entropyIndex n (S.entropy (classicalScheduleInitial d f) c.val)).val : ℝ) at hg
    rw [classical_grid_exact,classical_grid_exact] at hg
    exact hg

/-- Actual conditioned-quantum entropy-change criterion, with precisely the
same physical source, schedule, clock and all formation labels. -/
theorem quantum_remnant_mismatch_after (S : LegalSchedule order)
    (r : ℕ) (c : EvaporationClock n) (f : F → Bool) (hc : n-r≤c.val) :
    quantumGridObservation S (scheduleMicroNext (c,f)) ≠
      remnantNext r (quantumGridObservation S (c,f)) ↔
    S.entropy (quantumScheduleInitial (D:=D) (Z:=Z) f) (nextClock c).val ≠
      S.entropy (quantumScheduleInitial (D:=D) (Z:=Z) f) c.val := by
  rw [remnant_next_after r _ hc]
  change (nextClock c,entropyIndex n (S.entropy (quantumScheduleInitial f) (nextClock c).val)) ≠
    (nextClock c,entropyIndex n (S.entropy (quantumScheduleInitial f) c.val)) ↔ _
  constructor
  · intro hn he
    apply hn
    rw [he]
  · intro hn he
    apply hn
    have hg := congrArg (fun y : GridState n => (y.2.val : ℝ)) he
    change ((entropyIndex n (S.entropy (quantumScheduleInitial f) (nextClock c).val)).val : ℝ)=
      ((entropyIndex n (S.entropy (quantumScheduleInitial f) c.val)).val : ℝ) at hg
    rw [quantum_grid_exact,quantum_grid_exact] at hg
    exact hg

/-- Every classical catalog/time prior on this FIXED original schedule:
remnant misspecification vanishes exactly at zero actual mismatch mass. -/
theorem classical_remnant_misspecification_zero (S : LegalSchedule order)
    (μ : FiniteLaw (EvaporationClock n × ((D → Bool) × (F → Bool)))) (r : ℕ) :
    misspecification μ (classicalGridObservation S)
      (fun h => FiniteLaw.point (classicalGridObservation S (scheduleMicroNext h)))
      (remnantKernel r)=0 ↔
    mismatchProbability μ
      (fun h => FiniteLaw.point (classicalGridObservation S (scheduleMicroNext h)))
      (remnantNext r ∘ classicalGridObservation S)=0 := by
  have he := markov_kl_decomposition μ (classicalGridObservation S)
    (fun h => FiniteLaw.point (classicalGridObservation S (scheduleMicroNext h))) (remnantKernel r)
  rw [classical_grid_intrinsic_zero,zero_add] at he
  rw [← he]
  exact point_prediction_zero_iff μ _ _ (remnantNext r)

/-- The extended-real cost is infinity iff there is positive mismatch mass;
no finite value is obtained by applying toReal to infinity. -/
theorem classical_remnant_misspecification_top (S : LegalSchedule order)
    (μ : FiniteLaw (EvaporationClock n × ((D → Bool) × (F → Bool)))) (r : ℕ) :
    misspecification μ (classicalGridObservation S)
      (fun h => FiniteLaw.point (classicalGridObservation S (scheduleMicroNext h)))
      (remnantKernel r)=∞ ↔
    0 < mismatchProbability μ
      (fun h => FiniteLaw.point (classicalGridObservation S (scheduleMicroNext h)))
      (remnantNext r ∘ classicalGridObservation S) := by
  have he := markov_kl_decomposition μ (classicalGridObservation S)
    (fun h => FiniteLaw.point (classicalGridObservation S (scheduleMicroNext h))) (remnantKernel r)
  rw [classical_grid_intrinsic_zero,zero_add] at he
  rw [← he]
  exact point_prediction_top_iff μ _ _ (remnantNext r)

/-- Original conditioned-quantum catalogs, with all supported clock/formation
priors and the SAME fixed physical schedule, have the same zero criterion. -/
theorem quantum_remnant_misspecification_zero (S : LegalSchedule order)
    (μ : FiniteLaw (EvaporationClock n × (F → Bool))) (r : ℕ) :
    misspecification μ (quantumGridObservation S)
      (fun h => FiniteLaw.point (quantumGridObservation S (scheduleMicroNext h)))
      (remnantKernel r)=0 ↔
    mismatchProbability μ
      (fun h => FiniteLaw.point (quantumGridObservation S (scheduleMicroNext h)))
      (remnantNext r ∘ quantumGridObservation S)=0 := by
  have he := markov_kl_decomposition μ (quantumGridObservation S)
    (fun h => FiniteLaw.point (quantumGridObservation S (scheduleMicroNext h))) (remnantKernel r)
  rw [quantum_grid_intrinsic_zero,zero_add] at he
  rw [← he]
  exact point_prediction_zero_iff μ _ _ (remnantNext r)

theorem quantum_remnant_misspecification_top (S : LegalSchedule order)
    (μ : FiniteLaw (EvaporationClock n × (F → Bool))) (r : ℕ) :
    misspecification μ (quantumGridObservation S)
      (fun h => FiniteLaw.point (quantumGridObservation S (scheduleMicroNext h)))
      (remnantKernel r)=∞ ↔
    0 < mismatchProbability μ
      (fun h => FiniteLaw.point (quantumGridObservation S (scheduleMicroNext h)))
      (remnantNext r ∘ quantumGridObservation S) := by
  have he := markov_kl_decomposition μ (quantumGridObservation S)
    (fun h => FiniteLaw.point (quantumGridObservation S (scheduleMicroNext h))) (remnantKernel r)
  rw [quantum_grid_intrinsic_zero,zero_add] at he
  rw [← he]
  exact point_prediction_top_iff μ _ _ (remnantNext r)

end SixBirdsBH.Prediction.Resolutions
