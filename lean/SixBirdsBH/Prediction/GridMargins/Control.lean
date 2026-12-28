import SixBirdsBH.Prediction.GridMargins.Return

noncomputable section
open scoped BigOperators ENNReal
namespace SixBirdsBH.Prediction.GridMargins
open SixBirdsBH.Evaporation SixBirdsBH.Information SixBirdsBH.Prediction

variable {N r : ℕ} {L : Type*} [Fintype L] [DecidableEq L]

theorem terminal_conditional_KL_zero (μ : FiniteLaw L)
    (q : EvaporationClock N × L → State N r) (hq : ∀ h,(q h).1=h.1)
    (η : ℝ) (hη : 0<η) (hη1 : η<1) :
    misspecification (μ.atClock (terminalClock N)) q
      (fun h => FiniteLaw.point (q (scheduleMicroNext h))) (kernel η hη hη1)=0 := by
  have he := markov_kl_decomposition (μ.atClock (terminalClock N)) q
    (fun h => FiniteLaw.point (q (scheduleMicroNext h))) (kernel η hη hη1)
  rw [terminal_loss μ q hq η hη hη1] at he
  exact (add_eq_zero.mp he.symm).2

/-- N=0 uses actual absorption, not a fictitious emitting smoothed row. -/
theorem zero_size_loss (μ : FiniteLaw L)
    (q : EvaporationClock 0 × L → State 0 r) (hq : ∀ h,(q h).1=h.1)
    (η : ℝ) (hη : 0<η) (hη1 : η<1) :
    predictiveLoss (μ.atClock 0) q
      (fun h => FiniteLaw.point (q (scheduleMicroNext h))) (kernel η hη hη1)=0 :=
  terminal_loss μ q hq η hη hη1

variable {D F Z I : Type*} [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]
  [Fintype Z] [DecidableEq Z] [Fintype I] [DecidableEq I]
  {order : ClassicalWires D F Z ≃ Fin 1}

def fullEntropy (r : ℕ) : Entropy 1 r := ⟨r,by omega⟩

theorem quantum_one_future (S : I→LegalSchedule order) (hD : Fintype.card D=1)
    (μ : FiniteLaw (I × (F→Bool)))
    (h : EvaporationClock 1 × (I × (F→Bool))) (hh : 0<(μ.atClock 0).mass h) :
    quantumHidden S r (scheduleMicroNext h)=(terminalClock 1,fullEntropy r) := by
  have hc := μ.atClock_support 0 h hh
  rcases h with ⟨c,i,f⟩
  dsimp only at hc
  subst c
  have hn : nextClock (0:EvaporationClock 1)=terminalClock 1 := by decide
  change (nextClock (0:EvaporationClock 1),scaledIndex 1 r
    ((S i).entropy (quantumScheduleInitial f) (nextClock (0:EvaporationClock 1)).val))=_
  rw [hn]
  change (terminalClock 1,scaledIndex 1 r ((S i).entropy (quantumScheduleInitial f) 1))=_
  rw [quantum_schedule_terminal,hD]
  congr 1
  apply Fin.ext
  simp [scaledIndex,entropyIndex,fullEntropy]

theorem quantum_one_matches (S : I→LegalSchedule order) (hD : Fintype.card D=1)
    (μ : FiniteLaw (I × (F→Bool)))
    (h : EvaporationClock 1 × (I × (F→Bool))) (hh : 0<(μ.atClock 0).mass h) :
    quantumHidden S r (scheduleMicroNext h)=(hawkNext ∘ quantumHidden S r) h := by
  rw [quantum_one_future S hD μ h hh]
  have hc := μ.atClock_support 0 h hh
  rcases h with ⟨c,i,f⟩
  dsimp only at hc
  subst c
  have hn : (0:EvaporationClock 1)≠terminalClock 1 := by decide
  change (terminalClock 1,fullEntropy r)=hawkNext
    (0,scaledIndex 1 r ((S i).entropy (quantumScheduleInitial f) 0))
  rw [(S i).entropy_initial_zero,scaledIndex_zero]
  simp only [hawkNext,if_neg hn]
  apply Prod.ext
  · rfl
  · apply Fin.ext
    simp [hawkEntropy,fullEntropy]

theorem quantum_one_mismatch_zero (S : I→LegalSchedule order) (hD : Fintype.card D=1)
    (μ : FiniteLaw (I × (F→Bool))) :
    mismatchProbability (μ.atClock 0)
      (fun h => FiniteLaw.point (quantumHidden S r (scheduleMicroNext h)))
      (hawkNext ∘ quantumHidden S r)=0 := by
  rw [point_mismatch_sum]
  apply Finset.sum_eq_zero
  intro h _
  by_cases hh : (μ.atClock 0).mass h=0
  · simp [hh]
  · simp [quantum_one_matches S hD μ h
      (lt_of_le_of_ne ((μ.atClock 0).nonneg h) (Ne.symm hh))]

/-- Actual q=N control: Hawking matches this quantum terminal emission. -/
theorem quantum_one_KL (S : I→LegalSchedule order) (hD : Fintype.card D=1)
    (μ : FiniteLaw (I × (F→Bool)))
    (η : ℝ) (hη : 0<η) (hη1 : η<1) :
    (misspecification (μ.atClock 0) (quantumHidden S r)
      (fun h => FiniteLaw.point (quantumHidden S r (scheduleMicroNext h)))
      (kernel η hη hη1)).toReal=matchCost (r+1) η := by
  rw [quantum_hidden_KL S μ 0 (by decide) η hη hη1,quantum_one_mismatch_zero S hD μ]
  have he : conditionalEntropy (μ.atClock 0) (quantumHidden S r)
      (fun h => FiniteLaw.point (quantumHidden S r (scheduleMicroNext h)))=0 :=
    constant_future_entropy_zero _ _ _ (terminalClock 1,fullEntropy r)
      (quantum_one_future S hD μ)
  simp [he]

#print axioms terminal_conditional_KL_zero
#print axioms zero_size_loss
#print axioms quantum_one_future
#print axioms quantum_one_matches
#print axioms quantum_one_mismatch_zero
#print axioms quantum_one_KL
end SixBirdsBH.Prediction.GridMargins
