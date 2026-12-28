import SixBirdsBH.Prediction.GridLoss

noncomputable section
open scoped ENNReal
namespace SixBirdsBH.Prediction
open SixBirdsBH.Evaporation SixBirdsBH.Information

theorem hawkingEntropy_real {n : ℕ} (s : ℝ) (h : ∃ k : ℕ,k≤n ∧ s=k) :
    ((hawkingEntropy (entropyIndex n s)).val : ℝ)=min (s+1) n := by
  obtain ⟨k,hk,rfl⟩ := h
  simp [hawkingEntropy,entropyIndex_nat n k hk,Nat.cast_min]

variable {D F Z : Type*} {n : ℕ} [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]
  [Fintype Z] [DecidableEq Z] {order : ClassicalWires D F Z ≃ Fin n}

theorem classical_grid_tail_wrong (S : LegalSchedule order) (d : D → Bool) (f : F → Bool)
    {start : ℕ} (hs : Saturated n 0 (S.entropy (classicalScheduleInitial d f)) start)
    (c : EvaporationClock n) (hsc : start≤c.val) (hc : c.val<n) :
    classicalGridObservation S (scheduleMicroNext (c,(d,f)))≠
      hawkingNext (classicalGridObservation S (c,(d,f))) := by
  intro he
  have hct : c≠terminalClock n := by intro h; have := congrArg Fin.val h; dsimp [terminalClock] at this; omega
  have hv := congrArg (fun y : GridState n => (y.2.val : ℝ)) he
  have hi := classical_schedule_entropy_integral S d f c.val
  have hi' : ∃ k : ℕ,k≤n ∧ S.entropy (classicalScheduleInitial d f) c.val=k := by
    obtain ⟨k,hk,he⟩ := hi
    exact ⟨k,hk.trans (Nat.min_le_right _ _),he⟩
  simp only [hawkingNext,classicalGridObservation,classicalScheduleObservation,
    scheduleMicroNext,if_neg hct] at hv
  rw [classical_grid_exact,hawkingEntropy_real _ hi',nextClock_emission c hc] at hv
  exact schedule_saturation_tail_mismatch S _ (classicalScheduleInitial_pure d f)
    (by simpa using hs) c.val hsc hc hv

theorem quantum_grid_tail_wrong (S : LegalSchedule order) (f : F → Bool)
    {start : ℕ} (hs : Saturated n (Fintype.card D) (S.entropy (quantumScheduleInitial f)) start)
    (c : EvaporationClock n) (hsc : start≤c.val) (hc : c.val<n) :
    quantumGridObservation S (scheduleMicroNext (c,f))≠
      hawkingNext (quantumGridObservation S (c,f)) := by
  intro he
  have hct : c≠terminalClock n := by intro h; have := congrArg Fin.val h; dsimp [terminalClock] at this; omega
  have hv := congrArg (fun y : GridState n => (y.2.val : ℝ)) he
  have hi := quantum_schedule_entropy_integral S f c.val
  have hi' : ∃ k : ℕ,k≤n ∧ S.entropy (quantumScheduleInitial (D:=D) (Z:=Z) f) c.val=k := by
    obtain ⟨k,hk,he⟩ := hi
    exact ⟨k,hk.trans (Nat.min_le_right _ _),he⟩
  simp only [hawkingNext,quantumGridObservation,quantumScheduleObservation,
    scheduleMicroNext,if_neg hct] at hv
  rw [quantum_grid_exact,hawkingEntropy_real _ hi',nextClock_emission c hc] at hv
  exact schedule_saturation_tail_mismatch S _ (quantumScheduleInitial_pure f) hs c.val hsc hc hv

end SixBirdsBH.Prediction
