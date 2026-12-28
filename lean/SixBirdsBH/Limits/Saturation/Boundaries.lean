import SixBirdsBH.Limits.Saturation.Time

/-! UNCHECKED P160 boundary draft. No new minimum; t=0 and zero-register
cases are read from original entropy and the shared genuine minimum. -/
noncomputable section
open scoped BigOperators Matrix Kronecker
namespace SixBirdsBH.Limits.Saturation
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Prediction
open SixBirdsBH.Limits.UniformPurity SixBirdsBH.Limits.PurityProfileBound
open SixBirdsBH.Prediction.OriginalSaturation
open SixBirdsBH.Evaporation.UniformNormalizerChannels
open SixBirdsBH.Evaporation.FinalChannelSource
variable {P E : Type*} [Fintype P] [DecidableEq P] [Fintype E] [DecidableEq E]
  {N : ℕ} {order : P≃Fin N}

/-- Exact initial-cut classification, derived from S.entropy_initial_zero. -/
theorem original_saturationTime_zero_iff (S : LegalSchedule order)
    (ρ : Density (Basis P × Basis E))
    (hex : ∃t,t≤N ∧ Saturated N (Fintype.card E) (S.entropy ρ) t) :
    saturationTime N (Fintype.card E) (S.entropy ρ) hex=0 ↔ N+Fintype.card E≤1 := by
  constructor
  · intro hz
    have hs := (saturationTime_spec _ _ _ hex).2
    unfold Saturated at hs
    rw [hz,S.entropy_initial_zero] at hs
    simp only [Nat.cast_zero,sub_zero] at hs
    have hr : (N : ℝ)+(Fintype.card E : ℝ)≤1 := by linarith
    exact_mod_cast hr
  · intro hsmall
    apply Nat.le_zero.mp
    apply saturationTime_le _ _ _ _ 0 (Nat.zero_le N)
    unfold Saturated
    rw [S.entropy_initial_zero]
    simp only [Nat.cast_zero,sub_zero]
    have hr : (N : ℝ)+(Fintype.card E : ℝ)≤1 := by exact_mod_cast hsmall
    linarith

variable {D F Z : Type*} [Fintype D] [DecidableEq D]
  [Fintype F] [DecidableEq F] [Fintype Z] [DecidableEq Z]

theorem zero_classical_original_time {zeroOrder : ClassicalWires D F Z≃Fin 0}
    (S : LegalSchedule zeroOrder) (d : D→Bool) (f : F→Bool) :
    saturationTime 0 0 (S.entropy (classicalScheduleInitial d f))
      (quantum_saturation_exists (m:=0) (by simpa using classical_schedule_terminal S d f))=0 := by
  have h := (saturationTime_spec 0 0 (S.entropy (classicalScheduleInitial d f))
    (quantum_saturation_exists (m:=0) (by simpa using classical_schedule_terminal S d f))).1
  omega

theorem zero_quantum_original_time {zeroOrder : ClassicalWires D F Z≃Fin 0}
    (S : LegalSchedule zeroOrder) (f : F→Bool) : quantumSaturationTime S f=0 := by
  have h := (quantumSaturationTime_spec S f).1
  omega

variable {n : ℕ} {physicalOrder : ClassicalWires D F Z≃Fin (n+1)}

/-- No probability claim is inferred from a denominator formula at N=0. -/
theorem classical_terminal_tail_empty (d : D→Bool) (f : F→Bool) :
    eventMass (scheduleLaw (order:=physicalOrder)) (fun x=>
      n+1<classicalSaturationTime (sampledSchedule x.1 x.2) (by omega) d f)=0 := by
  classical
  unfold eventMass
  apply Finset.sum_eq_zero
  intro x _
  have h := (classicalSaturationTime_spec (sampledSchedule x.1 x.2) (by omega) d f).1
  rw [if_neg (by omega)]

theorem quantum_terminal_tail_empty (f : F→Bool) :
    eventMass (scheduleLaw (order:=physicalOrder)) (fun x=>
      n+1<quantumSaturationTime (sampledSchedule x.1 x.2) f)=0 := by
  classical
  unfold eventMass
  apply Finset.sum_eq_zero
  intro x _
  have h := (quantumSaturationTime_spec (sampledSchedule x.1 x.2) f).1
  rw [if_neg (by omega)]

/-- Natural-distance envelope gives a four-per-emission tail rate. -/
theorem dyadic_late_offset_bound (N q t K : ℕ) (h : N+q+2*K≤2*t) :
    (1/2 : ℝ)^Nat.dist (2*t) (N+q)≤(1/4 : ℝ)^K := by
  have hc : N+q≤2*t := by omega
  have hd : 2*K≤Nat.dist (2*t) (N+q) := by
    rw [Nat.dist_eq_sub_of_le_right hc]
    omega
  calc
    _≤(1/2 : ℝ)^(2*K) := pow_le_pow_of_le_one (by norm_num) (by norm_num) hd
    _=(1/4 : ℝ)^K := by rw [pow_mul]; norm_num

/-- The deterministic comparison cut is ceil(N/2)+K clipped at terminal;
it is not the saturation-time definition. -/
theorem classical_clipped_center_tail_bound (d : D→Bool) (f : F→Bool) (K : ℕ) :
    eventMass (scheduleLaw (order:=physicalOrder)) (fun x=>
      min (n+1) ((n+1+1)/2+K)<
        classicalSaturationTime (sampledSchedule x.1 x.2) (by omega) d f)≤(1/4 : ℝ)^K := by
  by_cases hc : n+1≤(n+1+1)/2+K
  · rw [Nat.min_eq_left hc,classical_terminal_tail_empty]
    positivity
  · have ht : min (n+1) ((n+1+1)/2+K)=(n+1+1)/2+K := Nat.min_eq_right (by omega)
    let t : Fin (n+2) := ⟨min (n+1) ((n+1+1)/2+K),by
      have := Nat.min_le_left (n+1) ((n+1+1)/2+K)
      omega⟩
    have hlate : n+1+0+2*K≤2*t.val := by dsimp [t]; rw [ht]; omega
    exact le_trans (classical_saturationTime_tail_bound d f t (by omega))
      (by simpa using dyadic_late_offset_bound (n+1) 0 t.val K hlate)

/-- Conditioned quantum reference shift q=m, with the same terminal clipping. -/
theorem quantum_clipped_center_tail_bound (f : F→Bool) (K : ℕ) :
    eventMass (scheduleLaw (order:=physicalOrder)) (fun x=>
      min (n+1) ((n+1+Fintype.card D+1)/2+K)<
        quantumSaturationTime (sampledSchedule x.1 x.2) f)≤(1/4 : ℝ)^K := by
  by_cases hc : n+1≤(n+1+Fintype.card D+1)/2+K
  · rw [Nat.min_eq_left hc,quantum_terminal_tail_empty]
    positivity
  · have ht : min (n+1) ((n+1+Fintype.card D+1)/2+K)=
        (n+1+Fintype.card D+1)/2+K := Nat.min_eq_right (by omega)
    let t : Fin (n+2) := ⟨min (n+1) ((n+1+Fintype.card D+1)/2+K),by
      have := Nat.min_le_left (n+1) ((n+1+Fintype.card D+1)/2+K)
      omega⟩
    have hlate : n+1+Fintype.card D+2*K≤2*t.val := by dsimp [t]; rw [ht]; omega
    exact le_trans (quantum_saturationTime_tail_bound f t (by omega))
      (dyadic_late_offset_bound (n+1) (Fintype.card D) t.val K hlate)

#print axioms original_saturationTime_zero_iff
#print axioms zero_classical_original_time
#print axioms zero_quantum_original_time
#print axioms classical_terminal_tail_empty
#print axioms quantum_terminal_tail_empty
#print axioms dyadic_late_offset_bound
#print axioms classical_clipped_center_tail_bound
#print axioms quantum_clipped_center_tail_bound
end SixBirdsBH.Limits.Saturation
