import SixBirdsBH.Closure.Approximate.SelectedEntropy127
import SixBirdsBH.Closure.Approximate.SelectedExactRecovery

/-! Exact-recovery tests on the original 127-qubit instance of the selected law. -/
noncomputable section

namespace SixBirdsBH.Closure.Approximate.SelectedExactRecovery127
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Replica.Scrambling
open SixBirdsBH.Limits.NativeEscapeBudget SixBirdsBH.Limits.EarlyClassical
open SixBirdsBH.Limits.NativeWordSource SixBirdsBH.Limits.NativeCutPolynomials SixBirdsBH.Limits.NativeAlgebraicLoci
open SixBirdsBH.Recovery SixBirdsBH.Prediction
open NativeLaw SelectedNativeHistory SelectedEntropy127
open MeasureTheory

abbrev Wires := SelectedExactRecovery.Wires 126
abbrev StateIndex := SelectedExactRecovery.StateIndex 126
abbrev diaryInput := @SelectedExactRecovery.diaryInput 126
abbrev wireZ := @SelectedExactRecovery.wireZ 126
abbrev probeZ := @SelectedExactRecovery.probeZ 126
abbrev probeX := @SelectedExactRecovery.probeX 126
abbrev probe := @SelectedExactRecovery.probe 126
abbrev exactProbeFailure := @SelectedExactRecovery.exactProbeFailure 126 emissionOrder

local instance : MeasurableSpace (CMatrix StateIndex StateIndex) := borel _

theorem probeX_hadamard (U : CMatrix StateIndex StateIndex) (w : Wires) :
    probeX U w =
      SelectedExactRecovery.zExpectation w (fun i => hadamardCoefficient * (U i (diaryInput false)+U i (diaryInput true))) -
      SelectedExactRecovery.zExpectation w (fun i => hadamardCoefficient * (U i (diaryInput false)-U i (diaryInput true))) :=
  SelectedExactRecovery.probeX_hadamard U w

theorem probes_perturbation (U V : Matrix.unitaryGroup StateIndex ℂ) (w : Wires)
    {η : ℝ} (h : phaseClose η V.val U.val) :
    |probeZ V.val w - probeZ U.val w| ≤ 4*η ∧
    |probeX V.val w - probeX U.val w| ≤ 4*η :=
  SelectedExactRecovery.probes_perturbation U V w h

theorem omitted_wire_prevents_overlap_zero (U : CMatrix StateIndex StateIndex)
    (A : Finset Wires) (w : Wires) (hw : w ∉ A) (hX : probeX U w ≠ 0) :
    overlap (physicalSelectionChart A) U (diaryInput false) (diaryInput true) ≠ 0 :=
  SelectedExactRecovery.omitted_wire_prevents_overlap_zero U A w hw hX

theorem accessed_wire_prevents_collision (U : CMatrix StateIndex StateIndex)
    (A : Finset Wires) (w : Wires) (hw : w ∈ A) (hZ : probeZ U w ≠ 0) :
    rawReduced (physicalSelectionChart A) U (diaryInput false) ≠
      rawReduced (physicalSelectionChart A) U (diaryInput true) :=
  SelectedExactRecovery.accessed_wire_prevents_collision U A w hw hZ

theorem exact_probe_good_event {L : ℕ} (x : History emissionOrder L)
    (hZ : ∀ w, probeZ (nativeWordMatrix x.1) w ≠ 0)
    (hX : ∀ w, probeX (nativeWordMatrix x.1) w ≠ 0) :
    SixBirdsBH.Limits.NativeBudgetReturn.GoodEvent x (zeroFlags (Fin 1)) (oneDiaryBit 0) (zeroFlags (Fin 0)) :=
  SelectedExactRecovery.exact_probe_good_event emissionOrder x hZ hX

theorem selected_exact_budgets {L : ℕ} (x : History emissionOrder L)
    (hZ : ∀ w, probeZ (nativeWordMatrix x.1) w ≠ 0)
    (hX : ∀ w, probeX (nativeWordMatrix x.1) w ≠ 0) : PhysicalReturn emissionOrder x :=
  SelectedExactRecovery.selected_exact_budgets emissionOrder x hZ hX

theorem selected_probe_perturbation (net : Source) (U : Matrix.unitaryGroup StateIndex ℂ)
    (b : Bool) (w : Wires) :
    |probe b (nativeWordMatrix (selectedHistory emissionOrder paddingWire net U).1) w -
      probe b U.val w| ≤ 4*eta :=
  SelectedExactRecovery.selected_probe_perturbation emissionOrder paddingWire net U b w

theorem selected_haar_large_bias (w : Wires) (i : StateIndex) :
    (frameHaar (I:=StateIndex)).real {U | 1/2 < |haarColumnExpectation (wireZ w) i U|} ≤
      4 / ((2 : ℝ)^127 + 1) :=
  SelectedExactRecovery.selected_haar_large_bias w i

private theorem width_cast : (126 : ℝ) + 1 = 127 := by norm_num

theorem selected_exact_failure_from_small_ball (net : Source)
    (r : ℝ) (hr : ∀ (b : Bool) (w : Wires),
      (frameHaar (I:=StateIndex)).real {U | |probe b U.val w| ≤ 4*eta} ≤ r) :
    eventMass (selectedLaw emissionOrder paddingWire net) exactProbeFailure ≤ min 1 (2*127*r) := by
  simpa only [Nat.cast_ofNat,width_cast] using
    SelectedExactRecovery.selected_exact_failure_from_small_ball emissionOrder paddingWire net r hr

/-- The probability allowance for the exact-recovery test on the original
127-qubit native pushforward. -/
theorem selected_exact_recovery_failure (net : Source) :
    eventMass (selectedLaw emissionOrder paddingWire net) exactProbeFailure ≤
      min 1 (2*127*(1/Real.sqrt ((2:ℝ)^127) + 4/((2:ℝ)^127+1))) := by
  simpa only [SelectedExactRecovery.exactFailureBound,Nat.cast_ofNat,width_cast] using
    SelectedExactRecovery.selected_exact_recovery_failure emissionOrder paddingWire net

/-- The same allowance controls failure of the original physical minima and
collapse times at 127 wires. -/
theorem selected_exact_budget_failure (net : Source) :
    eventMass (selectedLaw emissionOrder paddingWire net) (fun x => ¬PhysicalReturn emissionOrder x) ≤
      min 1 (2*127*(1/Real.sqrt ((2:ℝ)^127) + 4/((2:ℝ)^127+1))) := by
  simpa only [SelectedExactRecovery.exactFailureBound,Nat.cast_ofNat,width_cast] using
    SelectedExactRecovery.selected_exact_budget_failure emissionOrder paddingWire net

#print axioms probeX_hadamard
#print axioms probes_perturbation
#print axioms selected_exact_budgets
#print axioms selected_probe_perturbation
#print axioms selected_haar_large_bias
#print axioms selected_exact_failure_from_small_ball
#print axioms selected_exact_recovery_failure
#print axioms selected_exact_budget_failure

end SixBirdsBH.Closure.Approximate.SelectedExactRecovery127
