import SixBirdsBH.Closure.Approximate.SelectedEntropy127
import SixBirdsBH.Closure.Approximate.SelectedReferenceDefect

/-! The reference/first-cell test used to admit the interior polar receiver.
It is a condition on the original selected history and the actual Bell-diary
preparation, before receiver implementation. -/
noncomputable section
open scoped BigOperators Matrix Matrix.Norms.L2Operator

namespace SixBirdsBH.Closure.Approximate.SelectedReceiver127
open SixBirdsBH.Evaporation SixBirdsBH.Prediction
open SixBirdsBH.Limits.NativeMomentPurity SixBirdsBH.Limits.EarlyClassical
open NativeLaw SelectedNativeHistory SelectedEntropy127 SelectedReferenceDefect

private def emptyFormation : QCatalog := fun i => Fin.elim0 i

/-- The one-cell moment estimate at a positive threshold on the original
joint reference and named physical wire. The event includes equality. -/
theorem selected_single_wire_closed_tail (net : Source) (t : ℕ) (ht : 0 < t)
    {R H : Type} [Fintype R] [DecidableEq R] [Fintype H] [DecidableEq H]
    (cut : Physical (Fin 126) ≃ R ⊕ H) (hR : Fintype.card R = 1) {z : ℝ} (hz : 0 < z) :
    eventMass (selectedLaw emissionOrder paddingWire net) (fun x =>
      z ≤ referenceTraceDefect emissionOrder x t cut emptyFormation) ≤
      (7/(2 : ℝ)^127)/z^2 := by
  have hW : Fintype.card (Physical (Fin 126)) = 127 := by
    norm_num [Physical,ClassicalWires]
  have hsum := Fintype.card_congr cut
  rw [hW,Fintype.card_sum,hR] at hsum
  have hH : Fintype.card H = 126 := by omega
  have hr : Fintype.card (Basis R) = 2 := by simp [Basis,Qubit,hR]
  have hh : Fintype.card (Basis H) = 2^126 := by simp [Basis,Qubit,hH]
  have hE : Fintype.card (Basis (Fin 1)) = 2 := by simp [Basis,Qubit]
  have h := selected_reference_closed_tail emissionOrder paddingWire net t ht cut emptyFormation hz
  dsimp only at h
  rw [Fintype.card_prod,hr,hh,hE] at h
  exact h.trans (div_le_div_of_nonneg_right (by norm_num [eta,invariantPurity]) (sq_nonneg z))

/-- Every fixed physical wire has the receiver's conservative probability
bound at the stated entrance threshold. -/
theorem selected_single_wire_test (net : Source) (t : ℕ) (ht : 0 < t)
    {R H : Type} [Fintype R] [DecidableEq R] [Fintype H] [DecidableEq H]
    (cut : Physical (Fin 126) ≃ R ⊕ H) (hR : Fintype.card R = 1) :
    eventMass (selectedLaw emissionOrder paddingWire net) (fun x =>
      (1/64 : ℝ) < referenceTraceDefect emissionOrder x t cut emptyFormation) ≤
      7*2^12/(2 : ℝ)^127 := by
  have h := selected_single_wire_closed_tail net t ht cut hR (z:=1/64) (by norm_num)
  exact (eventMass_mono _ _ _ (fun _ hx => hx.le)).trans
    (h.trans (by norm_num))

/-- For the receiver's actual first emitted wire, its trace-distance
entrance test fails with probability at most the recorded dyadic bound. -/
theorem selected_first_receiver_test (net : Source) :
    eventMass (selectedLaw emissionOrder paddingWire net) (fun x =>
      (1/64 : ℝ) < referenceTraceDefect emissionOrder x 1 (physicalCut emissionOrder 1) emptyFormation) ≤
      7*2^12/(2 : ℝ)^127 :=
  selected_single_wire_test net 1 (by decide) (physicalCut emissionOrder 1)
    (radiation_card emissionOrder 1 (by decide))

#print axioms selected_single_wire_closed_tail
#print axioms selected_single_wire_test
#print axioms selected_first_receiver_test

end SixBirdsBH.Closure.Approximate.SelectedReceiver127
