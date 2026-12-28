import SixBirdsBH.Closure.Approximate
import SixBirdsBH.Closure.Approximate.SelectedNativePurity
import SixBirdsBH.Limits.RecoveryTime.Joint
import Mathlib.Data.Rat.BigOperators

/-! The 127-qubit entropy window for the selected nonuniform native law.
The numerical proof reduces finite sums of dyadic rational numbers. -/
noncomputable section
open scoped BigOperators Matrix Matrix.Norms.L2Operator

namespace SixBirdsBH.Closure.Approximate.SelectedEntropy127
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Prediction
open SixBirdsBH.Singularity.Crowding (TV)
open SixBirdsBH.Limits.NativeMomentNorms SixBirdsBH.Limits.UniformPurity
open SixBirdsBH.Limits.Hiddenness.NativeBinReturn
open SixBirdsBH.Limits.Hiddenness
open SixBirdsBH.Limits.EarlyClassical SixBirdsBH.Limits.RecoveryFailure
open NativeLaw NativeSourceReturn SelectedNativeHistory SelectedNativePurity

/-- In physical order, the first 63 blanks are B, then the diary wire, then
the other 63 blanks are A. The formation set is empty. -/
def emissionOrder : Physical (Fin 126) ≃ Fin 127 where
  toFun
    | .inl _ => 63
    | .inr (.inl f) => Fin.elim0 f
    | .inr (.inr z) => if h : z.val < 63 then ⟨z.val,by omega⟩ else ⟨z.val+1,by omega⟩
  invFun c := if h : c.val < 63 then .inr (.inr ⟨c.val,by omega⟩)
    else if h' : c.val = 63 then .inl 0
    else .inr (.inr ⟨c.val-1,by omega⟩)
  left_inv := by
    rintro (d | f | z)
    · have hd : d = 0 := Subsingleton.elim _ _
      subst d
      rfl
    · exact Fin.elim0 f
    · dsimp
      split <;> rename_i h
      · rfl
      · have h₁ : ¬z.val+1 < 63 := by omega
        have h₂ : z.val+1 ≠ 63 := by omega
        simp [h₁,h₂]
  right_inv := by
    intro c
    apply Fin.ext
    dsimp
    by_cases h : c.val < 63
    · simp [h]
    · by_cases h' : c.val = 63
      · simp [h']
      · have hc : ¬c.val-1 < 63 := by omega
        simp [h,h',hc]
        omega

def eta : ℝ := 1/(16*2^127)
abbrev Source := SelectedNet (Physical (Fin 126)) eta
def paddingWire : Physical (Fin 126) := .inr (.inr 0)

theorem source_exists : Nonempty Source := selected_net_exists paddingWire (by norm_num [eta])

def entropyWindow : Finset (EvaporationClock 127) :=
  Finset.univ.filter (fun c => 57 ≤ c.val ∧ c.val ≤ 70)

private theorem terminal_not_in_window : terminalClock 127 ∉ entropyWindow := by decide
private theorem window_card : entropyWindow.card = 14 := by decide

private def rawMean (ell : Fin 2) (t : ℕ) : ℚ :=
  if t = 0 then 1 else 1/2^t + 1/2^(127-t+ell.val) + 1/(4*2^127)

private def rawTail (ell : Fin 2) (t : ℕ) : ℚ :=
  (2^tropicalCeiling 127 ell.val t * rawMean ell t - 1)/(3/16)

private def windowBill (ell : Fin 2) : ℚ :=
  ∑ c : EvaporationClock 127, if c∈entropyWindow then 0 else rawTail ell c.val

private theorem tail_nonnegative : ∀ (ell : Fin 2) (t : EvaporationClock 127),
    0 ≤ 2^tropicalCeiling 127 ell.val t.val * rawMean ell t.val - (1 : ℚ) := by
  decide +kernel

private theorem window_bill_bound : 2*windowBill 0 + windowBill 1 ≤ 11/4096 := by decide +kernel
private theorem classical_bill_bound : 2*windowBill 0 ≤ 11/4096 := by decide +kernel
private theorem quantum_bill_bound : windowBill 1 ≤ 11/4096 := by decide +kernel

private theorem quarter_denominator : (3/16 : ℝ) ≤ binDelta 2 := by
  have hr : 0 ≤ Real.rpow 2 (1/4) := Real.rpow_nonneg (by norm_num) _
  have hp : (Real.rpow 2 (1/4))^4 = 2 := by
    change ((2 : ℝ)^(1/4 : ℝ))^4 = 2
    rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2) (1/4) 4]
    norm_num
  have he : (19/16 : ℝ) ≤ Real.rpow 2 (1/4) := by
    apply (pow_le_pow_iff_left₀ (by norm_num) hr (by decide : (4 : ℕ) ≠ 0)).mp
    rw [hp]
    norm_num
  unfold binDelta binMargin
  norm_num at he ⊢
  linarith

private theorem moment_tail_bound (ell : Fin 2) (t : EvaporationClock 127) :
    momentTail 127 ell.val t.val (rawMean ell t.val : ℝ) ≤ (rawTail ell t.val : ℝ) := by
  have hnonneg : (0 : ℝ) ≤ 2^tropicalCeiling 127 ell.val t.val * (rawMean ell t.val : ℝ)-1 := by
    exact_mod_cast tail_nonnegative ell t
  unfold momentTail rawTail
  push_cast
  exact div_le_div_of_nonneg_left hnonneg (by norm_num) quarter_denominator

private theorem preparation_mean (net : Source) (ell : Fin 2) (t : EvaporationClock 127)
    (ρ : Density (Basis (Physical (Fin 126)))) (hρ : purity ρ = 1/(2 : ℝ)^ell.val) :
    (∑ x, (selectedLaw emissionOrder paddingWire net).mass x *
      nativePrefixPurity (physicalCut emissionOrder t.val) emissionOrder x t.val ρ) ≤
      (rawMean ell t.val : ℝ) := by
  by_cases ht : t.val = 0
  · obtain rfl : t = 0 := Fin.ext ht
    simpa only [Fin.val_zero,rawMean,if_pos rfl,if_true,Rat.cast_one] using
      selected_native_zero_mean emissionOrder paddingWire net ρ
  · have hm := selected_native_positive_mean emissionOrder paddingWire net t.val (by omega)
      (by have := t.isLt; omega) ρ ((2 : ℝ)^ell.val) (one_le_pow₀ (by norm_num)) hρ
    unfold rawMean
    rw [if_neg ht]
    push_cast
    rw [← pow_add] at hm
    have hη : 4*eta = 1/(4*2^127) := by norm_num [eta]
    simpa only [hη] using hm

private theorem classical_prep_mean (net : Source) (t : EvaporationClock 127) (l : CCatalog) :
    (∑ x, (selectedLaw emissionOrder paddingWire net).mass x *
      nativePrefixPurity (physicalCut emissionOrder t.val) emissionOrder x t.val
        (classicalScheduleInitial (Z:=Fin 126) l.1 l.2).marginalRight) ≤
      (rawMean 0 t.val : ℝ) := by
  apply preparation_mean net 0 t
  simpa using classical_original_physical_purity (Z:=Fin 126) l.1 l.2

private theorem quantum_prep_mean (net : Source) (t : EvaporationClock 127) (f : QCatalog) :
    (∑ x, (selectedLaw emissionOrder paddingWire net).mass x *
      nativePrefixPurity (physicalCut emissionOrder t.val) emissionOrder x t.val
        (quantumScheduleInitial (D:=Fin 1) (Z:=Fin 126) f).marginalRight) ≤
      (rawMean 1 t.val : ℝ) := by
  apply preparation_mean net 1 t
  simpa [Basis,Qubit] using quantum_original_physical_purity (D:=Fin 1) (Z:=Fin 126) f

private theorem classical_moment_bill :
    classicalMomentSum (n:=126) entropyWindow (fun t _ => (rawMean 0 t.val : ℝ)) ≤
      (2*windowBill 0 : ℚ) := by
  unfold classicalMomentSum windowBill
  push_cast
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro t _
  split_ifs
  · norm_num
  · calc
      _ ≤ ∑ _ : CCatalog, (rawTail 0 t.val : ℝ) :=
        Finset.sum_le_sum (fun _ _ => moment_tail_bound 0 t)
      _ = _ := by simp [CCatalog,NativeRows.ClassicalCatalog,Fintype.card_pi]

private theorem quantum_moment_bill :
    quantumMomentSum (n:=126) entropyWindow (fun t _ => (rawMean 1 t.val : ℝ)) ≤
      (windowBill 1 : ℚ) := by
  unfold quantumMomentSum windowBill
  rw [Rat.cast_sum]
  refine Finset.sum_le_sum (fun (t : EvaporationClock 127) _ => ?_)
  simp only [apply_ite ((↑) : ℚ → ℝ),Rat.cast_zero]
  split_ifs
  · exact le_rfl
  · calc
      _ ≤ ∑ _ : QCatalog, (rawTail 1 t.val : ℝ) :=
        Finset.sum_le_sum (fun _ _ => moment_tail_bound 1 t)
      _ = _ := by simp [QCatalog]

private theorem outside_union {X I : Type*} [Fintype X] [Fintype I] (μ : FiniteLaw X)
    (bad : X → EvaporationClock 127 → I → Prop) :
    eventMass μ (fun x => ∃ c ∉ entropyWindow, ∃ l, bad x c l) ≤
      ∑ c, if c∈entropyWindow then 0 else ∑ l, eventMass μ (fun x => bad x c l) := by
  have h := finite_union_bound μ
    (fun x (p : EvaporationClock 127 × I) => p.1∉entropyWindow ∧ bad x p.1 p.2)
  rw [Fintype.sum_prod_type] at h
  refine (eventMass_mono μ _ _ ?_).trans (h.trans_eq ?_)
  · intro x hx
    obtain ⟨c,hc,l,hl⟩ := hx
    exact ⟨(c,l),hc,hl⟩
  · apply Finset.sum_congr rfl
    intro c _
    by_cases hc : c∈entropyWindow
    · simp [eventMass,hc]
    · simp [hc]

/-- The entropy check in the joint six-check event. Both classical labels
and the original quantum input are tested on the same retained history. -/
theorem selected_entropy_failure (net : Source) :
    eventMass (selectedLaw emissionOrder paddingWire net) (fun x =>
      ¬ClassicalGood emissionOrder entropyWindow x ∨
      ¬QuantumGood emissionOrder entropyWindow x) ≤ 11/4096 := by
  let ν := selectedLaw emissionOrder paddingWire net
  have hc : eventMass ν (fun x => ¬ClassicalGood emissionOrder entropyWindow x) ≤
      classicalDeficitSum emissionOrder ν entropyWindow := by
    refine (eventMass_mono ν _ _ ?_).trans (outside_union ν (ClassicalBad emissionOrder))
    intro x h
    unfold ClassicalGood at h
    push_neg at h
    obtain ⟨c,hc,l,hl⟩ := h
    exact ⟨c,hc,l,not_lt.mpr hl⟩
  have hq : eventMass ν (fun x => ¬QuantumGood emissionOrder entropyWindow x) ≤
      quantumDeficitSum emissionOrder ν entropyWindow := by
    refine (eventMass_mono ν _ _ ?_).trans (outside_union ν (QuantumBad emissionOrder))
    intro x h
    unfold QuantumGood at h
    push_neg at h
    obtain ⟨c,hc,l,hl⟩ := h
    exact ⟨c,hc,l,not_lt.mpr hl⟩
  have hC := hc.trans ((classical_raw_mean_return emissionOrder ν entropyWindow _
    (classical_prep_mean net)).trans classical_moment_bill)
  have hQ := hq.trans ((quantum_raw_mean_return emissionOrder ν entropyWindow _
    (quantum_prep_mean net)).trans quantum_moment_bill)
  have hB : ((2*windowBill 0 + windowBill 1 : ℚ) : ℝ) ≤ 11/4096 := by
    simpa using (Rat.cast_le (K:=ℝ)).2 window_bill_bound
  push_cast at hB
  exact (SixBirdsBH.Limits.RecoveryTime.event_mass_or_le ν _ _).trans
    ((add_le_add hC hQ).trans (by push_cast; exact hB))

/-- Both original classical TV quantities, on the actual finite selected law
and uniform clock through the absorbing terminal. -/
theorem selected_classical_TV (net : Source) :
    let μ := classicalLaw emissionOrder (selectedLaw emissionOrder paddingWire net)
      (FiniteLaw.uniform _) (FiniteLaw.uniform _)
    TV (classicalJoint emissionOrder μ) (classicalCandidate emissionOrder μ) ≤ 57355/524288 ∧
      classicalWeightedTV emissionOrder μ ≤ 57355/524288 := by
  have h := classical_mean_to_law emissionOrder (selectedLaw emissionOrder paddingWire net)
    (FiniteLaw.uniform _) entropyWindow terminal_not_in_window _ (classical_prep_mean net)
  rw [window_card] at h
  have hb : ((2*windowBill 0 : ℚ) : ℝ) ≤ 11/4096 := by
    simpa using (Rat.cast_le (K:=ℝ)).2 classical_bill_bound
  exact ⟨h.1.trans (by linarith [classical_moment_bill]), h.2.trans (by linarith [classical_moment_bill])⟩

/-- Both original Bell-diary TV quantities with the reference left outside
the physical scramble and the same retained history law and clock. -/
theorem selected_quantum_TV (net : Source) :
    let μ := quantumLaw emissionOrder (selectedLaw emissionOrder paddingWire net)
      (FiniteLaw.uniform _) (FiniteLaw.uniform _)
    TV (quantumJoint emissionOrder μ) (quantumCandidate emissionOrder μ) ≤ 57355/524288 ∧
      quantumWeightedTV emissionOrder μ ≤ 57355/524288 := by
  have h := quantum_mean_to_law emissionOrder (selectedLaw emissionOrder paddingWire net)
    (FiniteLaw.uniform _) entropyWindow terminal_not_in_window _ (quantum_prep_mean net)
  rw [window_card] at h
  have hb : ((windowBill 1 : ℚ) : ℝ) ≤ 11/4096 := by
    simpa using (Rat.cast_le (K:=ℝ)).2 quantum_bill_bound
  exact ⟨h.1.trans (by linarith [quantum_moment_bill]), h.2.trans (by linarith [quantum_moment_bill])⟩

#print axioms source_exists
#print axioms selected_classical_TV
#print axioms selected_quantum_TV
#print axioms selected_entropy_failure

end SixBirdsBH.Closure.Approximate.SelectedEntropy127
