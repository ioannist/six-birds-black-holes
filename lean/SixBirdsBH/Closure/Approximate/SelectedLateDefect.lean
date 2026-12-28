import SixBirdsBH.Closure.Approximate.SelectedReferenceDefect
import SixBirdsBH.Closure.Approximate.SelectedExactRecovery
import SixBirdsBH.Closure.Approximate.SelectedEntropy127
import Mathlib.Algebra.Field.GeomSum

/-! Simultaneous decoupling at the nested late-access cuts of one selected
native word. The proper cuts have a geometric probability sum. -/
noncomputable section
open scoped BigOperators

namespace SixBirdsBH.Closure.Approximate.SelectedLateDefect
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Prediction
open SixBirdsBH.Limits.EarlyClassical SixBirdsBH.Limits.RecoveryFailure
open SixBirdsBH.Limits.NativeWordSource SixBirdsBH.Limits.NativePurityLower
open SixBirdsBH.Limits.NativeEscapeBudget (zeroFlags)
open NativeLaw SelectedNativeHistory SelectedReferenceDefect SelectedReferencePurity

variable {h : ℕ} (order : Physical (Fin (2*h)) ≃ Fin (2*h+1))

/-- The nonterminal nested cuts start at `h + 1 + w`. Full access uses
an exact inverse, so it incurs no defect allowance. -/
def lateDefectFailure {L : ℕ} (w : ℕ) (x : History order L) : Prop :=
  ∃ k : Fin (2*h+1-(h+1+w)), (1/16 : ℝ) <
    referenceDecouplingDist order x 1 (physicalCut order (h+1+w+k.val)) (zeroFlags _)

/-- Each positive clock executes the same word. A late cut can therefore
be inspected at any positive clock without changing its defect. -/
theorem late_defect_same_word {L : ℕ} (x : History order L) (s t : ℕ) (ht : 0 < t) :
    referenceDecouplingDist order x t (physicalCut order s) (zeroFlags _) =
      referenceDecouplingDist order x 1 (physicalCut order s) (zeroFlags _) := by
  have hp (u : ℕ) (hu : 0 < u) :
      (nativeSampledSchedule order x).prefixMatrix u = nativeWordMatrix x.1 := by
    rw [native_sampled_positive_prefix order x u hu]
    have hn : nativeTailPrefix order x.2 u = [] := by
      unfold nativeTailPrefix
      exact List.flatMap_eq_nil_iff.mpr (fun c _ => by simp)
    rw [hn]
    exact Matrix.one_mul _
  have he : physicalEvolution (quantumScheduleInitial (D:=Fin 1) (Z:=Fin (2*h)) (zeroFlags (Fin 0)))
      ((nativeSampledSchedule order x).prefixMatrix t) ((nativeSampledSchedule order x).prefix_isometry t) =
    physicalEvolution (quantumScheduleInitial (D:=Fin 1) (Z:=Fin (2*h)) (zeroFlags (Fin 0)))
      ((nativeSampledSchedule order x).prefixMatrix 1) ((nativeSampledSchedule order x).prefix_isometry 1) := by
    apply SixBirdsBH.Evaporation.density_ext
    simp only [physicalEvolution,Density.encode,hp t ht,hp 1 (by decide)]
  unfold referenceDecouplingDist referenceMarginal
  rw [he]

private theorem nested_geometric_bound (r : ℝ) (hr : 0 ≤ r) (hr1 : r < 1) (m : ℕ) :
    (∑ k : Fin m, r^k.val) ≤ 1/(1-r) := by
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => r^k),geom_sum_eq hr1.ne,
    ← neg_div_neg_eq (r^m-1) (r-1),neg_sub,neg_sub]
  exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr m]) (by linarith)

private theorem nested_cut_bill (w k : ℕ) (hs : h+1+w+k ≤ 2*h+1) :
    let s := h+1+w+k
    (((3/2:ℝ)*(2^(2*h+1-s)/2^s) + 6*2^(2*h+1-s)*SelectedExactRecovery.eta (2*h))/(1/16)^2) =
      (192/(4:ℝ)^w)*(1/4)^k + (96/(2:ℝ)^(h+1+w))*(1/2)^k := by
  intro s
  have ha : (2:ℝ)^s = 2^(2*h+1-s)*(2*4^w*4^k) := by
    have he : s = (2*h+1-s)+(1+2*w+2*k) := by dsimp [s]; omega
    calc
      _ = (2:ℝ)^((2*h+1-s)+(1+2*w+2*k)) := congrArg (fun j => (2:ℝ)^j) he
      _ = _ := by simp only [pow_add,pow_mul,pow_one]; norm_num
  have hdiv : (2:ℝ)^(2*h+1-s)/2^s = 1/(2*4^w*4^k) := by
    rw [ha]
    field_simp
  have hη : (2:ℝ)^(2*h+1-s)*SelectedExactRecovery.eta (2*h) = 1/(16*2^s) := by
    unfold SelectedExactRecovery.eta
    have he : 2*h+1 = (2*h+1-s)+s := by dsimp [s]; omega
    have hp : (2:ℝ)^(2*h+1) = 2^(2*h+1-s)*2^s :=
      (congrArg (fun j => (2:ℝ)^j) he).trans (pow_add _ _ _)
    rw [hp]
    field_simp
  rw [hdiv,show (6:ℝ)*2^(2*h+1-s)*SelectedExactRecovery.eta (2*h) = 6*(1/(16*2^s)) by
    rw [mul_assoc,hη]]
  dsimp only [s]
  rw [pow_add (2:ℝ) (h+1+w) k,one_div_pow (4:ℝ) k,one_div_pow (2:ℝ) k]
  field_simp
  ring

/-- The whole finite family of proper nested cuts is controlled on the same
original selected word. This is the probability of the physical defect
threshold used by the late native recovery argument. -/
theorem selected_late_defect_failure (q : Physical (Fin (2*h)))
    (net : SelectedExactRecovery.Source (2*h)) (w : ℕ) :
    eventMass (selectedLaw order q net) (lateDefectFailure order w) ≤
      min 1 (256/(4:ℝ)^w + 192/(2:ℝ)^(h+1+w)) := by
  let ν := selectedLaw order q net
  let m := 2*h+1-(h+1+w)
  let A : ℝ := 192/4^w
  let B : ℝ := 96/2^(h+1+w)
  let E (x : History order (commonLength net.length (2*h+1))) (k : Fin m) :=
    (1/16 : ℝ) < referenceDecouplingDist order x 1 (physicalCut order (h+1+w+k.val)) (zeroFlags _)
  have he (k : Fin m) : eventMass ν (fun x => E x k) ≤ A*(1/4)^k.val + B*(1/2)^k.val := by
    let s := h+1+w+k.val
    have hs : s ≤ 2*h+1 := by
      have hk := k.isLt
      dsimp [m,s] at *
      omega
    have htail := selected_reference_decoupling_tail order q net 1 (by decide) (physicalCut order s)
      (zeroFlags _) (z:=1/16) (by norm_num)
    have ha : Fintype.card (Basis (Radiation order s)) = 2^s := by
      simp [Basis,Qubit,radiation_card order s hs]
    have hb : Fintype.card (Basis (Hole order s)) = 2^(2*h+1-s) := by
      simp [Basis,Qubit,hole_card]
    dsimp only at htail
    simp only [ha,hb,Nat.cast_pow,Nat.cast_ofNat] at htail
    exact htail.trans_eq (nested_cut_bill w k.val hs)
  apply le_min (eventMass_le_one _ _)
  calc
    _ ≤ ∑ k : Fin m, eventMass ν (fun x => E x k) := finite_union_bound ν E
    _ ≤ ∑ k : Fin m, (A*(1/4)^k.val + B*(1/2)^k.val) := Finset.sum_le_sum (fun k _ => he k)
    _ ≤ A*(4/3) + B*2 := by
      rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
      apply add_le_add
      · apply mul_le_mul_of_nonneg_left _ (by dsimp [A]; positivity)
        simpa only [show (1:ℝ)/(1-1/4) = 4/3 by norm_num] using
          nested_geometric_bound (1/4) (by norm_num) (by norm_num) m
      · apply mul_le_mul_of_nonneg_left _ (by dsimp [B]; positivity)
        simpa only [show (1:ℝ)/(1-1/2) = 2 by norm_num] using
          nested_geometric_bound (1/2) (by norm_num) (by norm_num) m
    _ = _ := by dsimp [A,B]; ring

/-- The recorded late-cut window for the 127-qubit instance starts at 75. -/
theorem selected_late_defect_failure_127 (net : SelectedEntropy127.Source) :
    eventMass (selectedLaw SelectedEntropy127.emissionOrder SelectedEntropy127.paddingWire net)
      (lateDefectFailure (h:=63) SelectedEntropy127.emissionOrder 11) ≤
      min 1 (256/(4:ℝ)^11 + 192/(2:ℝ)^75) :=
  selected_late_defect_failure (h:=63) SelectedEntropy127.emissionOrder SelectedEntropy127.paddingWire net 11

#print axioms late_defect_same_word
#print axioms selected_late_defect_failure
#print axioms selected_late_defect_failure_127

end SixBirdsBH.Closure.Approximate.SelectedLateDefect
