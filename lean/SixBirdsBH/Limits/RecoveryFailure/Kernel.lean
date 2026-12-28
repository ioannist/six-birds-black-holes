import SixBirdsBH.Limits.RecoveryFailure.Static
import SixBirdsBH.Recovery.InputKernel.Return

/-! UNCHECKED until focused receipt. Coordinate bad labels are returned to
the actual inputComplement/blank-centralizer kernel criterion, not defined
as its desired source-success pullback. -/
noncomputable section
open scoped BigOperators
namespace SixBirdsBH.Limits.RecoveryFailure
attribute [local instance] Classical.propDecidable
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Decoding.PartialCut
open SixBirdsBH.Evaporation.UniformNormalizerChannels SixBirdsBH.Limits.EarlyClassical
open SixBirdsBH.Recovery.InputKernel
universe u
variable {D F Z : Type u} [Fintype D] [DecidableEq D]
  [Fintype F] [DecidableEq F] [Fintype Z] [DecidableEq Z]

theorem diary_labels_zero_iff (v : BinaryLabel (ClassicalWires D F Z)) :
    diaryLabels v=0 ↔ ∀d : D,v.1 (.inl d)=0 ∧ v.2 (.inl d)=0 := by
  constructor
  · intro h d
    exact ⟨congrArg (fun p : BinaryLabel D=>p.1 d) h,congrArg (fun p : BinaryLabel D=>p.2 d) h⟩
  · intro h
    apply Prod.ext
    · funext d; exact (h d).1
    · funext d; exact (h d).2

theorem noBadQ_iff_not_bad_event (word : List (CliffordGate (ClassicalWires D F Z)))
    (A : Finset (ClassicalWires D F Z)) (C : PhysicalNormalizerChannel (ClassicalWires D F Z))
    (he:∀v,labelImage C v=wordBinary word v) : NoBadQ word A ↔ ¬BadQEvent C A := by
  constructor
  · intro hQ hbad
    obtain ⟨v,hv⟩ := hbad
    have hcomp : v.val∈inputComplement word A := by
      change wordBinary word v.val∈zeroOn A
      rw [←he v.val]
      exact hv
    have hblank : v.val∈labelPairing.orthogonal (blankLabels (D:=D) (F:=F) (Z:=Z)) :=
      (blank_orthogonal_iff v.val).mpr v.property.1
    exact v.property.2 ((diary_labels_zero_iff v.val).mpr (fun d=>hQ v.val ⟨hcomp,hblank⟩ d))
  · intro hbad v hv d
    by_contra hd
    have hn : diaryLabels v≠0 := by
      intro hzero
      exact hd ((diary_labels_zero_iff v).mp hzero d)
    apply hbad
    refine ⟨⟨v,(blank_orthogonal_iff v).mp hv.2,hn⟩,?_⟩
    change labelImage C v∈zeroOn A
    rw [he]
    exact hv.1

theorem noBadC_iff_not_bad_event (word : List (CliffordGate (ClassicalWires D F Z)))
    (A : Finset (ClassicalWires D F Z)) (C : PhysicalNormalizerChannel (ClassicalWires D F Z))
    (he:∀v,labelImage C v=wordBinary word v) : NoBadC word A ↔ ¬BadCEvent C A := by
  constructor
  · intro hC hbad
    obtain ⟨v,hv⟩ := hbad
    have hcomp : v.val∈inputComplement word A := by
      change wordBinary word v.val∈zeroOn A
      rw [←he v.val]
      exact hv
    have hblank : v.val∈labelPairing.orthogonal (blankLabels (D:=D) (F:=F) (Z:=Z)) :=
      (blank_orthogonal_iff v.val).mpr v.property.1
    apply v.property.2
    funext d
    exact hC v.val ⟨hcomp,hblank⟩ d
  · intro hbad v hv d
    by_contra hd
    have hn : (diaryLabels v).1≠0 := by
      intro hzero
      exact hd (congrFun hzero d)
    apply hbad
    refine ⟨⟨v,(blank_orthogonal_iff v).mp hv.2,hn⟩,?_⟩
    change labelImage C v∈zeroOn A
    rw [he]
    exact hv.1

#print axioms diary_labels_zero_iff
#print axioms noBadQ_iff_not_bad_event
#print axioms noBadC_iff_not_bad_event
end SixBirdsBH.Limits.RecoveryFailure
