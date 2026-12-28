import SixBirdsBH.Horizon.OneHot
import SixBirdsBH.Decoding.PlacedGates
import SixBirdsBH.Recovery.LogicalEncoding
import SixBirdsBH.Recovery.InitialAccess

/-! Actual native three-CX witnesses for cut-polynomial properness. These
witnesses evolve the original basis states and retain the physical partial
trace; no desired nonzero-polynomial or recovery field is supplied. -/
noncomputable section
open scoped BigOperators Matrix
namespace SixBirdsBH.Limits.NativeSwapWitness
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Decoding SixBirdsBH.Recovery
open SixBirdsBH.Horizon
attribute [local instance] Classical.propDecidable
variable {W : Type*} [Fintype W] [DecidableEq W]

def swappedBasis (p q : W) (b : Basis W) : Basis W :=
  fun w => if w=p then b q else if w=q then b p else b w

@[simp] theorem swappedBasis_right (p q : W) (b : Basis W) :
    swappedBasis p q b q=b p := by
  by_cases h : q=p
  · simp [swappedBasis,h]
  · simp [swappedBasis,h]

@[simp] theorem swappedBasis_self (p : W) (b : Basis W) :
    swappedBasis p p b=b := by
  funext w
  by_cases h : w=p <;> simp [swappedBasis,h]

private theorem three_cx_action (p q : W) (hpq : p≠q) (b : Basis W) :
    cxAction p q (cxAction q p (cxAction p q b))=swappedBasis p q b := by
  have hp : b p=0 ∨ b p=1 := by
    by_cases h : b p=0
    · exact Or.inl h
    · exact Or.inr (Fin.eq_one_of_ne_zero (b p) h)
  have hq : b q=0 ∨ b q=1 := by
    by_cases h : b q=0
    · exact Or.inl h
    · exact Or.inr (Fin.eq_one_of_ne_zero (b q) h)
  rcases hp with hp|hp <;> rcases hq with hq|hq
  all_goals
    funext w
    by_cases hwp : w=p
    · subst w
      simp [cxAction,swappedBasis,hpq,Ne.symm hpq,hp,hq]
    · by_cases hwq : w=q
      · subst w
        simp [cxAction,swappedBasis,hpq,Ne.symm hpq,hp,hq]
      · simp [cxAction,swappedBasis,hwp,hwq]

def swapCliffordWord (p q : W) : List (CliffordGate W) :=
  if hpq : p=q then [] else [.cx p q hpq,.cx q p (Ne.symm hpq),.cx p q hpq]

/-- This word contains only native CX letters. -/
def swapPlacedWord (p q : W) : List (PlacedGate W) :=
  (swapCliffordWord p q).map ofCliffordGate

theorem swap_word_length (p q : W) : (swapPlacedWord p q).length≤3 := by
  by_cases hpq : p=q <;> simp [swapPlacedWord,swapCliffordWord,hpq]

theorem swap_word_basis_return (p q : W) (b : Basis W) :
    (basisState b).encode (placedWordMatrix (swapPlacedWord p q))
      (placedWord_isometry _)=basisState (swappedBasis p q b) := by
  have hc : (basisState b).encode (cliffordCircuitMatrix (swapCliffordWord p q))
      (cliffordCircuit_isClifford _).1=basisState (swappedBasis p q b) := by
    by_cases hpq : p=q
    · subst q
      simpa only [swapCliffordWord,dif_pos rfl,cliffordCircuitMatrix,swappedBasis_self] using
        density_encode_identity (basisState b) (by simp [IsEncoding])
    · simp only [swapCliffordWord,dif_neg hpq]
      rw [word_cons_density,cx_basis_return,word_cons_density,cx_basis_return,
        word_cons_density,cx_basis_return]
      simpa only [cliffordCircuitMatrix] using
        (density_encode_identity (basisState (cxAction p q (cxAction q p (cxAction p q b))))
          (by simp [IsEncoding])).trans (congrArg basisState (three_cx_action p q hpq b))
  simpa only [swapPlacedWord,ofCliffordWord_matrix] using hc

def physicalMarginal (A : Finset W) (ρ : Density (Basis W)) : Density (Basis (Selected A)) :=
  (ρ.reindex (physicalSelectionChart A)).marginalRight

theorem physicalMarginal_basis (A : Finset W) (b : Basis W) :
    physicalMarginal A (basisState b)=basisState (fun w : Selected A => b w.val) := by
  unfold physicalMarginal
  rw [basisState_reindex]
  change (basisState ((fun w : Selected A => b w.val),
    (fun w : Unselected A => b w.val))).marginalRight=_
  rw [←basisState_tensor,density_tensor_marginal]

def encodedCut (A : Finset W) (word : List (PlacedGate W)) (b : Basis W) :
    Density (Basis (Selected A)) :=
  physicalMarginal A ((basisState b).encode (placedWordMatrix word) (placedWord_isometry word))

theorem swap_encoded_cut (A : Finset W) (p q : W) (b : Basis W) :
    encodedCut A (swapPlacedWord p q) b=
      basisState (fun w : Selected A => swappedBasis p q b w.val) := by
  rw [encodedCut,swap_word_basis_return,physicalMarginal_basis]

/-- Moving the only differing input wire outside the access set gives
identical actual reduced states. It is a physical witness at every proper cut. -/
theorem swap_hidden_same_cut (A : Finset W) (p q : W) (hq : q∉A)
    (x y : Basis W) (hxy : ∀w,w≠p → x w=y w) :
    encodedCut A (swapPlacedWord p q) x=encodedCut A (swapPlacedWord p q) y := by
  rw [swap_encoded_cut,swap_encoded_cut]
  apply congrArg basisState
  funext w
  have hwq : w.val≠q := by intro h; exact hq (h ▸ w.property)
  by_cases hwp : w.val=p
  · have hqp : q≠p := by intro h; exact hwq (hwp.trans h.symm)
    simp only [swappedBasis,if_pos hwp]
    exact hxy q hqp
  · simp only [swappedBasis,if_neg hwp,if_neg hwq]
    exact hxy w.val hwp

/-- A native swap makes any differing input coordinate visibly distinct
at every nonempty access cut. -/
theorem swap_visible_distinct_cut (A : Finset W) (p q : W) (hq : q∈A)
    (x y : Basis W) (hxy : x p≠y p) :
    encodedCut A (swapPlacedWord p q) x≠encodedCut A (swapPlacedWord p q) y := by
  rw [swap_encoded_cut,swap_encoded_cut]
  intro he
  have h := congrFun (basisState_injective he) (⟨q,hq⟩ : Selected A)
  exact hxy (by simpa only [swappedBasis_right] using h)

#print axioms swappedBasis_right
#print axioms swappedBasis_self
#print axioms swap_word_length
#print axioms swap_word_basis_return
#print axioms physicalMarginal_basis
#print axioms swap_encoded_cut
#print axioms swap_hidden_same_cut
#print axioms swap_visible_distinct_cut

end SixBirdsBH.Limits.NativeSwapWitness
