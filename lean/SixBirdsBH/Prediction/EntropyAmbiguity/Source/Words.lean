import SixBirdsBH.Evaporation.GeometricFrontier.Pair
import SixBirdsBH.Prediction.EntropyAmbiguity.Source.Cut
import SixBirdsBH.Evaporation.BellPreparation

noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder
set_option maxHeartbeats 2000000
namespace SixBirdsBH.Prediction.EntropyAmbiguity.Source
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Evaporation.GeometricFrontier
variable {W : Type*} [Fintype W] [DecidableEq W]

def pairFlag (a b : W) : Basis W := fun q => if q=a ∨ q=b then 1 else 0

theorem pairFlag_ne_zero (a b : W) : zeroWord W ≠ pairFlag a b := by
  intro h
  have hh:=congrFun h a
  norm_num [zeroWord,pairFlag] at hh

theorem pair_support (a b : W) (hab : a≠b) (x : Basis W) :
    (x a=x b ∧ (fun q : PairOutside a b => x q.val)=zeroWord (PairOutside a b)) ↔
      x=zeroWord W ∨ x=pairFlag a b := by
  constructor
  · intro h
    have hh : x a=0 ∨ x a=1 := by
      have hl:=(x a).isLt
      have hh : (x a).val=0 ∨ (x a).val=1 := by omega
      exact hh.imp Fin.ext Fin.ext
    rcases hh with hz|ho
    · left;funext q
      by_cases ha : q=a
      · subst q;exact hz
      · by_cases hb : q=b
        · subst q;exact h.1.symm.trans hz
        · exact congrFun h.2 ⟨q,ha,hb⟩
    · right;funext q
      by_cases ha : q=a
      · subst q;simp [pairFlag,ho]
      · by_cases hb : q=b
        · subst q;simpa [pairFlag] using h.1.symm.trans ho
        · simpa [pairFlag,ha,hb] using congrFun h.2 ⟨q,ha,hb⟩
  · rintro (rfl|rfl)
    · exact ⟨rfl,rfl⟩
    · constructor
      · simp [pairFlag,hab,Ne.symm hab]
      · funext q;simp [pairFlag,q.property.1,q.property.2,zeroWord]

theorem local_bell_column (x : Basis Bool) :
    cliffordCircuitMatrix bellWord x (zeroWord Bool)=
      if x false=x true then hadamardCoefficient else 0 := by
  have h:=SixBirdsBH.Examples.bellCircuit_zero_column (twoBasisEquiv x)
  change relocate twoBasisEquiv (cliffordCircuitMatrix bellWord) (twoBasisEquiv x)
    (twoBasisEquiv (zeroWord Bool)) = _ at h
  simpa only [relocate,Matrix.submatrix_apply,Equiv.symm_apply_apply] using h

theorem pair_bell_column (a b : W) (hab : a≠b) (x : Basis W) :
    cliffordCircuitMatrix (pairWord a b hab bellWord) x (zeroWord W) =
      catKet (zeroWord W) (pairFlag a b) x := by
  rw [mapped_pair_word_entry]
  have hz : pairBits a b (zeroWord W)=zeroWord Bool := by funext q;cases q <;> rfl
  rw [hz,local_bell_column]
  change (if x a=x b then hadamardCoefficient else 0) *
    (if (fun q : PairOutside a b=>x q.val)=zeroWord (PairOutside a b) then 1 else 0) = _
  have hc : catKet (zeroWord W) (pairFlag a b) x =
      if x=zeroWord W ∨ x=pairFlag a b then hadamardCoefficient else 0 := by
    by_cases hx : x=zeroWord W
    · subst x;simp [catKet,pairFlag_ne_zero]
    · by_cases hy : x=pairFlag a b <;> simp [catKet,hx,hy,Ne.symm (pairFlag_ne_zero a b)]
  simp only [hc,← pair_support a b hab x]
  by_cases he : x a=x b <;>
    by_cases ho : (fun q : PairOutside a b=>x q.val)=zeroWord (PairOutside a b) <;>
      simp [he,ho]

theorem pair_bell_density (a b : W) (hab : a≠b) :
    circuitZeroDensity (pairWord a b hab bellWord)=
      catDensity (zeroWord W) (pairFlag a b) (pairFlag_ne_zero a b) := by
  apply density_ext
  ext x y
  change ((basisState (zeroWord W)).encode _ _).matrix x y=_
  rw [SixBirdsBH.Examples.basis_encoded_matrix,pair_bell_column,pair_bell_column]
  rfl

#print axioms pair_support
#print axioms local_bell_column
#print axioms pair_bell_column
#print axioms pair_bell_density
end SixBirdsBH.Prediction.EntropyAmbiguity.Source
