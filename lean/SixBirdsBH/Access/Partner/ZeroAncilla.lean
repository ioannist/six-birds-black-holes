import SixBirdsBH.Access.Partner.NativeZero
import SixBirdsBH.Decoding.NativeClassicalOutput.Code

noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder
namespace SixBirdsBH.P74AllCapZero
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
  SixBirdsBH.Instruments SixBirdsBH.Decoding SixBirdsBH.Access

/-- The a=0 branch is the original wire type, not a redundant fresh register. -/
def FreshBasis : ℕ → Type
  | 0 => Unit
  | a+1 => Basis (Fin (a+1))
instance freshFintype (a : ℕ) : Fintype (FreshBasis a) := by
  cases a <;> dsimp [FreshBasis] <;> infer_instance
instance freshDecidable (a : ℕ) : DecidableEq (FreshBasis a) := by
  cases a <;> dsimp [FreshBasis] <;> infer_instance

def freshZero : (a : ℕ) → FreshBasis a
  | 0 => ()
  | a+1 => zeroWord (Fin (a+1))
def bitsChart : (a : ℕ) → Basis (AncillaWires Bool a) ≃ (Basis Bool × FreshBasis a)
  | 0 => { toFun := fun x => (x,()), invFun := Prod.fst,
           left_inv := fun _ => rfl, right_inv := fun ⟨_,u⟩ => by cases u; rfl }
  | a+1 => sumBasisEquiv Bool (Fin (a+1))
def appendZero (a : ℕ) (x : Basis Bool) : Basis (AncillaWires Bool a) :=
  (bitsChart a).symm (x,freshZero a)
def oldBits (a : ℕ) (z : Basis (AncillaWires Bool a)) := (bitsChart a z).1
def freshBits (a : ℕ) (z : Basis (AncillaWires Bool a)) := (bitsChart a z).2

/-- Exact entire-reference preparation return, including every offdiagonal cell. -/
theorem prepare_reference {R : Type*} [Fintype R] [DecidableEq R]
    (a : ℕ) (ρ : Density (R × Basis Bool)) :
    (((ancillaPrepare (W:=Bool) a).withReference R).apply ρ).reindex
      (referenceTraceChart R (bitsChart a))=ρ.tensor (basisState (freshZero a)) := by
  cases a with
  | zero =>
    apply density_ext
    ext ⟨⟨r,x⟩,u⟩ ⟨⟨s,y⟩,v⟩
    cases u; cases v
    simp [ancillaPrepare,isometryFamily,KrausFamily.apply,krausMap,
      KrausFamily.withReference,Matrix.one_kronecker_one,Density.reindex,
      referenceTraceChart,bitsChart,freshZero,Density.tensor,basisState,
      Density.pure,Matrix.vecMulVec]
  | succ a =>
      simpa only [ancillaPrepare,bitsChart,freshZero] using
        (appendBasisFamily_reference
          (I := Basis (Bool ⊕ Fin (a+1)))
          (O := Basis Bool) (T := Basis (Fin (a+1))) (R := R)
          (sumBasisEquiv Bool (Fin (a+1))) (zeroWord (Fin (a+1))) ρ)

theorem prepared_entry {R : Type*} [Fintype R] [DecidableEq R]
    (a : ℕ) (ρ : Density (R × Basis Bool)) (r s : R)
    (z w : Basis (AncillaWires Bool a)) :
    (((ancillaPrepare (W:=Bool) a).withReference R).apply ρ).matrix (r,z) (s,w)=
      if freshBits a z=freshZero a ∧ freshBits a w=freshZero a then
        ρ.matrix (r,oldBits a z) (s,oldBits a w) else 0 := by
  have h := congrArg (fun σ => σ.matrix
    ((r,oldBits a z),freshBits a z) ((s,oldBits a w),freshBits a w))
    (prepare_reference a ρ)
  change (((ancillaPrepare (W:=Bool) a).withReference R).apply ρ).matrix
      (r,(bitsChart a).symm (bitsChart a z))
      (s,(bitsChart a).symm (bitsChart a w))=
    (ρ.tensor (basisState (freshZero a))).matrix
      ((r,oldBits a z),freshBits a z) ((s,oldBits a w),freshBits a w) at h
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply] at h
  by_cases hz : (bitsChart a z).2=freshZero a <;>
    by_cases hw : (bitsChart a w).2=freshZero a <;>
    simpa [Density.reindex,referenceTraceChart,oldBits,freshBits,
      Density.tensor,basisState,Density.pure,Matrix.vecMulVec,hz,hw] using h

/-- The empty native prefix has exactly the actual FULL-Z projector as its word. -/
theorem empty_terminal_operator {W : Type*} [Fintype W] [DecidableEq W]
    (q : W) (h : MultiHistory (terminalZProgram q ([] : List (GateLayer W)))) :
    programWord MultiInstruction.instrument (terminalZProgram q []) h=
      (basisState (terminalZOutcome q [] h)).matrix := by
  change programWord MultiInstruction.instrument
    (layerInstructions ([] : List (GateLayer W))++[allZInstruction q]) h=_
  rw [layer_final_word,allZ_operator]
  simp only [layerWordMatrix,Matrix.mul_one,terminalZOutcome]

section Paired
variable {R Ω B : Type*} [Fintype R] [DecidableEq R]
  [Fintype Ω] [DecidableEq Ω] [Fintype B] [DecidableEq B]
variable (M : FinitePOVM R Ω) (hM : ∀ r,M.effect r*M.effect r=M.effect r)

/-- A complete actual disjoint record instrument; no success or source fields. -/
def pairedZ (J : Type*) [Fintype J] [DecidableEq J] :=
  disjointRecorded M (basisPOVM J) hM basis_povm_projective

theorem paired_native_operator (a : ℕ) (q : AncillaWires Bool a)
    (b : Ω) (h : MultiHistory (terminalZProgram q
      ([] : List (GateLayer (AncillaWires Bool a))))) :
    (pairedZ M hM (Basis (AncillaWires Bool a))).op
      (b,terminalZOutcome q [] h) ((),())=
        M.effect b ⊗ₖ programWord MultiInstruction.instrument (terminalZProgram q []) h := by
  let z : Basis (AncillaWires Bool a) :=
    terminalZOutcome q ([] : List (GateLayer (AncillaWires Bool a))) h
  have hw : programWord MultiInstruction.instrument (terminalZProgram q []) h=
      (basisState z).matrix := empty_terminal_operator q h
  rw [hw]
  change ((1 : CMatrix R R) ⊗ₖ (basisState z).matrix)*
    (M.effect b ⊗ₖ (1 : CMatrix (Basis (AncillaWires Bool a))
      (Basis (AncillaWires Bool a))))=M.effect b ⊗ₖ (basisState z).matrix
  rw [←Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]

theorem paired_basis_probability {J : Type*} [Fintype J] [DecidableEq J]
    (ρ : Density (R × J)) (b : Ω) (z : J) :
    (pairedZ M hM J).probability (b,z) ρ=
      (∑ r,∑ s,M.effect b r s*ρ.matrix (s,z) (r,z)).re := by
  unfold pairedZ
  rw [disjoint_record_probability]
  simp [Matrix.trace,Matrix.mul_apply,Matrix.kronecker_apply,Fintype.sum_prod_type,
    basisPOVM,basisState,Density.pure,Matrix.vecMulVec,ite_mul,mul_ite]

theorem prepared_paired_probability (a : ℕ) (ρ : Density (R × Basis Bool))
    (b : Ω) (z : Basis (AncillaWires Bool a)) :
    (pairedZ M hM (Basis (AncillaWires Bool a))).probability (b,z)
      (((ancillaPrepare (W:=Bool) a).withReference R).apply ρ)=
      if freshBits a z=freshZero a then
        (pairedZ M hM (Basis Bool)).probability (b,oldBits a z) ρ else 0 := by
  rw [paired_basis_probability,paired_basis_probability]
  by_cases hz : freshBits a z=freshZero a <;>
    simp [prepared_entry,hz]

def preparedWholeLaw (a : ℕ) (f : (Ω × Basis (AncillaWires Bool a)) → B)
    (ρ : Density (R × Basis Bool)) : FiniteLaw B :=
  ((pairedZ M hM (Basis (AncillaWires Bool a))).outcomeLaw
    (((ancillaPrepare (W:=Bool) a).withReference R).apply ρ)).push f

/-- Every function of the ENTIRE actual paired record, with the same fixed f. -/
theorem prepared_whole_law (a : ℕ)
    (f : (Ω × Basis (AncillaWires Bool a)) → B) (ρ : Density (R × Basis Bool)) :
    preparedWholeLaw M hM a f ρ=
      ((pairedZ M hM (Basis Bool)).outcomeLaw ρ).push
        (fun h => f (h.1,appendZero a h.2)) := by
  apply FiniteLaw.ext
  intro k
  change (∑ h : Ω × Basis (AncillaWires Bool a),if f h=k then
    (pairedZ M hM (Basis (AncillaWires Bool a))).probability h
      (((ancillaPrepare (W:=Bool) a).withReference R).apply ρ) else 0)=
    ∑ h : Ω × Basis Bool,if f (h.1,appendZero a h.2)=k then
      (pairedZ M hM (Basis Bool)).probability h ρ else 0
  simp only [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro b _
  calc
    _=∑ p : Basis Bool × FreshBasis a,if p.2=freshZero a then
        (if f (b,(bitsChart a).symm p)=k then
          (pairedZ M hM (Basis Bool)).probability (b,p.1) ρ else 0) else 0 := by
      rw [←(bitsChart a).sum_comp]
      apply Finset.sum_congr rfl
      intro z _
      rw [prepared_paired_probability]
      by_cases hz : (bitsChart a z).2=freshZero a <;>
        simp [oldBits,freshBits,hz]
    _=_ := by simp [Fintype.sum_prod_type,appendZero]
end Paired
end SixBirdsBH.P74AllCapZero
