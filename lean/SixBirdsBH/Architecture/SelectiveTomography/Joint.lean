import SixBirdsBH.Architecture.SelectiveTomography.Reference

noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder
namespace SixBirdsBH.Architecture.SelectiveTomography
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Decoding
open SixBirdsBH.Instruments SixBirdsBH.Access SixBirdsBH.Architecture
open SixBirdsBH.Architecture.NativeTomography
set_option maxHeartbeats 2600000
variable {I J Ω L : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype Ω] [DecidableEq Ω] [Fintype L]

/-- Relabel an actual instrument, with completeness derived from its Kraus sum. -/
def chartInstrument (e : I ≃ J) (N : Instrument I I Ω L) : Instrument J J Ω L where
  op ω l := relocate e (N.op ω l)
  complete := by
    simp_rw [← relocate_adjoint,← relocate_mul]
    have hs : (∑ ω,∑ l,relocate e ((N.op ω l)ᴴ*N.op ω l))=
        relocate e (∑ ω,∑ l,(N.op ω l)ᴴ*N.op ω l) := by
      ext x y
      simp [relocate,Matrix.sum_apply]
    rw [hs,N.complete,relocate_one]

variable {P R : Type*} [Fintype P] [DecidableEq P] [Fintype R] [DecidableEq R]

/-- An actual declared instrument on the PHYSICAL complement. External R is
not part of this carrier. No implementation bill is assigned to arbitrary N. -/
def complementInstrument (A : Finset P)
    (N : Instrument (Basis (Unselected A)) (Basis (Unselected A)) Ω L) :=
  chartInstrument (outputChart A).symm (N.withReference (Basis (Selected A)))

theorem complement_operator (A : Finset P)
    (N : Instrument (Basis (Unselected A)) (Basis (Unselected A)) Ω L) (ω : Ω) (l : L) :
    relocate (outputChart A) ((complementInstrument A N).op ω l)=
      (1 : CMatrix (Basis (Selected A)) _) ⊗ₖ N.op ω l := by
  exact relocate_inverse _ _

/-- Both actual histories are retained; no incompatible simultaneous record
or Lüders replacement is introduced. -/
def selectiveJoint (A : Finset P) (s : Selected A → Fin 4)
    (N : Instrument (Basis (Unselected A)) (Basis (Unselected A)) Ω L) :=
  (multiProgram (selectiveWord A s)).comp (complementInstrument A N)

theorem selective_joint_operator (A : Finset P) (s : Selected A → Fin 4)
    (N : Instrument (Basis (Unselected A)) (Basis (Unselected A)) Ω L)
    (h : MultiHistory (selectiveWord A s)) (ω : Ω) (l : L) :
    relocate (outputChart A) ((selectiveJoint A s N).op (h,ω) ((),l))=
      (multiProgram (nativeWord s)).op (localHistory A s h) () ⊗ₖ N.op ω l := by
  change relocate (outputChart A)
    ((complementInstrument A N).op ω l*(multiProgram (selectiveWord A s)).op h ())=_
  rw [relocate_mul,complement_operator,selective_program_operator,
    ← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]
  rfl

/-- Whole-operator factorization, including arbitrary external reference and
all off-diagonal R/U blocks. -/
theorem selective_joint_reference_operator (A : Finset P) (s : Selected A → Fin 4)
    (N : Instrument (Basis (Unselected A)) (Basis (Unselected A)) Ω L)
    (h : MultiHistory (selectiveWord A s)) (ω : Ω) (l : L) :
    relocate (referenceSelectionChart (R:=R) A)
      (((selectiveJoint A s N).withReference R).op (h,ω) ((),l))=
      ((1 : CMatrix R R) ⊗ₖ N.op ω l) ⊗ₖ
        (multiProgram (nativeWord s)).op (localHistory A s h) () := by
  ext ⟨⟨r,u⟩,a⟩ ⟨⟨t,v⟩,b⟩
  change (1 : CMatrix R R) r t*(selectiveJoint A s N).op (h,ω) ((),l)
      ((outputChart A).symm (a,u)) ((outputChart A).symm (b,v))=_
  have hm := congrArg (fun X : CMatrix (Basis (Selected A) × Basis (Unselected A)) _ =>
    X (a,u) (b,v)) (selective_joint_operator A s N h ω l)
  change (selectiveJoint A s N).op (h,ω) ((),l)
      ((outputChart A).symm (a,u)) ((outputChart A).symm (b,v))=
      (multiProgram (nativeWord s)).op (localHistory A s h) () a b*N.op ω l u v at hm
  rw [hm]
  simp only [Matrix.kronecker_apply]
  ring

/-- Actual sequential cq channel, keeping all quantum output. This preserves
correlations; it does not assert unchanged conditional complement states. -/
theorem selective_joint_recorded (A : Finset P) (s : Selected A → Fin 4)
    (N : Instrument (Basis (Unselected A)) (Basis (Unselected A)) Ω L)
    (ρ : Density (Basis P)) :
    (selectiveJoint A s N).recorded.apply ρ=
      (multiProgram (selectiveWord A s)).sequential (complementInstrument A N) ρ :=
  Instrument.comp_recorded _ _ _

theorem selective_joint_first_marginal (A : Finset P) (s : Selected A → Fin 4)
    (N : Instrument (Basis (Unselected A)) (Basis (Unselected A)) Ω L)
    (ρ : Density (Basis P)) (h : MultiHistory (selectiveWord A s)) :
    (∑ ω,(selectiveJoint A s N).probability (h,ω) ρ)=
      (multiProgram (selectiveWord A s)).probability h ρ :=
  Instrument.comp_probability_first _ _ _ _

/-- Exact branch formula on arbitrary complex matrices, with the actual
hidden Kraus sum of N retained (not one fictitious Kraus). -/
theorem selective_joint_reference_branch (A : Finset P) (s : Selected A → Fin 4)
    (N : Instrument (Basis (Unselected A)) (Basis (Unselected A)) Ω L)
    (h : MultiHistory (selectiveWord A s)) (ω : Ω) (X : CMatrix (R × Basis P) _) :
    relocate (referenceSelectionChart (R:=R) A)
      (((selectiveJoint A s N).withReference R).branch (h,ω) X)=
      krausMap (fun l : L => ((1 : CMatrix R R) ⊗ₖ N.op ω l) ⊗ₖ
        (multiProgram (nativeWord s)).op (localHistory A s h) ())
        (relocate (referenceSelectionChart A) X) := by
  simp only [Instrument.branch,krausMap,Fintype.sum_prod_type,Fintype.sum_unique]
  have hs (f : L → CMatrix (R × Basis P) _) :
      relocate (referenceSelectionChart (R:=R) A) (∑ l,f l)=
        ∑ l,relocate (referenceSelectionChart (R:=R) A) (f l) := by
    ext x y
    simp [relocate,Matrix.sum_apply]
  rw [hs]
  apply Finset.sum_congr rfl
  intro l _
  simp only [show (default : Unit)=() from rfl,relocate_mul,relocate_adjoint,
    selective_joint_reference_operator]

variable {V E : Type*} {n : ℕ} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {order : V ≃ Fin n}

/-- Arbitrary original correlated source at every cut. A may in particular be
any physical subset of current radiation; N acts only its physical complement,
so it cannot access original E/Ref/E_F. No desired source property is assumed. -/
theorem original_joint_reference_branch (S : LegalSchedule order)
    (ρ₀ : Density (Basis V × Basis E)) (t : ℕ) (A : Finset V)
    (s : Selected A → Fin 4)
    (N : Instrument (Basis (Unselected A)) (Basis (Unselected A)) Ω L)
    (h : MultiHistory (selectiveWord A s)) (ω : Ω) :
    relocate (referenceSelectionChart (R:=Basis E) A)
      (((selectiveJoint A s N).withReference (Basis E)).branch (h,ω)
        ((S.state ρ₀ t).reindex (Equiv.prodComm _ _)).matrix)=
      krausMap (fun l : L => ((1 : CMatrix (Basis E) _) ⊗ₖ N.op ω l) ⊗ₖ
        (multiProgram (nativeWord s)).op (localHistory A s h) ())
        (relocate (referenceSelectionChart A)
          ((S.state ρ₀ t).reindex (Equiv.prodComm _ _)).matrix) :=
  selective_joint_reference_branch A s N h ω _

#print axioms complement_operator
#print axioms selective_joint_operator
#print axioms selective_joint_reference_operator
#print axioms selective_joint_recorded
#print axioms selective_joint_first_marginal
#print axioms selective_joint_reference_branch
#print axioms original_joint_reference_branch
end SixBirdsBH.Architecture.SelectiveTomography
