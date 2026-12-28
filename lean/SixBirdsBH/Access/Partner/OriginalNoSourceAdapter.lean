import SixBirdsBH.Access.Partner.SourceBlocks

/-! Canonical original source encoding. Author /root/named_native_review.
Root checked the matrix entries and rectangular composition proofs.
Actual physical averaged-formation source, with inaccessible E_F traced.
A is formation, B outgoing; logical C is encoded into physical CD.
J_d is a proof coordinate, NOT an extra free physical decoding operation.
No all-conditioned-formation or E_F-output product claim is made. -/
noncomputable section
set_option maxHeartbeats 4000000
open scoped BigOperators Matrix Kronecker ComplexOrder
namespace SixBirdsBH.P3OriginalNoSourceAdapter
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
  SixBirdsBH.Instruments SixBirdsBH.Decoding SixBirdsBH.Access
open SixBirdsBH.Exploration.PartnerHistory

abbrev Logical := (Qubit × Qubit) × Qubit

def diaryPhase (d : Bool) (b : Qubit) : ℂ := if d ∧ b=1 then -1 else 1

def logicalEncoding (d : Bool) : CMatrix (Qubit × Qubit) Qubit :=
  fun z b => diaryPhase d b*bellBasisUnitary z (b,0)

/-- Fixed original A=I/2, B-logical-C Bell source in the AB/C chart. -/
def logicalSource : CMatrix Logical Logical :=
  fun p q => (1/2 : ℂ)*(1 : CMatrix Qubit Qubit) p.1.1 q.1.1*
    (bellDensity Qubit).matrix (p.1.2,p.2) (q.1.2,q.2)

def physicalEncoding (d : Bool) : CMatrix Quad Logical :=
  (1 : CMatrix (Qubit × Qubit) (Qubit × Qubit)) ⊗ₖ logicalEncoding d

private theorem encoding_entry (d : Bool) (c e b : Qubit) :
    logicalEncoding d (c,e) b=
      if c=e then hadamardCoefficient*(if b=1 ∧ c=1 then (-1 : ℂ) else 1)*
        diaryPhase d b else 0 := by
  cases d <;> fin_cases c <;> fin_cases e <;> fin_cases b <;>
    norm_num [logicalEncoding,diaryPhase,bellBasisUnitary,bellWord_matrix,
      Matrix.mul_apply,Matrix.kronecker_apply,Matrix.one_apply,SingleClifford.matrix,
      cxMatrix,Fintype.sum_prod_type,Fin.sum_univ_succ,Qubit] <;> ring

theorem logical_encoding_isometry (d : Bool) : IsEncoding (logicalEncoding d) := by
  have hs : (starRingEnd ℂ) hadamardCoefficient=hadamardCoefficient :=
    hadamardCoefficient_star
  have hh : hadamardCoefficient*hadamardCoefficient=(1/2 : ℂ) := by
    simpa only [hadamardCoefficient_star] using hadamardCoefficient_norm
  ext b c
  cases d <;> fin_cases b <;> fin_cases c <;>
    norm_num [Matrix.mul_apply,Matrix.conjTranspose_apply,Fintype.sum_prod_type,
      Fin.sum_univ_succ,Qubit,encoding_entry,diaryPhase,Matrix.one_apply,hs,hh]

theorem physical_encoding_isometry (d : Bool) : IsEncoding (physicalEncoding d) :=
  local_product_isometry 1 _ (by simp [IsEncoding]) (logical_encoding_isometry d)

/-- The declared physical target is exactly logical Z through J_d. -/
theorem target_intertwine (d : Bool) (t : Qubit) :
    partnerPOVM.effect t*logicalEncoding d=logicalEncoding d*zPOVM.effect t := by
  rw [actual_target_XX]
  ext ⟨c,e⟩ b
  cases d <;> fin_cases t <;> fin_cases c <;> fin_cases e <;> fin_cases b <;>
    norm_num [Matrix.mul_apply,Matrix.smul_apply,Matrix.add_apply,
      Matrix.kronecker_apply,Matrix.one_apply,xMatrix,zPOVM,basisState,Density.pure,
      Matrix.vecMulVec,Fintype.sum_prod_type,Fin.sum_univ_succ,Qubit,
      encoding_entry,diaryPhase] <;> ring

theorem target_pullback (d : Bool) (t : Qubit) :
    (logicalEncoding d)ᴴ*partnerPOVM.effect t*logicalEncoding d=zPOVM.effect t := by
  rw [Matrix.mul_assoc,target_intertwine,← Matrix.mul_assoc,logical_encoding_isometry,
    Matrix.one_mul]

/-- Explicit ACTUAL source entries derived from the signed native source word. -/
private theorem original_source_entry (d : Bool) (a b c e f g h i : Qubit) :
    (preparedPhysical d).matrix ((a,b),(c,e)) ((f,g),(h,i))=
      if a=f ∧ c=e ∧ h=i then
        (1/8 : ℂ)*diaryPhase d b*diaryPhase d g*
          (if b=1 ∧ c=1 then -1 else 1)*(if g=1 ∧ h=1 then -1 else 1)
      else 0 := by
  rw [original_source_pauli_expansion,relocate_smul,relocate_sum]
  simp only [relocate_smul,output_pauli_factor,Matrix.smul_apply,Matrix.sum_apply,
    Matrix.kronecker_apply]
  by_cases haf : a=f
  · subst f
    cases d <;> fin_cases b <;> fin_cases c <;> fin_cases e <;>
      fin_cases g <;> fin_cases h <;> fin_cases i <;>
      norm_num [sourceWeight,inputBit,outputPauli,phase,qubitPauli,xMatrix,zMatrix,
        diaryPhase,Matrix.mul_apply,Matrix.one_apply,Fin.sum_univ_succ,Qubit]
  · simp [haf,Matrix.one_apply]

private theorem encoded_source_entry (d : Bool) (a b f g : Qubit)
    (z w : Qubit × Qubit) :
    (physicalEncoding d*logicalSource*(physicalEncoding d)ᴴ) ((a,b),z) ((f,g),w)=
      (1/4 : ℂ)*(1 : CMatrix Qubit Qubit) a f*
        logicalEncoding d z b*star (logicalEncoding d w g) := by
  fin_cases a <;> fin_cases b <;> fin_cases f <;> fin_cases g <;>
  simp [physicalEncoding,logicalSource,Matrix.mul_apply,Matrix.conjTranspose_apply,
    Matrix.kronecker_apply,Matrix.one_apply,bell_density_entry,
    Fintype.sum_prod_type,Finset.sum_mul,mul_ite,ite_mul] <;> ring <;> simp

/-- Original constructor -> independent formation and the actual encoded Bell.
No Bell marginal or desired source identity is assumed as a record field. -/
theorem original_source_encoding (d : Bool) :
    (preparedPhysical d).matrix=
      physicalEncoding d*logicalSource*(physicalEncoding d)ᴴ := by
  have hs : (starRingEnd ℂ) hadamardCoefficient=hadamardCoefficient :=
    hadamardCoefficient_star
  have hh : hadamardCoefficient*hadamardCoefficient=(1/2 : ℂ) := by
    simpa only [hadamardCoefficient_star] using hadamardCoefficient_norm
  ext ⟨⟨a,b⟩,⟨c,e⟩⟩ ⟨⟨f,g⟩,⟨h,i⟩⟩
  rw [original_source_entry,encoded_source_entry]
  by_cases haf : a=f
  · subst f
    cases d <;> fin_cases b <;> fin_cases c <;> fin_cases e <;>
      fin_cases g <;> fin_cases h <;> fin_cases i <;>
      norm_num [encoding_entry,diaryPhase,Matrix.one_apply,hs,hh] <;>
      ring_nf <;> norm_num [pow_two,hh]
  · simp [haf,Matrix.one_apply]

theorem original_cut2_source_encoding (d : Bool) :
    (((originalFull d 2).marginalRight).reindex physicalChart).matrix=
      physicalEncoding d*logicalSource*(physicalEncoding d)ᴴ := by
  rw [original_physical_return d 2 (by decide)]
  exact original_source_encoding d

/-- The ACTUAL XX_CD target branch returns to logical C's Z branch. -/
theorem original_target_encoding (d : Bool) (t : Qubit) :
    globalTarget t*(preparedPhysical d).matrix*globalTarget t=
      physicalEncoding d*
        (((1 : CMatrix (Qubit × Qubit) (Qubit × Qubit)) ⊗ₖ zPOVM.effect t)*
          logicalSource*((1 : CMatrix (Qubit × Qubit) (Qubit × Qubit)) ⊗ₖ zPOVM.effect t))*
        (physicalEncoding d)ᴴ := by
  let Zt : CMatrix Logical Logical :=
    (1 : CMatrix (Qubit × Qubit) (Qubit × Qubit)) ⊗ₖ zPOVM.effect t
  have hi : globalTarget t*physicalEncoding d=physicalEncoding d*Zt := by
    change ((1 : CMatrix (Qubit × Qubit) (Qubit × Qubit)) ⊗ₖ partnerPOVM.effect t)*
        ((1 : CMatrix (Qubit × Qubit) (Qubit × Qubit)) ⊗ₖ logicalEncoding d)=
      ((1 : CMatrix (Qubit × Qubit) (Qubit × Qubit)) ⊗ₖ logicalEncoding d)*
        ((1 : CMatrix (Qubit × Qubit) (Qubit × Qubit)) ⊗ₖ zPOVM.effect t)
    rw [← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul]
    simp only [Matrix.one_mul,target_intertwine]
  have ht : (globalTarget t)ᴴ=globalTarget t := by
    simp [globalTarget,Matrix.conjTranspose_kronecker,
      (partnerPOVM.positive t).isHermitian.eq]
  have hz : Ztᴴ=Zt := by
    simp [Zt,Matrix.conjTranspose_kronecker,(zPOVM.positive t).isHermitian.eq]
  have hr := congrArg Matrix.conjTranspose hi
  simp only [Matrix.conjTranspose_mul,ht,hz] at hr
  rw [original_source_encoding]
  change globalTarget t*(physicalEncoding d*logicalSource*(physicalEncoding d)ᴴ)*
      globalTarget t=physicalEncoding d*(Zt*logicalSource*Zt)*(physicalEncoding d)ᴴ
  calc
    _=(globalTarget t*physicalEncoding d)*logicalSource*
      ((physicalEncoding d)ᴴ*globalTarget t) := by simp only [Matrix.mul_assoc]
    _=(physicalEncoding d*Zt)*logicalSource*(Zt*(physicalEncoding d)ᴴ) := by rw [hi,hr]
    _=_ := by simp only [Matrix.mul_assoc]

/-- Every AB-local rectangular Kraus operator commutes through the early
encoding. This transports actual NO coarse branches and their fine sums. -/
theorem local_operator_intertwine {O : Type*} [Fintype O] [DecidableEq O]
    (d : Bool) (L : CMatrix O (Qubit × Qubit)) :
    (L ⊗ₖ (1 : CMatrix (Qubit × Qubit) (Qubit × Qubit)))*physicalEncoding d=
      ((1 : CMatrix O O) ⊗ₖ logicalEncoding d)*(L ⊗ₖ (1 : CMatrix Qubit Qubit)) := by
  rw [physicalEncoding,← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul]
  simp

/-- Same actual physical early instrument; the pullback is a proof coordinate.
Fresh-zero preparation, prefix gates, full readout and discard may all be in E. -/
def pullEarly {O Ω K : Type*} [Fintype O] [DecidableEq O]
    [Fintype Ω] [DecidableEq Ω] [Fintype K]
    (d : Bool) (E : Instrument (Qubit × Qubit) O Ω K) : Instrument Qubit O Ω K where
  op a k := E.op a k*logicalEncoding d
  complete := by
    simp only [Matrix.conjTranspose_mul]
    calc
      _=(logicalEncoding d)ᴴ*(∑ a,∑ k,(E.op a k)ᴴ*E.op a k)*logicalEncoding d := by
        simp only [Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_assoc]
      _=1 := by rw [E.complete,Matrix.mul_one,logical_encoding_isometry]

theorem pull_early_branch {O Ω K : Type*} [Fintype O] [DecidableEq O]
    [Fintype Ω] [DecidableEq Ω] [Fintype K]
    (d : Bool) (E : Instrument (Qubit × Qubit) O Ω K) (a : Ω)
    (P : CMatrix Qubit Qubit) :
    (pullEarly d E).branch a P=
      E.branch a (logicalEncoding d*P*(logicalEncoding d)ᴴ) := by
  simp only [Instrument.branch,krausMap,pullEarly,Matrix.conjTranspose_mul,
    Matrix.mul_assoc]

end SixBirdsBH.P3OriginalNoSourceAdapter
