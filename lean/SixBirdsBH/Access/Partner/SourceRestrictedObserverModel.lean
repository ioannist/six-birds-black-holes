import SixBirdsBH.Access.Partner.SourceRestrictedDecoderReduction

/-! Canonical constructed source-restricted observer. Author /root/control_memory_return.
Root checked the original-source proof and same-program reduction.
Constructed source-restricted observer: actual formation-Z first, then actual
binary Bell, retaining BOTH outcomes. The actual physical averaged source has
A independently I/2, so forgetting formation-Z returns the full binary Lüders
physical branches on BOTH d. Its all-input binary Gram effect is different.
E_F is traced; no conditioned-formation or purified-output return is asserted.
Original J_D/native recognition and all-time scope remain separate. -/
noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder
namespace SixBirdsBH.P3SourceRestrictedObserverModel
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
  SixBirdsBH.Instruments SixBirdsBH.Decoding SixBirdsBH.Access
open SixBirdsBH.Exploration.PartnerHistory SixBirdsBH.P3InfallerRecognition

def formationEffect (f : Qubit) : CMatrix BellOutcome BellOutcome :=
  zPOVM.effect f ⊗ₖ (1 : CMatrix Qubit Qubit)
def formationLift (f : Qubit) : CMatrix Quad Quad :=
  formationEffect f ⊗ₖ (1 : CMatrix EarlyZOutcome EarlyZOutcome)
def bellLift (b : Bool) : CMatrix Quad Quad :=
  binaryBellPOVM.effect b ⊗ₖ (1 : CMatrix EarlyZOutcome EarlyZOutcome)

def observer : Instrument BellOutcome BellOutcome (Qubit × Bool) (Unit × Unit) :=
  (luders (leftPOVM (J:=Qubit) zPOVM)
    (leftPOVM_projective zPOVM zPOVM_projective)).comp
      (luders binaryBellPOVM binary_bell_projective)
def bit (a : Qubit × Bool) : Bool := a.2

theorem observer_operator (f : Qubit) (b : Bool) :
    observer.op (f,b) ((),())=binaryBellPOVM.effect b*formationEffect f := rfl

private theorem formation_hermitian (f : Qubit) : (formationEffect f)ᴴ=formationEffect f := by
  simp only [formationEffect,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
    (zPOVM.positive f).isHermitian.eq]

private theorem physical_branch (P : CMatrix Quad Quad) (f : Qubit) (b : Bool) :
    (localLift observer).branch (f,b) P=
      bellLift b*(formationLift f*P*formationLift f)*bellLift b := by
  have hop : (localLift observer).op (f,b) ((),())=bellLift b*formationLift f := by
    change (binaryBellPOVM.effect b*formationEffect f) ⊗ₖ
      (1 : CMatrix EarlyZOutcome EarlyZOutcome)=_
    rw [bellLift,formationLift,← Matrix.mul_kronecker_mul,Matrix.one_mul]
  have hB : (bellLift b)ᴴ=bellLift b := by
    simp only [bellLift,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
      (binaryBellPOVM.positive b).isHermitian.eq]
  have hF : (formationLift f)ᴴ=formationLift f := by
    simp only [formationLift,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
      formation_hermitian]
  simp only [Instrument.branch,krausMap,Fintype.sum_prod_type,Fintype.sum_unique,hop,
    Matrix.conjTranspose_mul,hB,hF,Matrix.mul_assoc]

private theorem source_entry (d : Bool) (a b c e : Qubit) (z w : EarlyZOutcome) :
    (preparedPhysical d).matrix ((a,b),z) ((c,e),w)=
      (1/4:ℂ)*(1 : CMatrix Qubit Qubit) a c*
        SixBirdsBH.P3OriginalNoSourceAdapter.logicalEncoding d z b*
          star (SixBirdsBH.P3OriginalNoSourceAdapter.logicalEncoding d w e) := by
  rw [SixBirdsBH.P3OriginalNoSourceAdapter.original_source_encoding]
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases e <;>
    simp [SixBirdsBH.P3OriginalNoSourceAdapter.physicalEncoding,
      SixBirdsBH.P3OriginalNoSourceAdapter.logicalSource,Matrix.mul_apply,
      Matrix.conjTranspose_apply,Matrix.kronecker_apply,Matrix.one_apply,
      bell_density_entry,Fintype.sum_prod_type,Finset.sum_mul,mul_ite,ite_mul] <;> ring <;> simp

private theorem pinch_entry (P : CMatrix Quad Quad) (a b c e : Qubit)
    (z w : EarlyZOutcome) :
    (∑ f : Qubit,formationLift f*P*formationLift f) ((a,b),z) ((c,e),w)=
      if a=c then P ((a,b),z) ((c,e),w) else 0 := by
  by_cases hac : a=c
  · subst c
    simp [formationLift,formationEffect,zPOVM,basisState,Density.pure,Matrix.vecMulVec,
      Matrix.sum_apply,Matrix.mul_apply,Matrix.kronecker_apply,Matrix.one_apply,
      Fintype.sum_prod_type,Finset.sum_mul,apply_ite,ite_mul,mul_ite]
  · simp [formationLift,formationEffect,zPOVM,basisState,Density.pure,Matrix.vecMulVec,
      Matrix.sum_apply,Matrix.mul_apply,Matrix.kronecker_apply,Matrix.one_apply,
      Fintype.sum_prod_type,Finset.sum_mul,apply_ite,ite_mul,mul_ite,hac,eq_comm]

/-- Actual formation dephasing invariance, derived from the original source
constructor/encoding. The unknown formation bit is never disclosed or fixed. -/
theorem formation_dephasing_source (d : Bool) :
    (∑ f : Qubit,formationLift f*(preparedPhysical d).matrix*formationLift f)=
      (preparedPhysical d).matrix := by
  ext ⟨⟨a,b⟩,z⟩ ⟨⟨c,e⟩,w⟩
  rw [pinch_entry]
  by_cases hac : a=c
  · rw [if_pos hac]
  · rw [if_neg hac,source_entry]
    simp [Matrix.one_apply,hac]

/-- FULL quantum output equality of each coarse binary branch, uniform over
the actual original diary inputs; this is stronger than Boolean-law agreement. -/
theorem actual_coarse_binary_source_branch (d : Bool) (b : Bool) :
    (∑ f : Qubit,(localLift observer).branch (f,b) (preparedPhysical d).matrix)=
      bellLift b*(preparedPhysical d).matrix*bellLift b := by
  simp only [physical_branch]
  calc
    _=bellLift b*(∑ f : Qubit,formationLift f*(preparedPhysical d).matrix*formationLift f)*bellLift b := by
      simp only [Matrix.mul_sum,Matrix.sum_mul]
    _=_ := by rw [formation_dephasing_source]

theorem actual_no_source_correct :
    SixBirdsBH.P3SourceRestrictedDecoderReduction.NoSourceCorrect observer bit := by
  simpa [SixBirdsBH.P3SourceRestrictedDecoderReduction.NoSourceCorrect,bit,
    Fintype.sum_prod_type,Fintype.sum_bool,
    SixBirdsBH.P3SourceRestrictedDecoderReduction.physicalNo,bellLift] using
      actual_coarse_binary_source_branch false false

/-- Grouped YES input effect has zero 00,11 entry, while actual Q00 has 1/2.
The source-restricted physical contract therefore does NOT imply all-input hBell. -/
theorem not_all_input_binary_coarsening :
    ¬∀ b : Bool,(∑ a : Qubit × Bool,if bit a=b then
      (∑ k : Unit × Unit,(observer.op a k)ᴴ*observer.op a k) else 0)=binaryBellPOVM.effect b := by
  intro h
  have he (f : Qubit) :
      (observer.op (f,true) ((),()))ᴴ*observer.op (f,true) ((),())=
        formationEffect f*bellPOVM.effect (0,0)*formationEffect f := by
    rw [observer_operator,Matrix.conjTranspose_mul,formation_hermitian,
      (binaryBellPOVM.positive true).isHermitian.eq]
    change (formationEffect f*bellPOVM.effect (0,0))*
      (bellPOVM.effect (0,0)*formationEffect f)=_
    calc
      _=formationEffect f*(bellPOVM.effect (0,0)*bellPOVM.effect (0,0))*formationEffect f := by
        simp only [Matrix.mul_assoc]
      _=_ := by rw [bell_povm_projective]
  have hz : (∑ a : Qubit × Bool,if bit a=true then
      (∑ k : Unit × Unit,(observer.op a k)ᴴ*observer.op a k) else 0)
        ((0,0):BellOutcome) ((1,1):BellOutcome)=0 := by
    simp only [Fintype.sum_prod_type,Fintype.sum_bool,Fintype.sum_unique,bit,
      Bool.false_eq_true,ite_false,ite_true,zero_add,add_zero]
    simp_rw [he]
    simp [Matrix.sum_apply,formationEffect,zPOVM,basisState,Density.pure,Matrix.vecMulVec,
      Matrix.mul_apply,Matrix.kronecker_apply,Matrix.one_apply,
      Fintype.sum_prod_type,Fin.sum_univ_succ,Qubit]
  have hh := congrArg (fun P : CMatrix BellOutcome BellOutcome=>
    P ((0,0):BellOutcome) ((1,1):BellOutcome)) (h true)
  dsimp only at hh
  rw [hz] at hh
  norm_num [binaryBellPOVM,bell_zero_effect,bell_density_entry,Qubit] at hh

/-- A constructed nonempty source-correct case outside all-input correctness. -/
theorem constructed_strict_source_restricted_instance :
    SixBirdsBH.P3SourceRestrictedDecoderReduction.NoSourceCorrect observer bit ∧
      ¬∀ b : Bool,(∑ a : Qubit × Bool,if bit a=b then
        (∑ k : Unit × Unit,(observer.op a k)ᴴ*observer.op a k) else 0)=binaryBellPOVM.effect b :=
  ⟨actual_no_source_correct,not_all_input_binary_coarsening⟩

/-- The source-correct model receives the real native reduction with hNo
DISCHARGED: exact same ancilla count, word, selector, cap and depth. -/
theorem model_same_native_word_reduction
    {B : Type*} [Fintype B] {cap D : ℕ} (c : MultiCode Bool B cap D)
    (f : (Qubit × Bool) × SixBirdsBH.P3InfallerDecoderReduction.NativeOutcome c → Qubit)
    (hf : ∀ (d : Bool) (t : Qubit) (a : Qubit × Bool)
      (y : SixBirdsBH.P3InfallerDecoderReduction.NativeOutcome c),t≠f (a,y) →
        (SixBirdsBH.P3InfallerDecoderReduction.jointTarget observer
          (SixBirdsBH.P3InfallerDecoderReduction.nativeExterior c)).probability
            (t,(a,y)) (preparedPhysical d)=0) :
    ∃ a₀ : Qubit × Bool,bit a₀=false ∧
      0<SixBirdsBH.P3SourceRestrictedDecoderReduction.kappa observer a₀ ∧
      ∃ c' : MultiCode Bool Qubit cap D,c'.1=c.1 ∧ HEq c'.2.1 c.2.1 ∧
        HEq c'.2.2.1 c.2.2.1 ∧ ∀ (d : Bool) (t : Qubit)
          (y : SixBirdsBH.P3InfallerDecoderReduction.NativeOutcome c'),
          t≠SixBirdsBH.P3InfallerDecoderReduction.nativeHandler c' y →
            (SixBirdsBH.P3InfallerDecoderReduction.exteriorTarget
              (SixBirdsBH.P3InfallerDecoderReduction.nativeExterior c')).probability
                (t,y) (preparedPhysical d)=0 :=
  SixBirdsBH.P3SourceRestrictedDecoderReduction.same_native_word_decoder_reduction
    observer bit actual_no_source_correct c f hf

end SixBirdsBH.P3SourceRestrictedObserverModel
