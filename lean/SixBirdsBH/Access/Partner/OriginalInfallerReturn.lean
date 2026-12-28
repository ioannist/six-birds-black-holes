import SixBirdsBH.Access.Partner.InfallerDecoderReduction
import SixBirdsBH.Access.Partner.OriginalYesProduct
import SixBirdsBH.Instruments.TargetFirstCriterion

/-! Canonical actual original-source infaller return. Author /root/control_memory_return.
Checked before adoption; all source product premises are discharged below.
Actual original-source glue: no hproduct parameter remains. N's actual
binary measurement-correctness and the actual exterior status remain explicit.
Only retained PHYSICAL outputs are covered, after E_F is traced. This is not
an E_F/reference factorization, full J_D recognition or all-time theorem.
Uniform catalog splits below allow their two source labels to differ. -/
noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder
namespace SixBirdsBH.P3OriginalInfallerReturn
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
  SixBirdsBH.Instruments SixBirdsBH.Decoding SixBirdsBH.Access
open SixBirdsBH.Exploration.PartnerHistory SixBirdsBH.P3InfallerRecognition
open SixBirdsBH.P3InfallerDecoderReduction

/-- The exact generic interface is now supplied by the actual original-source
theorem. Both sides retain ALL complex CD entries without normalization. -/
theorem actual_source_product (d : Bool) (t : Qubit) :
    yesProjector*targetInput d t*yesProjector=
      (1/4:ℂ) • (bellPOVM.effect (0,0) ⊗ₖ sigma d t) := by
  have ht : targetInput d t=SixBirdsBH.P3OriginalYesProduct.targetSource d t := by
    unfold targetInput SixBirdsBH.P3OriginalYesProduct.targetSource
    rw [partnerLuders,reference_luders,luders_branch] <;> rfl
  have hs : sigma d t=SixBirdsBH.P3OriginalYesProduct.earlyTargetSource d t := by
    unfold sigma SixBirdsBH.P3OriginalYesProduct.earlyTargetSource
      SixBirdsBH.P3OriginalYesProduct.traceAB
    rw [ht]
  have hp : yesProjector=SixBirdsBH.P3OriginalYesProduct.yesEffect := rfl
  rw [hp,ht,hs]
  exact SixBirdsBH.P3OriginalYesProduct.original_target_yes_product d t

variable {O V Ω Y K L : Type*} [Fintype O] [DecidableEq O]
  [Fintype V] [DecidableEq V] [Fintype Ω] [DecidableEq Ω]
  [Fintype Y] [DecidableEq Y] [Fintype K] [Fintype L]

theorem actual_yes_branch
    (N : Instrument BellOutcome O Ω K) (bit : Ω → Bool)
    (hBell : ∀ q,(∑ a,if bit a=q then (∑ k,(N.op a k)ᴴ*N.op a k) else 0)=binaryBellPOVM.effect q)
    (E : Instrument EarlyZOutcome V Y L) (d : Bool) (t : Qubit)
    (a : Ω) (ha : bit a=true) (y : Y) :
    (jointTarget N E).branch (t,(a,y)) (preparedPhysical d).matrix=
      (1/4:ℂ) • (N.branch a (bellState (0,0)).matrix ⊗ₖ E.branch y (sigma d t)) :=
  yes_joint_branch N bit hBell actual_source_product E d t a ha y

theorem actual_yes_probability
    (N : Instrument BellOutcome O Ω K) (bit : Ω → Bool)
    (hBell : ∀ q,(∑ a,if bit a=q then (∑ k,(N.op a k)ᴴ*N.op a k) else 0)=binaryBellPOVM.effect q)
    (E : Instrument EarlyZOutcome V Y L) (d : Bool) (t : Qubit)
    (a : Ω) (ha : bit a=true) (y : Y) :
    (jointTarget N E).probability (t,(a,y)) (preparedPhysical d)=
      (N.probability a (bellState (0,0))/4)*
        (exteriorTarget E).probability (t,y) (preparedPhysical d) :=
  yes_joint_probability N bit hBell actual_source_product E d t a ha y

/-- One N-derived positive a0 and one restricted handler precede ALL d. -/
theorem actual_joint_decoder_reduces_to_exterior
    (N : Instrument BellOutcome O Ω K) (bit : Ω → Bool)
    (hBell : ∀ q,(∑ a,if bit a=q then (∑ k,(N.op a k)ᴴ*N.op a k) else 0)=binaryBellPOVM.effect q)
    (E : Instrument EarlyZOutcome V Y L) (f : Ω × Y → Qubit)
    (hf : ∀ (d : Bool) (t : Qubit) (a : Ω) (y : Y),t≠f (a,y) →
      (jointTarget N E).probability (t,(a,y)) (preparedPhysical d)=0) :
    ∃ a₀ : Ω,bit a₀=true ∧ 0<N.probability a₀ (bellState (0,0)) ∧
      ∀ (d : Bool) (t : Qubit) (y : Y),t≠f (a₀,y) →
        (exteriorTarget E).probability (t,y) (preparedPhysical d)=0 :=
  joint_zeroerror_implies_exterior_zeroerror N bit hBell actual_source_product E f hf

/-- For an actually successful candidate, the original unmeasured PHYSICAL
branch return is earned. No binary-correctness/product premise is needed for
this general success criterion, and no assertion is made for failing records. -/
theorem successful_joint_actual_branch_return
    (N : Instrument BellOutcome O Ω K) (E : Instrument EarlyZOutcome V Y L)
    (f : Ω × Y → Qubit)
    (hf : ∀ (d : Bool) (t : Qubit) (a : Ω) (y : Y),t≠f (a,y) →
      (jointTarget N E).probability (t,(a,y)) (preparedPhysical d)=0) :
    ∀ (d : Bool) (t : Qubit) (a : Ω) (y : Y),
      (jointTarget N E).branch (t,(a,y)) (preparedPhysical d).matrix=
        if t=f (a,y) then (joint N E).branch (a,y) (preparedPhysical d).matrix else 0 := by
  have hp : ∀ (d : Bool) (t : Qubit) (r : Ω × Y),t≠f r →
      ((luders (referencePOVM (R:=BellOutcome) partnerPOVM)
        (reference_povm_projective partnerPOVM partner_projective)).comp
          (joint N E)).probability (t,r) (preparedPhysical d)=0 := by
    intro d t r hn
    rcases r with ⟨a,y⟩
    simpa only [jointTarget,partnerLuders,reference_luders] using hf d t a y hn
  have hb := (SixBirdsBH.P9FinitePVMTargetFirst.target_first_catalog_iff
    (joint N E) (referencePOVM (R:=BellOutcome) partnerPOVM)
    (reference_povm_projective partnerPOVM partner_projective) f
    (fun d : Bool=>preparedPhysical d)).mp hp
  intro d t a y
  simpa only [jointTarget,partnerLuders,reference_luders] using hb d t (a,y)

/-- Actual code construction at every native cap/D. The original fixed-G,
prefix/full-Z subset inherits this only via its existing coverage adapter and
free-handler closure; no equality with all MultiCode programs is claimed. -/
theorem actual_same_native_word_decoder
    (N : Instrument BellOutcome O Ω K) (bit : Ω → Bool)
    (hBell : ∀ q,(∑ a,if bit a=q then (∑ k,(N.op a k)ᴴ*N.op a k) else 0)=binaryBellPOVM.effect q)
    {B : Type*} [Fintype B] {cap D : ℕ} (c : MultiCode Bool B cap D)
    (f : Ω × NativeOutcome c → Qubit)
    (hf : ∀ (d : Bool) (t : Qubit) (a : Ω) (y : NativeOutcome c),t≠f (a,y) →
      (jointTarget N (nativeExterior c)).probability (t,(a,y)) (preparedPhysical d)=0) :
    ∃ a₀ : Ω,bit a₀=true ∧ 0<N.probability a₀ (bellState (0,0)) ∧
      ∃ c' : MultiCode Bool Qubit cap D,c'.1=c.1 ∧ HEq c'.2.1 c.2.1 ∧
        HEq c'.2.2.1 c.2.2.1 ∧ ∀ (d : Bool) (t : Qubit) (y : NativeOutcome c'),
          t≠nativeHandler c' y →
            (exteriorTarget (nativeExterior c')).probability (t,y) (preparedPhysical d)=0 :=
  same_native_word_decoder_reduction N bit hBell actual_source_product c f hf

private theorem uniform_exterior_overlap (E : Instrument EarlyZOutcome V Y L)
    (hno : ¬∃ g : Y → Qubit,∀ (d : Bool) (t : Qubit) (y : Y),t≠g y →
      (exteriorTarget E).probability (t,y) (preparedPhysical d)=0) :
    ∃ (y : Y) (d₀ d₁ : Bool),
      0<(exteriorTarget E).probability (0,y) (preparedPhysical d₀) ∧
      0<(exteriorTarget E).probability (1,y) (preparedPhysical d₁) := by
  classical
  by_contra hn
  apply hno
  refine ⟨fun y=>if ∃ d : Bool,0<(exteriorTarget E).probability (0,y) (preparedPhysical d)
    then 0 else 1,?_⟩
  intro d t y ht
  fin_cases t
  · by_cases hp : ∃ x : Bool,0<(exteriorTarget E).probability (0,y) (preparedPhysical x)
    · simp [hp] at ht
    · have he : ¬0<(exteriorTarget E).probability (0,y) (preparedPhysical d) :=
        fun h=>hp ⟨d,h⟩
      exact le_antisymm (le_of_not_gt he) ((exteriorTarget E).probability_nonnegative _ _)
  · by_cases hp : ∃ x : Bool,0<(exteriorTarget E).probability (0,y) (preparedPhysical x)
    · obtain ⟨d₀,h0⟩ := hp
      have he : ¬0<(exteriorTarget E).probability (1,y) (preparedPhysical d) :=
        fun h=>hn ⟨y,d₀,d,h0,h⟩
      exact le_antisymm (le_of_not_gt he) ((exteriorTarget E).probability_nonnegative _ _)
    · simp [hp] at ht

/-- Catalog-uniform no decoder gives the SAME (a0,y) record at distinct
targets. The source labels d0,d1 MAY differ; no one-d failure is inferred. -/
theorem uniform_catalog_same_record_split
    (N : Instrument BellOutcome O Ω K) (bit : Ω → Bool)
    (hBell : ∀ q,(∑ a,if bit a=q then (∑ k,(N.op a k)ᴴ*N.op a k) else 0)=binaryBellPOVM.effect q)
    (E : Instrument EarlyZOutcome V Y L)
    (hno : ¬∃ g : Y → Qubit,∀ (d : Bool) (t : Qubit) (y : Y),t≠g y →
      (exteriorTarget E).probability (t,y) (preparedPhysical d)=0) :
    ∃ (a₀ : Ω) (y : Y) (d₀ d₁ : Bool),bit a₀=true ∧
      0<N.probability a₀ (bellState (0,0)) ∧
      0<(jointTarget N E).probability (0,(a₀,y)) (preparedPhysical d₀) ∧
      0<(jointTarget N E).probability (1,(a₀,y)) (preparedPhysical d₁) := by
  obtain ⟨a,ha,hp⟩ := positive_yes_outcome N bit hBell
  obtain ⟨y,d₀,d₁,h0,h1⟩ := uniform_exterior_overlap E hno
  refine ⟨a,y,d₀,d₁,ha,hp,?_,?_⟩
  · rw [actual_yes_probability N bit hBell E d₀ 0 a ha y]
    exact mul_pos (div_pos hp (by norm_num)) h0
  · rw [actual_yes_probability N bit hBell E d₁ 1 a ha y]
    exact mul_pos (div_pos hp (by norm_num)) h1

end SixBirdsBH.P3OriginalInfallerReturn
