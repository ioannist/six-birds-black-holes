import SixBirdsBH.Evaporation.NormalizerFrames.Algebra
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

noncomputable section
open scoped BigOperators Matrix Kronecker CharTwo
namespace SixBirdsBH.Evaporation.NormalizerFrames
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Decoding.PartialCut
open SixBirdsBH.Evaporation.GeneratorFaithfulness
variable {W : Type*} [Fintype W] [DecidableEq W]

def mate (i : FrameIndex W) : FrameIndex W := (!i.1,i.2)

theorem axisGram_mate (i j : FrameIndex W) : axisGram i (mate j)=if i=j then 1 else 0 := by
  rcases i with ⟨b,q⟩
  rcases j with ⟨c,r⟩
  cases b <;> cases c <;> by_cases h : q=r <;>
    simp [axisGram,mate,Prod.mk.injEq,h]

theorem frame_dual_pairing (rows : FrameIndex W → Pauli W)
    (hg : ∀ i j,labelPairing (rows i).binary (rows j).binary=axisGram i j) (i j : FrameIndex W) :
    labelPairing (rows i).binary (rows (mate j)).binary=if i=j then 1 else 0 := by
  rw [hg,axisGram_mate]

/-- Full canonical Gram supplies independently earned coefficient duals. -/
theorem gram_linearIndependent (rows : FrameIndex W → Pauli W)
    (hg : ∀ i j,labelPairing (rows i).binary (rows j).binary=axisGram i j) :
    LinearIndependent (ZMod 2) (fun i=>(rows i).binary) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have he := congrArg (fun v : BinaryLabel W=>labelPairing v (rows (mate i)).binary) hc
  have he' : (∑ j,c j*labelPairing (rows j).binary (rows (mate i)).binary)=0 := by
    simpa only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,map_zero,
      LinearMap.zero_apply,smul_eq_mul] using he
  simpa only [frame_dual_pairing rows hg,mul_ite,mul_one,mul_zero,
    Finset.sum_ite_eq',Finset.mem_univ,if_true] using he'

theorem gram_nonzero (rows : FrameIndex W → Pauli W)
    (hg : ∀ i j,labelPairing (rows i).binary (rows j).binary=axisGram i j) (i : FrameIndex W) :
    (rows i).binary≠0 := by
  intro h
  have he := frame_dual_pairing rows hg i i
  rw [h] at he
  simpa using he

theorem gram_injective (rows : FrameIndex W → Pauli W)
    (hg : ∀ i j,labelPairing (rows i).binary (rows j).binary=axisGram i j) :
    Function.Injective (fun i=>(rows i).binary) := (gram_linearIndependent rows hg).injective

/-- Empty-index-safe finite-dimensional spanning return, not a dimension
assumed of the image subspace. -/
theorem gram_span_top (rows : FrameIndex W → Pauli W)
    (hg : ∀ i j,labelPairing (rows i).binary (rows j).binary=axisGram i j) :
    Submodule.span (ZMod 2) (Set.range (fun i=>(rows i).binary))=⊤ := by
  apply (gram_linearIndependent rows hg).span_eq_top_of_card_eq_finrank'
  simp [FrameIndex,BinaryLabel,Module.finrank_prod,Module.finrank_fintype_fun_eq_card,
    Fintype.card_prod,two_mul]

/-- Precisely the signed Hermitian parity and canonical symplectic constraints
of the finite census. This is a CONCLUSION of the actual image theorem. -/
def ValidSignedFrame (rows : FrameIndex W → Pauli W) : Prop :=
  (∀ i,(rows i).phaseIndex.val%2=overlapCount (rows i)%2) ∧
  ∀ i j,labelPairing (rows i).binary (rows j).binary=axisGram i j

theorem actual_images_valid_frame (U : CMatrix (Basis W) (Basis W)) (hU : IsEncoding U)
    (rows : FrameIndex W → Pauli W)
    (he : ∀ i,conjugate U (inputAxis i).matrix=(rows i).matrix) : ValidSignedFrame rows :=
  ⟨image_phase_parity U rows he,images_binary_gram U hU rows he⟩

theorem actual_images_complete_frame (U : CMatrix (Basis W) (Basis W)) (hU : IsEncoding U)
    (rows : FrameIndex W → Pauli W)
    (he : ∀ i,conjugate U (inputAxis i).matrix=(rows i).matrix) :
    ValidSignedFrame rows ∧ (∀ i,(rows i).binary≠0) ∧
      LinearIndependent (ZMod 2) (fun i=>(rows i).binary) ∧
        Submodule.span (ZMod 2) (Set.range (fun i=>(rows i).binary))=⊤ := by
  have hg := images_binary_gram U hU rows he
  exact ⟨actual_images_valid_frame U hU rows he,gram_nonzero rows hg,
    gram_linearIndependent rows hg,gram_span_top rows hg⟩

#print axioms axisGram_mate
#print axioms frame_dual_pairing
#print axioms gram_linearIndependent
#print axioms gram_nonzero
#print axioms gram_injective
#print axioms gram_span_top
#print axioms actual_images_valid_frame
#print axioms actual_images_complete_frame
end SixBirdsBH.Evaporation.NormalizerFrames
