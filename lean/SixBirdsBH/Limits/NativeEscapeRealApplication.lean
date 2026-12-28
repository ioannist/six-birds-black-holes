import SixBirdsBH.Limits.NativeEscapeSource
import SixBirdsBH.Limits.NativeEscapeBeckerBreuillard

/-! The exact realification specializes the source law. The block size
doubles, the unital projective coordinate is unchanged, and the defect
uses the real and imaginary entry polynomials of the native word proof. -/
noncomputable section
namespace SixBirdsBH.Limits.NativeEscapeRealApplication
open NativeEscapeSource NativeEscapeSemisimple NativeEscapeCurves
open NativeCutPolynomials NativeEscapeGeometry NativeEscapeBeckerBreuillard
open NativeEscapeRealification NativeEscapeProjectiveDegree
open Matrix MeasureTheory ProbabilityTheory

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def blockMap (ι : Type) [Fintype ι] [DecidableEq ι] :
    (Variables ι → ℂ) →ₗ[ℂ] Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ where
  toFun := complexBlock
  map_add' := by
    intro x y
    ext i j
    cases i <;> cases j <;> simp [complexBlock,block,Matrix.fromBlocks,add_comm]
  map_smul' := by
    intro r x
    ext i j
    cases i <;> cases j <;> simp [complexBlock,block,Matrix.fromBlocks]

theorem blockMap_injective : Function.Injective (blockMap ι) := by
  have he (z : Variables ι → ℂ) : recover (blockMap ι z) = z := by
    ext ⟨i,j,b⟩
    cases b <;> rfl
  exact Function.LeftInverse.injective he

theorem blockMap_realify (U : Matrix ι ι ℂ) :
    blockMap ι (point U) = (realify U).map (fun r : ℝ => (r : ℂ)) := by
  ext i j
  cases i <;> cases j <;>
    simp [blockMap, complexBlock, point, coordinates, realify, block, Matrix.fromBlocks]

theorem coordinates_embedding :
    Topology.IsEmbedding (fun U : SU ι => coordinates U.val) := by
  let f := fun U : SU ι => coordinates U.val
  let g : (Variables ι → ℝ) → Matrix ι ι ℂ := fun z i j =>
    (z (i,j,false) : ℂ) + (z (i,j,true) : ℂ) * Complex.I
  have hf : Continuous f := by
    apply continuous_pi
    rintro ⟨i,j,b⟩
    cases b
    · exact Complex.continuous_re.comp ((continuous_apply j).comp
        ((continuous_apply i).comp continuous_subtype_val))
    · exact Complex.continuous_im.comp ((continuous_apply j).comp
        ((continuous_apply i).comp continuous_subtype_val))
  have hg : Continuous g := by
    apply continuous_matrix
    intro i j
    exact (Complex.continuous_ofReal.comp (continuous_apply _)).add
      ((Complex.continuous_ofReal.comp (continuous_apply _)).mul continuous_const)
  apply Topology.IsEmbedding.of_comp hf hg
  have h : g ∘ f = fun U : SU ι => U.val := by
    funext U
    ext i j
    exact Complex.re_add_im _
  rw [h]
  exact Topology.IsEmbedding.subtypeVal

theorem graph_as_complex (A : SLc ι) :
    graph A = (complexGroupEquivSL.symm A).val := rfl

theorem graph_injective : Function.Injective (graph (ι:=ι)) :=
  fun _ _ he => complexGroupEquivSL.symm.injective (Subtype.ext he)

theorem graph_mem (A : SLc ι) : graph A ∈ complexGroup ι :=
  (complexGroupEquivSL.symm A).property

theorem graph_range : Set.range (graph (ι:=ι)) = complexGroup ι := by
  ext z
  constructor
  · rintro ⟨A,rfl⟩
    exact graph_mem A
  · intro h
    exact ⟨complexGroupEquivSL ⟨z,h⟩, congrArg Subtype.val
      (complexGroupEquivSL.symm_apply_apply ⟨z,h⟩)⟩

theorem graph_point {A : SLc ι} (ha : RealPoint A) : graph A = point A.val := by
  have he : complexGroupEquivSL ⟨point A.val, (mem_complexGroup_realPoint _).mpr ha.mem⟩ = A := by
    apply Subtype.ext
    ext i j
    exact (eval_entries A.val i j).1
  exact congrArg Subtype.val (complexGroupEquivSL.symm_apply_eq.mpr he.symm)

theorem graph_mul (A B : SLc ι) : blockMap ι (graph (A * B)) =
    blockMap ι (graph A) * blockMap ι (graph B) := by
  let a := complexGroupEquivSL.symm A
  let b := complexGroupEquivSL.symm B
  have e := complexGroupEquivSL_mul a b
  rw [show complexGroupEquivSL a = A from complexGroupEquivSL.apply_symm_apply _,
      show complexGroupEquivSL b = B from complexGroupEquivSL.apply_symm_apply _] at e
  have he : graph (A * B) = complexProduct (graph A) (graph B) :=
    congrArg Subtype.val (complexGroupEquivSL.symm_apply_eq.mpr e.symm)
  rw [he]
  have hrecover (x y : Matrix ι ι ℂ) : blockMap ι (recover (block x y)) = block x y := by
    ext i j
    cases i <;> cases j <;> rfl
  unfold complexProduct
  change blockMap ι (recover (block _ _ * block _ _)) = block _ _ * block _ _
  rw [block_mul, hrecover]

theorem recognition : Presentation (fun U : SU ι => coordinates U.val) graph
    (complexGroup ι) (blockMap ι) := by
  refine ⟨blockMap_injective,?_,locus_affineClosed _, graph_range, graph_injective,?_,
    graph_mul,?_,coordinates_embedding,realPoints,?_,?_,graph_irreducible,?_⟩
  · intro u i j
    cases i <;> cases j <;> simp [blockMap,complexBlock,block,Matrix.fromBlocks]
  · intro A
    exact det_block_of_group_equations ((mem_complexGroup _).mp (graph_mem A))
  · rw [graph_point RealPoint.one,blockMap_realify]
    change (realify (1 : Matrix ι ι ℂ)).map (fun r : ℝ => (r : ℂ)) = 1
    ext i j
    cases i <;> cases j <;>
      simp [realify,block,Matrix.fromBlocks,Matrix.one_apply,apply_ite]
  · intro A B
    change blockMap ι (point (A.val * B.val)) = blockMap ι (point A.val) * blockMap ι (point B.val)
    rw [blockMap_realify, realify_mul, blockMap_realify, blockMap_realify]
    ext i j
    simp [Matrix.mul_apply, Complex.ofReal_sum]
  · intro p hp
    apply real_dense
    intro A ha
    rw [graph_point ha]
    exact hp ⟨A.val, ha.mem⟩
  · intro H hH hs
    exact finite_solvable_normal H

theorem frame_bbPoint : frame (blockMap ι) = bbPoint (ι:=ι) := by
  funext z
  unfold frame bbPoint
  congr 1
  funext v
  cases v <;> rfl

theorem degree_iff (A : Set (Variables ι → ℂ)) (e : ℕ) :
    Degree (frame (blockMap ι)) A e ↔ HasProjectiveDegree A e := by
  rw [frame_bbPoint]
  rfl

/-- This specializes the published input itself, before introducing the
native alphabet, quartic, word length or probability space. -/
theorem source_specialization {ε' : ℝ} (law : BB13 (ι ⊕ ι) ε') :
    BeckerBreuillard13 ι ε' := by
  intro Ω _ _ _ μ L hL X hm hi V A e hv ha hd
  have h := law _ _ _ _ recognition μ hL X hm hi V A e hv ha ((degree_iff A e).mpr hd)
  rw [Fintype.card_sum, ← two_mul] at h
  exact h

#print axioms graph_point
#print axioms graph_mul
#print axioms recognition
#print axioms source_specialization
end SixBirdsBH.Limits.NativeEscapeRealApplication
