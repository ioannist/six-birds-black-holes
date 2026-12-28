import SixBirdsBH.Limits.NativeDegreeSectionThree

/-! Becker–Breuillard v1 (7.1) concerns closed subvarieties of GL,
whereas the intermediate affine cuts need not have invertible blocks.
Use the unipotent translation matrices with one variable row. Every
intermediate locus is closed in GL in this embedding, and its degree
is preserved by the split map of homogeneous coordinates. -/
noncomputable section
namespace SixBirdsBH.Limits.NativeDegree
open MvPolynomial NativeEscapeSource

variable {d J : Type} [Fintype d] [DecidableEq d]

/-- §3, the actual inverse determinant coordinate. -/
def glPoint (M : Matrix d d ℂ) : Pt (Coordinates d) :=
  Projectivization.mk ℂ (fun u => match u with
    | none => 1
    | some (i,j) => Matrix.fromBlocks M 0 0
        (M.det⁻¹ • (1 : Matrix Unit Unit ℂ)) i j)
    (fun h => one_ne_zero (congrFun h none))

def GLClosed (V : Set (Matrix d d ℂ)) : Prop :=
  ∃ F : Set (MvPolynomial (d × d) ℂ), V = {M | M.det ≠ 0 ∧
    ∀ p ∈ F, eval (fun a => M a.1 a.2) p = 0}

/-- Generic-count degree of a matrix locus in the §3 embedding. The
auxiliary coordinates are affine-linear, injective and onto that locus
when restricted to A. They compute dimensions only. All slices are in
the original projective coordinates, including the inverse determinant. -/
def GLDegree (V : Set (Matrix d d ℂ)) (n : ℕ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (A : Set (I → ℂ))
    (M : Matrix d d ℂ) (L : (I → ℂ) →ₗ[ℂ] Matrix d d ℂ),
    Function.Injective L ∧ V = (fun x => M + L x) '' A ∧
      Degree (fun x => glPoint (M + L x)) A n

/-- Equation (7.1), at the algebraically closed field ℂ. -/
def BB71 : Prop :=
  ∀ {d : Type} [Fintype d] [DecidableEq d] (V W : Set (Matrix d d ℂ)),
    GLClosed V → GLClosed W → ∀ {v w n : ℕ},
      GLDegree V v → GLDegree W w → GLDegree (V ∩ W) n → n ≤ v * w

abbrev Aug (J : Type) := Unit ⊕ J

def pos (j : J) : Aug J × Aug J := (Sum.inl (), Sum.inr j)

variable [DecidableEq J]

def translation (v : J → ℂ) : Matrix (Aug J) (Aug J) ℂ :=
  Matrix.fromBlocks 1 (fun _ j => v j) 0 1

def upperRow (J : Type) : (J → ℂ) →ₗ[ℂ] Matrix (Aug J) (Aug J) ℂ where
  toFun v := Matrix.fromBlocks 0 (fun _ j => v j) 0 0
  map_add' := by
    intro x y
    ext i j
    cases i <;> cases j <;> simp [Matrix.fromBlocks]
  map_smul' := by
    intro c x
    ext i j
    cases i <;> cases j <;> simp [Matrix.fromBlocks]

theorem translation_eq (x : J → ℂ) : translation x = 1 + upperRow J x := by
  ext i j
  cases i <;> cases j <;> simp [translation,upperRow,Matrix.fromBlocks,Matrix.one_apply]

omit [DecidableEq J] in
theorem row_injective : Function.Injective (upperRow J) := by
  intro x y h
  funext j
  exact congrArg (fun M => M (Sum.inl ()) (Sum.inr j)) h

theorem translation_injective : Function.Injective (translation (J:=J)) := by
  intro x y h
  funext j
  exact congrArg (fun M => M (Sum.inl ()) (Sum.inr j)) h

variable [Fintype J]

theorem translation_det (x : J → ℂ) : (translation x).det = 1 := by
  rw [translation,Matrix.det_fromBlocks_zero₂₁,Matrix.det_one,Matrix.det_one,one_mul]

/-- The extra equation at every matrix entry enforces the full
translation chart, including the constant and zero blocks. -/
def entryEquation (a : Aug J × Aug J) : MvPolynomial (Aug J × Aug J) ℂ :=
  X a - Matrix.fromBlocks (1 : Matrix Unit Unit (MvPolynomial (Aug J × Aug J) ℂ))
    (fun _ j => X (pos j)) 0 (1 : Matrix J J _) a.1 a.2

omit [Fintype J] in
theorem entry_eval (M : Matrix (Aug J) (Aug J) ℂ) (a : Aug J × Aug J) :
    eval (fun b => M b.1 b.2) (entryEquation a) = M a.1 a.2 -
      translation (fun j => M (pos j).1 (pos j).2) a.1 a.2 := by
  rcases a with ⟨i,j⟩
  cases i <;> cases j <;> simp [entryEquation,translation,Matrix.fromBlocks,Matrix.one_apply,apply_ite]
  tauto

theorem translation_closed {V : Set (J → ℂ)} (hV : ClosedSet V) :
    GLClosed (translation '' V) := by
  obtain ⟨F,hF⟩ := hV
  refine ⟨rename pos '' F ∪ Set.range entryEquation,Set.ext fun M => ⟨?_,?_⟩⟩
  · rintro ⟨x,hx,rfl⟩
    refine ⟨by rw [translation_det]; exact one_ne_zero,?_⟩
    rintro _ (⟨p,hp,rfl⟩ | ⟨a,rfl⟩)
    · rw [eval_rename]
      rw [hF] at hx
      exact hx _ hp
    · rw [entry_eval]
      exact sub_self _
  · rintro ⟨_,h⟩
    let x := fun j => M (pos j).1 (pos j).2
    refine ⟨x,?_,?_⟩
    · rw [hF]
      intro p hp
      have he := h _ (Or.inl ⟨p,hp,rfl⟩)
      rw [eval_rename] at he
      exact he
    · ext i j
      have he := h _ (Or.inr ⟨(i,j),rfl⟩)
      rw [entry_eval] at he
      exact (sub_eq_zero.mp he).symm

/-- Homogenize an affine matrix map and split off the variable
coordinates. The last column of the GL frame has homogeneous value t. -/
def homogeneousBlock {d : Type} (M : Matrix d d ℂ)
    (L : (J → ℂ) →ₗ[ℂ] Matrix d d ℂ) :
    (Option J → ℂ) →ₗ[ℂ] (Coordinates d → ℂ) where
  toFun v u := match u with
    | none => v none
    | some (i,j) => Matrix.fromBlocks
        (v none • M + L (fun k => v (some k))) 0 0
        (v none • (1 : Matrix Unit Unit ℂ)) i j
  map_add' := by
    intro a b
    have he : (fun k => (a+b) (some k)) = (fun k => a (some k)) + (fun k => b (some k)) := rfl
    funext u
    cases u with
    | none => rfl
    | some p =>
      rcases p with ⟨i,j⟩
      cases i <;> cases j <;>
        simp only [he,map_add] <;>
        simp [Matrix.fromBlocks,add_smul,add_comm,add_assoc,add_left_comm]
  map_smul' := by
    intro c a
    have he : (fun k => (c • a) (some k)) = c • (fun k => a (some k)) := rfl
    funext u
    cases u with
    | none => rfl
    | some p =>
      rcases p with ⟨i,j⟩
      cases i <;> cases j <;>
        simp only [he,map_smul] <;>
        simp [Matrix.fromBlocks,mul_add,mul_assoc]

def translationSplit (J : Type) [DecidableEq J] : Split (Option J) (Coordinates (Aug J)) where
  up := homogeneousBlock 1 (upperRow J)
  back :=
    { toFun := fun v a => match a with
        | none => v none
        | some j => v (some (Sum.inl (Sum.inl ()),Sum.inl (Sum.inr j)))
      map_add' := by intros; funext a; cases a <;> rfl
      map_smul' := by intros; funext a; cases a <;> rfl }
  section_eq := by
    intro v
    funext a
    cases a <;> simp [homogeneousBlock,Matrix.fromBlocks,upperRow]

theorem translation_frame :
    (fun v => glPoint (1 + upperRow J v)) = (translationSplit J).embed ∘ affine := by
  funext v
  rw [← translation_eq,Function.comp_apply,affine,Split.embed_mk]
  unfold glPoint
  congr 1
  funext u
  cases u with
  | none => rfl
  | some ij =>
    rw [translation_det]
    simp [translationSplit,homogeneousBlock,extend,translation_eq]

theorem translation_degree {V : Set (J → ℂ)} {n : ℕ} (h : Degree affine V n) :
    GLDegree (translation '' V) n := by
  refine ⟨J,inferInstance,V,1,upperRow J,row_injective,?_,?_⟩
  · simp only [translation_eq]
  · rw [translation_frame]
    exact (translationSplit J).degree_image h

omit [DecidableEq J] in
theorem affine_intersection (bb : BB71) {V W : Set (J → ℂ)} {v w n : ℕ}
    (hV : ClosedSet V) (hW : ClosedSet W) (hv : Degree affine V v) (hw : Degree affine W w)
    (hn : Degree affine (V ∩ W) n) : n ≤ v * w := by
  classical
  refine bb _ _ (translation_closed hV) (translation_closed hW) (translation_degree hv)
    (translation_degree hw) ?_
  rw [← Set.image_inter translation_injective]
  exact translation_degree hn

#print axioms translation_closed
#print axioms translation_frame
#print axioms affine_intersection
end SixBirdsBH.Limits.NativeDegree
