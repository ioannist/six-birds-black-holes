import SixBirdsBH.Replica.Gravitational.DarkFiberKernel

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.DarkKernel
open Matrix Finset
open scoped Matrix BigOperators
set_option maxHeartbeats 360000

variable {I : Type*} [Fintype I] (E : I → ℝ) (B : Matrix I I ℂ)

variable [DecidableEq I]

def proj (e : Levels E) : Matrix I I ℂ :=
  Matrix.diagonal fun i => if E i = e.val then 1 else 0

def below (e : Levels E) : Matrix I I ℂ :=
  Matrix.diagonal fun i => if E i < e.val then 1 else 0

theorem proj_rank (e : Levels E) : (proj E e).rank = Fintype.card (Fiber E e) := by
  classical
  rw [proj,Matrix.rank_diagonal]
  simp [Fiber]

theorem projected (e : Levels E) (x : I → ℂ) :
    (below E e * B * proj E e) *ᵥ x = lower E B e *ᵥ restrictTo E e x := by
  ext j
  rw [Matrix.mulVec,dotProduct,Matrix.mulVec,dotProduct]
  refine Finset.sum_congr_set {i | E i = e.val} _ _ ?_ ?_
  · intro i hi
    have hu : E i = e.val := hi
    rw [proj,below,Matrix.mul_diagonal,Matrix.diagonal_mul]
    by_cases hj : E j < e.val <;> simp [hu,lower,hj,restrictTo]
  · intro i hi
    have hu : E i ≠ e.val := hi
    simp [proj,Matrix.mul_diagonal,hu]

def injectCell (e : Levels E) (y : Fiber E e → ℂ) (i : I) :=
  if h : E i = e.val then y ⟨i,h⟩ else 0

omit [DecidableEq I] in
theorem restrict_inject (e : Levels E) (y : Fiber E e → ℂ) :
    restrictTo E e (injectCell E e y) = y := by
  funext i
  simp [restrictTo,injectCell,i.property]

theorem projected_rank (e : Levels E) :
    (below E e * B * proj E e).rank = (lower E B e).rank := by
  have he : LinearMap.range (below E e * B * proj E e).mulVecLin =
      LinearMap.range (lower E B e).mulVecLin := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      exact ⟨restrictTo E e y,(projected E B e y).symm⟩
    · rintro ⟨y,rfl⟩
      refine ⟨injectCell E e y,?_⟩
      rw [mulVecLin_apply,projected,restrict_inject,mulVecLin_apply]
  rw [Matrix.rank,he]
  rfl

theorem on_block {q g Ω : ℝ} (hq : 0 < q) (hq' : q < 1) (hg : 0 < g) (hΩ : 0 < Ω)
    (e : Levels E) (x : I → ℂ) (hx : proj E e *ᵥ x = x) :
    bohrEmissionRate E (selectedBohrCoupling q B) g Ω *ᵥ x = 0 ↔
      (below E e * B * proj E e) *ᵥ x = 0 := by
  rw [kernel_test E B hq hq' hg hΩ,projected]
  refine ⟨fun h => h e,fun h f => ?_⟩
  by_cases he : f = e
  · subst f
    exact h
  · have hh : restrictTo E f x = 0 := by
      funext i
      have hn : E i.val ≠ e.val := fun h' => he (Subtype.ext (i.property.symm.trans h'))
      have hm := congrFun hx i.val
      simpa [proj,Matrix.mulVec_diagonal,hn,restrictTo] using hm.symm
    rw [hh,Matrix.mulVec_zero]

theorem dark_dimension {q g Ω : ℝ} (hq : 0 < q) (hq' : q < 1) (hg : 0 < g) (hΩ : 0 < Ω) :
    Module.finrank ℂ (Coupled E B q g Ω) =
      ∑ e : Levels E, ((proj E e).rank - (below E e * B * proj E e).rank) := by
  simp_rw [proj_rank,projected_rank]
  exact dimension E B hq hq' hg hΩ

#print axioms proj_rank
#print axioms projected
#print axioms restrict_inject
#print axioms projected_rank
#print axioms on_block
#print axioms dark_dimension
end SixBirdsBH.Replica.Gravitational.DarkKernel
