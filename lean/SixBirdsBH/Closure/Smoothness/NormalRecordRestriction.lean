import SixBirdsBH.Closure.Smoothness.NormalRecordExtension

/-! The density of the actual finite readout is obtained by evaluating
the original normal functional on extended matrix units. -/
noncomputable section
open scoped Matrix InnerProductSpace Matrix.Norms.L2Operator
namespace SixBirdsBH.Closure.Smoothness.NormalRecordRestriction
open SixBirdsQGGR NormalRecordPrices NormalRecordExtension
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1400000

variable {J C G : Type} [Fintype J] [DecidableEq J] [Fintype C] [DecidableEq C]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G]

def embed (e : J → G) (he : Orthonormal ℂ e) :
    CQ C J →ₗ[ℂ] Tests C G where
  toFun := installed e he
  map_add' X Y := by
    funext c
    apply ContinuousLinearMap.ext
    intro x
    change expand e (X c + Y c) x = expand e (X c) x + expand e (Y c) x
    simp [expand,add_mul,Finset.sum_add_distrib,add_smul]
  map_smul' z X := by
    funext c
    apply ContinuousLinearMap.ext
    intro x
    change expand e (z • X c) x = z • expand e (X c) x
    simp [expand,mul_assoc,Finset.mul_sum,Finset.smul_sum,smul_smul]

def point (c : C) (i j : J) : CQ C J :=
  fun d a b => if d=c ∧ a=i ∧ b=j then 1 else 0

theorem expand_points (T : CQ C J) :
    (∑ c, ∑ i, ∑ j, T c i j • point c i j) = T := by
  ext c i j
  simp [Finset.sum_apply,Matrix.sum_apply,point,ite_and,mul_ite]

def density (e : J → G) (he : Orthonormal ℂ e) (μ : Tests C G →ₗ[ℂ] ℂ) : CQ C J :=
  fun c i j => μ (installed e he (point c j i))

theorem evaluated (e : J → G) (he : Orthonormal ℂ e) (μ : Tests C G →ₗ[ℂ] ℂ)
    (T : CQ C J) : (μ (installed e he T)).re = prob (density e he μ) T := by
  let L := μ.comp (embed e he)
  change (L T).re = _
  conv_lhs => rw [← expand_points T]
  simp only [map_sum,map_smul,smul_eq_mul,Complex.re_sum,prob,Matrix.trace,Matrix.diag_apply,
    Matrix.mul_apply]
  rfl

#print axioms expand_points
#print axioms evaluated
