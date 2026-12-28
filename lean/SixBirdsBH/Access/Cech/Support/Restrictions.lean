import SixBirdsBH.Access.Cech.Support.Core

/-! Actual endpoint restrictions into the literal B-intersection kernel.
These are the relevant maps for the forest-surjectivity hypothesis; the
codomain is ker(augmentation), not the ambient two-dimensional edge space. -/
noncomputable section
open scoped BigOperators
namespace SixBirdsBH.Access.CechSupport

def augmentLinear : BitCoeffs →ₗ[ℚ] ℚ where
  toFun := augmentation
  map_add' x y := by simp [augmentation,Finset.sum_add_distrib]
  map_smul' a x := by simp [augmentation,Fintype.sum_bool];ring

def flipLinear : BitCoeffs →ₗ[ℚ] BitCoeffs where
  toFun := flip
  map_add' x y := rfl
  map_smul' a x := rfl

def BKernel := LinearMap.ker augmentLinear
def ABKernel := LinearMap.ker (LinearMap.id : BitCoeffs →ₗ[ℚ] BitCoeffs)
def BRKernel := LinearMap.ker flipLinear

theorem AB_kernel_elements_zero (x : ABKernel) : (x : BitCoeffs)=0 := x.property

theorem BR_kernel_elements_zero (x : BRKernel) : (x : BitCoeffs)=0 := by
  ext b
  have hx : flip x.val=0 := x.property
  have h := congrFun hx (!b)
  change x.val (!(!b))=0 at h
  simpa only [Bool.not_not] using h

def AB_to_B : ABKernel →ₗ[ℚ] BKernel where
  toFun x := ⟨flip x,by
    change augmentation (flip x.val)=0
    rw [AB_kernel_elements_zero]
    simp [augmentLinear,augmentation,flip]⟩
  map_add' x y := rfl
  map_smul' a x := rfl

def BR_to_B : BRKernel →ₗ[ℚ] BKernel where
  toFun x := ⟨x,by
    change augmentation x.val=0
    rw [BR_kernel_elements_zero]
    simp [augmentation]⟩
  map_add' x y := rfl
  map_smul' a x := rfl

def BCharge (t : ℚ) : BKernel := ⟨fun b => if b then t else -t,by
  change augmentation (fun b => if b then t else -t)=0
  norm_num [augmentation,Fintype.sum_bool]⟩

def BKernelEquiv : BKernel ≃ₗ[ℚ] ℚ where
  toFun x := x.val true
  invFun := BCharge
  left_inv x := by
    apply Subtype.ext
    ext b
    have hh := x.property
    change augmentation x.val=0 at hh
    simp only [augmentation,Fintype.sum_bool] at hh
    cases b <;> simp [BCharge] <;> linarith
  right_inv t := rfl
  map_add' x y := rfl
  map_smul' a x := rfl

theorem actual_B_kernel_dimension : Module.finrank ℚ BKernel=1 := by
  simpa using BKernelEquiv.finrank_eq

theorem actual_AB_relative_restriction_not_surjective : ¬Function.Surjective AB_to_B := by
  intro hs
  obtain ⟨x,hx⟩ := hs (BCharge 1)
  have hh := congrArg (fun z : BKernel => z.val true) hx
  change flip x.val true=1 at hh
  rw [AB_kernel_elements_zero] at hh
  norm_num [flip] at hh

theorem actual_BR_relative_restriction_not_surjective : ¬Function.Surjective BR_to_B := by
  intro hs
  obtain ⟨x,hx⟩ := hs (BCharge 1)
  have hh := congrArg (fun z : BKernel => z.val true) hx
  change x.val true=1 at hh
  rw [BR_kernel_elements_zero] at hh
  norm_num at hh

end SixBirdsBH.Access.CechSupport
