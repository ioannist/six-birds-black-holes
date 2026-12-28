import SixBirdsBH.Limits.OrderingMark
import Mathlib.LinearAlgebra.Dimension.Free

/-! A generic finite-vector-space lemma keeps dependent marked-subspace
instances outside the scalar/kernel construction used by its source action. -/
noncomputable section
namespace SixBirdsBH.Limits.OrderingFunctional

private theorem functional_one {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (f : V →ₗ[ZMod 2] ZMod 2) (hf : f ≠ 0) : ∃ v, f v = 1 := by
  have hn : ∃ v, f v ≠ 0 := by
    by_contra! h
    apply hf
    ext v
    exact h v
  obtain ⟨v, hv⟩ := hn
  exact ⟨v, (SixBirdsBH.Evaporation.FrameSynthesis.bit_cases (f v)).resolve_left hv⟩

private def split {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (f : V →ₗ[ZMod 2] ZMod 2) (v : V) (hv : f v = 1) :
    V ≃ₗ[ZMod 2] (ZMod 2 × LinearMap.ker f) where
  toFun x := (f x, ⟨x - f x • v, by simp [map_sub, map_smul, hv]⟩)
  invFun x := x.1 • v + x.2.val
  left_inv x := by dsimp only; abel
  right_inv x := by
    apply Prod.ext
    · simp [map_add, map_smul, hv]
    · apply Subtype.ext
      change x.1 • v + x.2.val - f (x.1 • v + x.2.val) • v = x.2.val
      have hz : f x.2.val = 0 := x.2.property
      rw [map_add, map_smul, hv, hz, smul_eq_mul, mul_one, add_zero]
      abel
  map_add' x y := by
    apply Prod.ext
    · exact map_add f x y
    · apply Subtype.ext
      change (x+y)-f (x+y) • v = (x-f x • v)+(y-f y • v)
      rw [map_add, add_smul]
      abel
  map_smul' a x := by
    apply Prod.ext
    · exact map_smul f a x
    · apply Subtype.ext
      change a • x - f (a • x) • v = a • (x-f x • v)
      simp only [map_smul, smul_sub, smul_smul, smul_eq_mul]

private theorem split_symm_value {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (f : V →ₗ[ZMod 2] ZMod 2) (v : V) (hv : f v = 1)
    (x : ZMod 2 × LinearMap.ker f) : f ((split f v hv).symm x) = x.1 := by
  change f (x.1 • v + x.2.val) = x.1
  have hz : f x.2.val = 0 := x.2.property
  rw [map_add, map_smul, hv, hz, smul_eq_mul, mul_one, add_zero]

private theorem kernel_rank {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [FiniteDimensional (ZMod 2) V]
    (f : V →ₗ[ZMod 2] ZMod 2) (hf : f ≠ 0) :
    Module.finrank (ZMod 2) (LinearMap.ker f) = Module.finrank (ZMod 2) V - 1 := by
  obtain ⟨v, hv⟩ := functional_one f hf
  have hs : LinearMap.range f = ⊤ := LinearMap.range_eq_top.mpr (by
    intro a
    refine ⟨a • v, ?_⟩
    rw [map_smul, hv, smul_eq_mul, mul_one])
  have hr : Module.finrank (ZMod 2) (LinearMap.range f) = 1 := by
    rw [hs, finrank_top, Module.finrank_self]
  have h := f.finrank_range_add_finrank_ker
  rw [hr] at h
  omega

/-- Equal-dimensional finite binary vector spaces with nonzero functionals
have a linear equivalence preserving the actual functional values. -/
theorem nonzero_equiv {V V' : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [AddCommGroup V'] [Module (ZMod 2) V']
    [FiniteDimensional (ZMod 2) V] [FiniteDimensional (ZMod 2) V']
    (f : V →ₗ[ZMod 2] ZMod 2) (g : V' →ₗ[ZMod 2] ZMod 2)
    (hf : f ≠ 0) (hg : g ≠ 0)
    (hd : Module.finrank (ZMod 2) V = Module.finrank (ZMod 2) V') :
    ∃ e : V ≃ₗ[ZMod 2] V', ∀ x, g (e x) = f x := by
  obtain ⟨v, hv⟩ := functional_one f hf
  obtain ⟨w, hw⟩ := functional_one g hg
  let ep : V ≃ₗ[ZMod 2] (ZMod 2 × LinearMap.ker f) := split f v hv
  let eq : V' ≃ₗ[ZMod 2] (ZMod 2 × LinearMap.ker g) := split g w hw
  have hker : Module.finrank (ZMod 2) (LinearMap.ker f) =
      Module.finrank (ZMod 2) (LinearMap.ker g) := by
    rw [kernel_rank f hf, kernel_rank g hg, hd]
  let ek : LinearMap.ker f ≃ₗ[ZMod 2] LinearMap.ker g :=
    LinearEquiv.ofFinrankEq (LinearMap.ker f) (LinearMap.ker g) hker
  let e : V ≃ₗ[ZMod 2] V' :=
    (ep.trans ((LinearEquiv.refl (ZMod 2) (ZMod 2)).prodCongr ek)).trans eq.symm
  refine ⟨e, ?_⟩
  intro x
  change g (eq.symm (f x, ek (ep x).2)) = f x
  exact split_symm_value g w hw (f x, ek (ep x).2)

#print axioms nonzero_equiv

end SixBirdsBH.Limits.OrderingFunctional
