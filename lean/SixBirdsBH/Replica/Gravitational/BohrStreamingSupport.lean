import SixBirdsBH.Replica.Gravitational.BohrRetainedChannels
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! The exact radiation support of the same retaining instrument, with
packets added in their physical order of arrival. -/
noncomputable section
open Matrix Finset
open scoped Matrix BigOperators

namespace SixBirdsBH.Replica.Gravitational

variable {I : Type*} [Fintype I] [DecidableEq I]

def bohrRadiationVector (E : I → ℝ) (O : Matrix I I ℂ) (g Ω δ : ℝ)
    (n : ℕ) (j i : I) : EuclideanSpace ℂ (BohrRadiation E n) :=
  WithLp.toLp 2 (fun r => bohrRetainedHoleOp E O g Ω δ n r j i)

def bohrRadiationSupport (E : I → ℝ) (O : Matrix I I ℂ) (g Ω δ : ℝ) (n : ℕ) :
    Submodule ℂ (EuclideanSpace ℂ (BohrRadiation E n)) :=
  Submodule.span ℂ (Set.range fun p : I × I => bohrRadiationVector E O g Ω δ n p.1 p.2)

/-- Every input column and every hole output uses the same radiation
support, of dimension at most the square of the hole dimension. -/
theorem bohr_radiation_support_dimension (E : I → ℝ) (O : Matrix I I ℂ) (g Ω δ : ℝ)
    (n : ℕ) :
    Module.finrank ℂ (bohrRadiationSupport E O g Ω δ n) ≤ Fintype.card I ^ 2 := by
  have h := finrank_range_le_card
    (R := ℂ) (fun p : I × I => bohrRadiationVector E O g Ω δ n p.1 p.2)
  simpa [bohrRadiationSupport, Fintype.card_prod, pow_two] using h

/-- This is the last-packet recurrence on the actual retained amplitudes.
It preserves the complex coefficients, including all free phases. -/
theorem bohr_radiation_vector_arrival (E : I → ℝ) (O : Matrix I I ℂ) (g Ω δ : ℝ)
    (n : ℕ) (k : Option (EmissionFrequency E)) (r : BohrRadiation E n) (j i : I) :
    bohrRadiationVector E O g Ω δ (n + 1) j i (Fin.snoc r k) =
      ∑ l, finiteEmissionOperations E O g Ω δ k j l *
        bohrRadiationVector E O g Ω δ n l i r := by
  change bohrRetainedHoleOp E O g Ω δ (n + 1) (Fin.snoc r k) j i =
     (finiteEmissionOperations E O g Ω δ k * bohrRetainedHoleOp E O g Ω δ n r) j i
  suffices h : bohrRetainedHoleOp E O g Ω δ (n + 1) (Fin.snoc r k) =
      finiteEmissionOperations E O g Ω δ k * bohrRetainedHoleOp E O g Ω δ n r by
    rw [h]
  clear j i
  induction n with
  | zero =>
    have hr : Fin.snoc r k = Fin.cons (α := fun _ => Option (EmissionFrequency E)) k r := by
      rw [Fin.snoc_zero]
      funext a
      have ha : a = 0 := Fin.ext (by have := a.isLt; omega)
      subst a
      exact (Fin.cons_zero (α := fun _ => Option (EmissionFrequency E)) k r).symm
    have hzero : bohrRetainedHoleOp E O g Ω δ 0 r = 1 := by ext i j; rfl
    rw [hr, bohr_hole_op_cons, hzero, Matrix.one_mul, Matrix.mul_one]
  | succ n ih =>
    change (Fin (n + 1) → Option (EmissionFrequency E)) at r
    let a := r 0
    let rs := Fin.tail r
    have hr : r = Fin.cons a rs := (Fin.cons_self_tail r).symm
    rw [hr]
    rw [← Fin.cons_snoc_eq_snoc_cons, bohr_hole_op_cons, ih, bohr_hole_op_cons, Matrix.mul_assoc]

/-- In the actual product coordinates, fixing the last packet puts each
new radiation vector back in the previous support. This works
simultaneously for all matrix entries of one channel. -/
theorem bohr_radiation_slice_mem (E : I → ℝ) (O : Matrix I I ℂ) (g Ω δ : ℝ)
    (n : ℕ) (k : Option (EmissionFrequency E))
    (v : EuclideanSpace ℂ (BohrRadiation E (n + 1)))
    (hv : v ∈ bohrRadiationSupport E O g Ω δ (n + 1)) :
    WithLp.toLp 2 (fun r => v (Fin.snoc r k)) ∈ bohrRadiationSupport E O g Ω δ n := by
  let slice : EuclideanSpace ℂ (BohrRadiation E (n + 1)) →ₗ[ℂ]
      EuclideanSpace ℂ (BohrRadiation E n) :=
    { toFun := fun v => WithLp.toLp 2 (fun r => v (Fin.snoc r k))
      map_add' := by intro x y; ext r; rfl
      map_smul' := by intro c x; ext r; rfl }
  change slice v ∈ bohrRadiationSupport E O g Ω δ n
  rw [bohrRadiationSupport] at hv
  refine Submodule.span_induction (p := fun v _ => slice v ∈ bohrRadiationSupport E O g Ω δ n)
    ?_ ?_ ?_ ?_ hv
  · rintro _ ⟨⟨j, i⟩, rfl⟩
    have he : slice (bohrRadiationVector E O g Ω δ (n + 1) j i) =
        ∑ l, finiteEmissionOperations E O g Ω δ k j l • bohrRadiationVector E O g Ω δ n l i := by
      ext r
      simpa [slice] using bohr_radiation_vector_arrival E O g Ω δ n k r j i
    rw [he]
    exact Submodule.sum_mem _ (fun l _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨(l, i), rfl⟩))
  · change slice 0 ∈ _
    rw [map_zero]
    exact Submodule.zero_mem _
  · intro _ _ _ _ hx hy
    exact (map_add slice _ _).symm ▸ Submodule.add_mem _ hx hy
  · intro _ _ _ hx
    exact (map_smul slice _ _).symm ▸ Submodule.smul_mem _ _ hx

#print axioms bohr_radiation_support_dimension
#print axioms bohr_radiation_vector_arrival
#print axioms bohr_radiation_slice_mem

end SixBirdsBH.Replica.Gravitational
