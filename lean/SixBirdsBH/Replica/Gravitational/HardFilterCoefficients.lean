import SixBirdsBH.Replica.Gravitational.HardFilterTail

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.HardFilter
open SixBirdsBH.Access.ThermalCoolingHeralded SixBirdsQGGR SixBirdsBH.Replica.Scrambling Filter
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology InnerProductSpace Kronecker
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1300000
variable {k R K : ℕ}

variable {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
variable {I : Type} [Fintype I]

/-- A single finite rest-space chart for the selected two columns.
The complement is priced separately on the ideal residual. -/
structure Coordinates (Z : I → G) where
  N : ℕ
  f : Fin N → G →ₗ[ℂ] ℂ
  small : ∀ x, ∑ b, ‖f b x‖^2 ≤ ‖x‖^2
  exact_at : ∀ i, ∑ b, ‖f b (Z i)‖^2 = ‖Z i‖^2

def chart (Z : I → G) : Coordinates Z := by
  let S := Submodule.span ℂ (Set.range Z)
  haveI : FiniteDimensional ℂ S := Module.Finite.span_of_finite ℂ (Set.finite_range Z)
  let e := stdOrthonormalBasis ℂ S
  let v : Fin (Module.finrank ℂ S) → G := fun b => (e b).val
  have he : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite]
    exact orthonormal_iff_ite.mp e.orthonormal
  refine ⟨_,fun b => (innerSL ℂ (v b)).toLinearMap,
    fun x => he.sum_inner_products_le x,fun i => ?_⟩
  let z : S := ⟨Z i,Submodule.subset_span (Set.mem_range_self i)⟩
  exact e.sum_sq_norm_inner_right z

def ideal (X : Fin 2 → Occ k → G) (i j : Fin 2) (m : Occ k) : G :=
  if i = j then X 0 m else 0
def defect (X : Fin 2 → Occ k → G) (A : Fin 2 → Occ k → G) (i j : Fin 2) (m : Occ k) :=
  A j m - ideal X i j m

omit [InnerProductSpace ℂ G] in
theorem exhaust_error (X : Fin 2 → Occ k → G) (A : Fin 2 → Occ k → G)
    (i j : Fin 2) (h : R ≤ K) :
    mass K (defect X (fun j => leftCut R (A j)) i j) ≤
      mass K (defect X A i j) + mass K (X 0) - mass R (X 0) := by
  rw [← mass_on (X 0) h]
  unfold mass
  rw [← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun m _ => ?_
  by_cases hm : number m.val ≤ R
  · simp [defect,leftCut,hm]
  · by_cases hi : i = j
    · simp [defect,leftCut,ideal,hm,hi]
    · simp [defect,leftCut,ideal,hm,hi]
      positivity

#print axioms Coordinates
#print axioms chart
#print axioms ideal
#print axioms defect
#print axioms exhaust_error
end SixBirdsBH.Replica.Gravitational.HardFilter
