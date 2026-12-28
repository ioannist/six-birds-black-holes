import SixBirdsBH.Replica.Gravitational.HardFilterAtSource

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.HardFilter
open SixBirdsBH.Access.ThermalCoolingHeralded SixBirdsQGGR SixBirdsBH.Replica.Scrambling Filter
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology InnerProductSpace Kronecker
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1300000
variable {k R K : ℕ}

variable {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
variable {n : ℕ}

namespace Modes
variable (f : Fin n → G)
def space := Submodule.span ℂ (Set.range f)
instance finite : FiniteDimensional ℂ (space f) :=
  Module.Finite.span_of_finite ℂ (Set.finite_range f)

abbrev count := Module.finrank ℂ (space f)

def basis : OrthonormalBasis (Fin (count f)) ℂ (space f) := stdOrthonormalBasis ℂ _
def member (a : Fin n) : space f := ⟨f a,Submodule.subset_span (Set.mem_range_self a)⟩
def coeffs (a : Fin n) : Fin (count f) → ℂ := (basis f).repr (member f a)
def packet (l : Fin (count f)) : G := (basis f l).val

theorem actual (a : Fin n) : ∑ l, coeffs f a l • packet f l = f a := by
  have he := congrArg (space f).subtype ((basis f).sum_repr (member f a))
  rw [map_sum] at he
  simp only [map_smul] at he
  exact he

theorem independent : Orthonormal ℂ (packet f) := by
  rw [orthonormal_iff_ite]
  exact (orthonormal_iff_ite.mp (basis f).orthonormal)

theorem gram (a b : Fin n) :
    ⟪f a,f b⟫_ℂ = ∑ i, star (coeffs f a i) * coeffs f b i := by
  change ⟪member f a,member f b⟫_ℂ = _
  rw [← (basis f).repr.inner_map_map,EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct,coeffs,mul_comm]
end Modes

#print axioms Modes.actual
#print axioms Modes.independent
#print axioms Modes.gram
end SixBirdsBH.Replica.Gravitational.HardFilter
