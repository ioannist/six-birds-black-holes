import SixBirdsBH.Horizon.FiberEntropy
import SixBirdsBH.Horizon.SectorCode

noncomputable section
open scoped BigOperators Matrix Kronecker
namespace SixBirdsBH.Horizon
open SixBirdsQGGR SixBirdsBH.Evaporation
variable {H S : Type*} [Fintype H] [DecidableEq H] [Nonempty H]
  [Fintype S] [DecidableEq S]

/-- The uniform logical catalog, encoded by the actual graph isometry. -/
def uniformSectorState (q : H → S) : Density (H × S) :=
  (maximallyMixed H).encode (sectorEncoding q) (sector_encoding_isometry q)

/-- A declared dimension observable; no physical area scale is asserted. -/
def logFiberArea (q : H → S) : CMatrix H H :=
  sectorDiagonal q (fun s => (Real.log (fiberCard q s) : ℂ))

theorem fiber_volume_weighted (q : H → S) :
    fiberVolume q=∑ s,((FiniteLaw.uniform H).push q).mass s*Real.log (fiberCard q s) := by
  rw [push_expectation]
  simp only [fiberVolume,FiniteLaw.uniform,← Finset.mul_sum]

theorem diagonal_uniform_expectation (f : H → ℝ) :
    Matrix.trace (Matrix.diagonal (fun h => (f h : ℂ))*(maximallyMixed H).matrix)=
      (((Fintype.card H : ℝ)⁻¹*∑ h,f h : ℝ) : ℂ) := by
  simp only [maximallyMixed,Matrix.diagonal_mul_diagonal,Matrix.trace_diagonal,
    Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_natCast,Complex.ofReal_sum]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro h _
  ring

theorem log_fiber_area_expectation (q : H → S) :
    Matrix.trace (logFiberArea q*(maximallyMixed H).matrix)=(fiberVolume q : ℂ) :=
  diagonal_uniform_expectation (fun h => Real.log (fiberCard q (q h)))

/-- The same expectation on the original encoded quantum state, with the
operator acting on the exterior factor rather than on the logical label. -/
theorem encoded_area_expectation (q : H → S) :
    Matrix.trace (((1 : CMatrix H H) ⊗ₖ
      Matrix.diagonal (fun s => (Real.log (fiberCard q s) : ℂ)))*
      (uniformSectorState q).matrix)=(fiberVolume q : ℂ) := by
  change Matrix.trace (_*(sectorEncoding q*(maximallyMixed H).matrix*(sectorEncoding q)ᴴ))=_
  rw [trace_encoded_pairing,sector_center_exposed]
  exact log_fiber_area_expectation q

/-- Exact Shannon/quantum expectation return. The trace is the declared
central dimension observable, not radiation Renyi entropy. -/
theorem shannon_area_return (q : H → S) :
    (FiniteLaw.uniform H).entropy=((FiniteLaw.uniform H).push q).entropy+
      (Matrix.trace (((1 : CMatrix H H) ⊗ₖ
        Matrix.diagonal (fun s => (Real.log (fiberCard q s) : ℂ)))*
        (uniformSectorState q).matrix)).re := by
  rw [encoded_area_expectation,Complex.ofReal_re]
  exact uniform_fiber_shannon q

/-- A sector's actual multiplicity is the dimension of its logical basis
subspace; it is computed from the code catalog rather than supplied separately. -/
theorem sector_fiber_dimension (q : H → S) (s : S) :
    Fintype.card {h : H // q h=s}=fiberCard q s := by
  exact Fintype.card_subtype _

section Dimensions
variable (d : S → ℕ)

def dimensionSector : ((s : S) × Fin (d s)) → S := Sigma.fst

def dimensionFiberEquiv (s : S) :
    {h : (a : S) × Fin (d a) // dimensionSector d h=s} ≃ Fin (d s) where
  toFun h := by
    rcases h with ⟨⟨a,i⟩,he⟩
    change a=s at he
    subst a
    exact i
  invFun i := ⟨⟨s,i⟩,rfl⟩
  left_inv h := by
    rcases h with ⟨⟨a,i⟩,he⟩
    change a=s at he
    subst a
    rfl
  right_inv _ := rfl

variable [Nonempty ((s : S) × Fin (d s))]

theorem dimension_fiber_card (s : S) : fiberCard (dimensionSector d) s=d s := by
  rw [← sector_fiber_dimension]
  exact (Fintype.card_congr (dimensionFiberEquiv d s)).trans (Fintype.card_fin _)

theorem dimension_sector_probability (s : S) :
    ((FiniteLaw.uniform ((a : S) × Fin (d a))).push (dimensionSector d)).mass s=
      (d s : ℝ)/(∑ a,d a : ℝ) := by
  rw [uniform_push_mass,dimension_fiber_card,Fintype.card_sigma]
  simp

theorem dimension_area_weighted :
    fiberVolume (dimensionSector d)=
      ∑ s,((FiniteLaw.uniform ((a : S) × Fin (d a))).push (dimensionSector d)).mass s*
        Real.log (d s) := by
  rw [fiber_volume_weighted]
  simp_rw [dimension_fiber_card]

end Dimensions
end SixBirdsBH.Horizon
