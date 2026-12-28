import SixBirdsBH.Evaporation.ScheduleTerminal
import SixBirdsBH.Evaporation.ScheduleWireBridge

noncomputable section
open scoped BigOperators Matrix Kronecker
namespace SixBirdsBH.Architecture
open SixBirdsQGGR SixBirdsBH.Evaporation
variable {P E : Type*} {n : ℕ} [Fintype P] [DecidableEq P]
  [Fintype E] [DecidableEq E] (order : P ≃ Fin n)

def radiationOfPhysical (t : ℕ) (ρ : Density (Basis P)) : Density (Basis (Radiation order t)) :=
  (ρ.reindex (cutBasisEquiv (physicalCut order t))).marginalRight

/-- Both partial traces and the actual chart commute for arbitrary joint
physical/environment states, including entangled and mixed states. -/
theorem radiation_of_joint (t : ℕ) (ρ : Density (Basis P × Basis E)) :
    radiationOfPhysical order t ρ.marginalRight=(ρ.reindex (LegalSchedule.chart order t)).marginalRight := by
  apply density_ext
  ext a b
  change (∑ h : Basis (Hole order t),∑ e : Basis E,
    ρ.matrix ((cutBasisEquiv (physicalCut order t)).symm (a,h),e)
      ((cutBasisEquiv (physicalCut order t)).symm (b,h),e))=
    ∑ he : Basis (Hole order t) × Basis E,
      ρ.matrix ((cutBasisEquiv (physicalCut order t)).symm (a,he.1),he.2)
        ((cutBasisEquiv (physicalCut order t)).symm (b,he.1),he.2)
  rw [Fintype.sum_prod_type]

def retainedPhysical (S : LegalSchedule order) (ρ : Density (Basis P × Basis E)) (t : ℕ) :
    Density (Basis P) := (S.state ρ t).marginalRight

theorem retained_current_return (S : LegalSchedule order) (ρ : Density (Basis P × Basis E)) (t : ℕ) :
    radiationOfPhysical order t (retainedPhysical order S ρ t)=(S.atCut ρ t).marginalRight :=
  radiation_of_joint order t (S.state ρ t)

def terminalPhysicalRadiation (S : LegalSchedule order) (ρ : Density (Basis P × Basis E)) :
    Density (Basis P) :=
  ((S.atCut ρ n).marginalRight).reindex (wireBasisEquiv (terminalRadiation order))

theorem terminal_physical_return (S : LegalSchedule order) (ρ : Density (Basis P × Basis E)) :
    terminalPhysicalRadiation order S ρ=retainedPhysical order S ρ n :=
  terminal_radiation_density order (S.state ρ n)

/-- Isometric evolution preserves every distinction between input densities.
It supplies no visibility of external reference correlations from a local state. -/
theorem density_encode_injective {I : Type*} [Fintype I] [DecidableEq I]
    (U : CMatrix I I) (hU : IsEncoding U) : Function.Injective (fun ρ : Density I => ρ.encode U hU) := by
  intro ρ σ he
  have hh := congrArg (fun τ : Density I => Uᴴ*τ.matrix*U) he
  have hc (M : CMatrix I I) : Uᴴ*(U*M*Uᴴ)*U=M := by
    calc
      _=(Uᴴ*U)*M*(Uᴴ*U) := by noncomm_ring
      _=M := by rw [hU,Matrix.one_mul,Matrix.mul_one]
  apply density_ext
  exact (hc ρ.matrix).symm.trans (hh.trans (hc σ.matrix))

end SixBirdsBH.Architecture
