import SixBirdsBH.Evaporation.ScheduleFuture
import SixBirdsBH.Architecture.PhysicalRetention

noncomputable section
open scoped BigOperators Matrix Kronecker
namespace SixBirdsBH.Architecture
open SixBirdsQGGR SixBirdsBH.Evaporation
variable {P E : Type*} {n : ℕ} [Fintype P] [DecidableEq P]
  [Fintype E] [DecidableEq E] {order : P ≃ Fin n}

def advancePhysical (S : LegalSchedule order) (t r : ℕ) (ρ : Density (Basis P)) :
    Density (Basis P) :=
  ρ.encode (cliffordCircuitMatrix (S.remaining t r)) (cliffordCircuit_isClifford _).1

theorem advance_physical_injective (S : LegalSchedule order) (t r : ℕ) :
    Function.Injective (advancePhysical S t r) :=
  density_encode_injective _ (cliffordCircuit_isClifford _).1

theorem retained_remaining_return (S : LegalSchedule order) (ρ : Density (Basis P × Basis E)) (t r : ℕ) :
    retainedPhysical order S ρ (t+r)=advancePhysical S t r (retainedPhysical order S ρ t) := by
  unfold retainedPhysical advancePhysical
  rw [S.state_remaining]
  apply density_ext
  change partialTraceRight ((cliffordCircuitMatrix (S.remaining t r) ⊗ₖ (1 : CMatrix (Basis E) (Basis E)))*
    (S.state ρ t).matrix*(cliffordCircuitMatrix (S.remaining t r) ⊗ₖ (1 : CMatrix (Basis E) (Basis E)))ᴴ)=_
  exact partialTraceRight_local_isometry _ (1 : CMatrix (Basis E) (Basis E)) (by simp [IsEncoding]) _

theorem terminal_from_retained (S : LegalSchedule order) (ρ : Density (Basis P × Basis E))
    (t : ℕ) (ht : t≤n) :
    terminalPhysicalRadiation order S ρ=advancePhysical S t (n-t) (retainedPhysical order S ρ t) := by
  rw [terminal_physical_return]
  have he : t+(n-t)=n := by omega
  simpa only [he] using retained_remaining_return S ρ t (n-t)

theorem retained_eq_iff_initial_physical (S : LegalSchedule order) (t : ℕ)
    (ρ σ : Density (Basis P × Basis E)) :
    retainedPhysical order S ρ t=retainedPhysical order S σ t ↔ ρ.marginalRight=σ.marginalRight := by
  unfold retainedPhysical
  rw [S.state_physical_marginal,S.state_physical_marginal]
  constructor
  · intro he
    exact density_encode_injective _ (S.cumulative_isClifford t).1 he
  · intro he
    rw [he]

end SixBirdsBH.Architecture
