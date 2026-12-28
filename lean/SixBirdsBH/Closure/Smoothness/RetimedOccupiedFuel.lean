import SixBirdsBH.Closure.Smoothness.RetimedReachedCircuit
import SixBirdsBH.Closure.Smoothness.NormalProgrammeCopy

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.NarrowStation
set_option maxHeartbeats 1050000
open scoped Matrix Kronecker Topology
open Filter
namespace Source
variable {A : Type*} [Ring A] [Algebra ℂ A]
variable {P F G Z : A}

open SixBirdsQGGR SixBirdsBH.Evaporation WholeRadiationChart
open TaggedRadiationContact OccupiedContact
open scoped Matrix.Norms.Operator
set_option synthInstance.maxSize 1500
variable {R I J : Type} [Fintype R] [DecidableEq R] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J]
variable {D S : Type}
namespace Live

open NormalProgramme Powered
open SixBirdsBH.Access SixBirdsBH.Recovery SixBirdsBH.Instruments
open CompleteSuffix CalibratedCommands JointWordErrors NormalRecordPrices ReadoutReplacements
  CalibratedPulses CompletedFlaggedBell GroupedBellRecords FilteredPortSource MatchedPortReadouts
  InstalledReadouts
open SpectralContact HeldDiary

def actuator (ρ : Density (R × J)) : Density J :=
  (ρ.reindex (Equiv.prodComm _ _)).marginalRight

theorem drive_entry (ρ : Density (R × J)) (A : Square J) :
    eval ρ.matrix ((1 : Square R) ⊗ₖ A) = (A*(actuator ρ).matrix).trace := by
  change (((1 : Square R) ⊗ₖ A)*ρ.matrix).trace = _
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.kronecker_apply,
    Fintype.sum_prod_type,Matrix.one_apply,mul_ite,mul_one,mul_zero,
    ite_mul,zero_mul,one_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true,
    actuator,Density.marginalRight,Density.reindex,partialTraceRight,Matrix.submatrix_apply,
    Matrix.of_apply,Equiv.prodComm_symm,Equiv.prodComm_apply,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  simp

variable {K : Type} [Fintype K]

/-- Same full input and same emitted drive, even when the data
    and actuator are entangled and the latter is a failed pickup. -/
theorem fuel_return (A : K → Square J) (h : ∀ i, (A i).IsHermitian)
    (B : K → ℝ) (w : ℝ) (k : K) (g t : ℝ) (hg : |g| ≤ B k)
    (ρ : Density (R × J)) (X : D → Square R) :
    let p := Powered.reserve A B w
    let U := SpectralContact.run (A k) 0 t
    let η := afterUnit ρ.matrix U
    view (eval η) (other J ∘ X) = view (eval ρ.matrix) (other J ∘ X) ∧
    |w| < Powered.fuel (A k) (actuator ρ).matrix p g ∧
    Powered.fuel (A k) (actuator ρ).matrix p g +
      g * (eval η ((1 : Square R) ⊗ₖ A k)).re = p ∧
    Powered.fuel (A k) (actuator ρ).matrix p 0 = p := by
  intro p U η
  have hc : Commute (A k) U := by
    unfold U
    rw [SpectralContact.run,Complex.ofReal_zero,zero_smul,zero_add]
    exact ((Commute.refl (A k)).smul_right _).exp_right
  have hu : Uᴴ*U = 1 := (SpectralContact.unitary (h k) 0 t).1
  refine ⟨detach_both _ _ hu X,?_⟩
  have e := protected_mass A h B w k g t hg (actuator ρ)
  dsimp only at e
  rw [constant (h k)] at e
  rw [show η = afterUnit ρ.matrix U from rfl,detach_held _ _ hu _ _ hc,drive_entry]
  exact e
end Live
end Source

#print axioms Source.Live.actuator
#print axioms Source.Live.drive_entry
#print axioms Source.Live.fuel_return
end SixBirdsBH.Closure.Smoothness.NarrowStation
