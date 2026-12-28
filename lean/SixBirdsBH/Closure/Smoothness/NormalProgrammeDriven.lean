import SixBirdsBH.Closure.Smoothness.NormalProgrammeCompression

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.NormalProgramme
open scoped Matrix Kronecker Matrix.Norms.L2Operator InnerProductSpace
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Replica.Scrambling
open SixBirdsBH.Access SixBirdsBH.Recovery
open Filter
open scoped Topology
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1520000
variable {F R J : Type} [Fintype F] [DecidableEq F] [Fintype R] [DecidableEq R]
    [Fintype J] [DecidableEq J] {n m : ℕ} {d η τ t r : ℝ}
open SixBirdsBH.Instruments
open CompleteSuffix CalibratedCommands JointWordErrors NormalRecordPrices ReadoutReplacements
  CalibratedPulses CompletedFlaggedBell GroupedBellRecords FilteredPortSource MatchedPortReadouts
  InstalledReadouts
open SixBirdsBH.Closure.Approximate.SelectedEarlyEstimate
variable {C I O K : Type} [Fintype C] [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    [Fintype K] {N : ℕ}

open HeldDiary
namespace Isotropic
open Sectors
variable {B : Type} [Fintype B] [DecidableEq B]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable (e : Occ B → H)

abbrev Leg (B : Type) := Bool × B

/-- Linear Heisenberg response, allowing creation and annihilation
coefficients of arbitrary size, common to the two rails. -/
def linear (a : Leg B → ℂ) (r : Qubit) (x : Words B) :=
  ∑ p : Leg B, a p • acted e p.1 p.2 r x

theorem centered (he : Orthonormal ℂ e) (a : Leg B → ℂ)
    (r : Qubit) (x y : Words B) :
    ⟪e (code x),linear e a r y⟫_ℂ = 0 := by
  simp [linear,Sectors.first he]

def common (a b : Leg B → ℂ) :=
  ∑ p : Leg B, ∑ q : Leg B, (star (a p)*b q) * weight ((p.1,q.1),p.2,q.2)

theorem quadratic (he : Orthonormal ℂ e) (a b : Leg B → ℂ)
    (x y : Words B) :
    ∑ r : Qubit, ⟪linear e a r x,linear e b r y⟫_ℂ =
      common a b * (1 : Mat (Words B)) x y := by
  simp only [linear,inner_sum,sum_inner,inner_smul_left,inner_smul_right,Finset.mul_sum]
  rw [Finset.sum_comm]
  unfold common
  rw [Finset.sum_comm (f:=fun p q => (star (a p)*b q) * weight ((p.1,q.1),p.2,q.2)),
    Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro q _
  rw [Finset.sum_comm,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p _
  simp only [← Finset.mul_sum,Sectors.order he,Matrix.one_apply,weight]
  by_cases h : x=y
  · rw [if_pos h,mul_one,show (starRingEnd ℂ) (a p) = star (a p) from rfl]
    simp only [h,and_true]
    ring
  simp [h]

def test (a b : Leg B → ℂ) : Mat (Words B) :=
  fun x y => ∑ r : Qubit, ⟪linear e a r x,linear e b r y⟫_ℂ

theorem driven (he : Orthonormal ℂ e) (a b : Leg B → ℂ) (σ : Density (R × Words B)) :
    (((1 : Mat R) ⊗ₖ test e a b)*σ.matrix).trace = common a b := by
  have hh : test e a b = common a b • (1 : Mat (Words B)) := by
    ext x y
    exact quadratic e he a b x y
  rw [hh,Matrix.kronecker_smul,Matrix.one_kronecker_one,
    Matrix.smul_mul,Matrix.one_mul,Matrix.trace_smul,σ.trace_one,smul_eq_mul,mul_one]
end Isotropic

#print axioms Isotropic.centered
#print axioms Isotropic.quadratic
#print axioms Isotropic.driven
end SixBirdsBH.Closure.Smoothness.NormalProgramme
