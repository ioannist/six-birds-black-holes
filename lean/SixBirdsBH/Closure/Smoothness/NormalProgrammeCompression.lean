import SixBirdsBH.Closure.Smoothness.NormalProgrammeBill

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

abbrev Term (B : Type) := (Bool × Bool) × (B × B)
abbrev Single (B : Type) := Bool × B × Qubit

def weight (p : Term B) : ℂ :=
  if p.2.1=p.2.2 ∧ p.1.1=p.1.2 then (if p.1.1 then 3 else 1) else 0

def pulled (a : ℂ) (l : Single B → ℂ) (q : Term B → ℂ) : Mat (Words B) :=
  fun x y => a * (1 : Mat (Words B)) x y +
    (∑ p : Single B, l p * ⟪e (code x), acted e p.1 p.2.1 p.2.2 y⟫_ℂ) +
    ∑ p : Term B, q p *
      ∑ u : Qubit, ⟪acted e p.1.1 p.2.1 u x, acted e p.1.2 p.2.2 u y⟫_ℂ

theorem scalar (he : Orthonormal ℂ e) (a : ℂ) (l : Single B → ℂ) (q : Term B → ℂ) :
    pulled e a l q = (a + ∑ p, q p * weight p) • (1 : Mat (Words B)) := by
  ext x y
  simp only [pulled,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,
    Sectors.first he,Sectors.order he,mul_zero,Finset.sum_const_zero,add_zero]
  by_cases h : x=y <;> simp [h,weight]

/-- Every input block of the unknown code and an unrestricted
reference is retained through the whole quadratic compression. -/
theorem reference (he : Orthonormal ℂ e) (a : ℂ) (l : Single B → ℂ)
    (q : Term B → ℂ) (σ : Density (R × Words B)) :
    (((1 : Mat R) ⊗ₖ pulled e a l q) * σ.matrix).trace =
      a + ∑ p, q p * weight p := by
  rw [scalar e he,Matrix.kronecker_smul,Matrix.one_kronecker_one,
    Matrix.smul_mul,Matrix.one_mul,Matrix.trace_smul,σ.trace_one,smul_eq_mul,mul_one]

/-- Removing the second rail exposes the occupied bit. -/
theorem distinguish (he : Orthonormal ℂ e) (i : B) :
    let a : Words B := fun _ => 0
    let b : Words B := fun _ => 1
    ⟪acted e false i 0 a,acted e false i 0 a⟫_ℂ = 1 ∧
    ⟪acted e false i 0 b,acted e false i 0 b⟫_ℂ = 0 := by
  simp only [Sectors.both he]
  norm_num [diag,bit]

end Isotropic

#print axioms Isotropic.scalar
#print axioms Isotropic.reference
#print axioms Isotropic.distinguish
end SixBirdsBH.Closure.Smoothness.NormalProgramme
