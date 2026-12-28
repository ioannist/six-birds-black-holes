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

open scoped ComplexOrder MatrixOrder
namespace Powered
open SpectralContact HeldDiary

def evolved (A X : Mat I) (t : ℝ) :=
  SpectralContact.run A 0 t * X * (SpectralContact.run A 0 t)ᴴ

/-- This equality holds at each proper time, including in the
middle of a pulse and for every controlled program block. -/
theorem constant {A : Mat I} (h : A.IsHermitian) (X : Mat I) (t : ℝ) :
    (A * evolved A X t).trace = (A * X).trace := by
  have hc : A * SpectralContact.run A 0 t = SpectralContact.run A 0 t * A := by
    rw [SpectralContact.run,Complex.ofReal_zero,zero_smul,zero_add]
    exact ((Commute.refl A).smul_right _).exp_right.eq
  have hu : (SpectralContact.run A 0 t)ᴴ * SpectralContact.run A 0 t = 1 := (SpectralContact.unitary h 0 t).1
  let U := SpectralContact.run A 0 t
  change (A * (U * X * Uᴴ)).trace = _
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hc,Matrix.mul_assoc U,Matrix.trace_mul_comm,
    ← Matrix.mul_assoc,hu,Matrix.one_mul]

theorem expectation (ρ : Density I) (A : Mat I) :
    |(A*ρ.matrix).trace.re| ≤ ‖A‖ := by
  have hu := trace_pair_le_traceNorm A ρ.matrix
  have hv := trace_pair_le_traceNorm (-A) ρ.matrix
  have hh : traceNorm ρ.matrix = 1 := by
    rw [traceNorm,CFC.abs_of_nonneg _ (Matrix.nonneg_iff_posSemidef.mpr ρ.positive),ρ.trace_one,Complex.one_re]
  rw [hh,mul_one] at hu
  rw [hh,mul_one,norm_neg,Matrix.neg_mul,Matrix.trace_neg,Complex.neg_re] at hv
  exact abs_le.mpr ⟨by linarith,hu⟩

def fuel (A X : Mat I) (p g : ℝ) := p-g*(A*X).trace.re

theorem internal {A : Mat I} (h : A.IsHermitian) (ρ : Density I) (p g t : ℝ)
    (hp : |g| * ‖A‖ < p) :
    0 < fuel A ρ.matrix p g ∧
    fuel A ρ.matrix p g + g * (A * evolved A ρ.matrix t).trace.re = p ∧
    fuel A ρ.matrix p 0 = p := by
  have hs : |g*(A*ρ.matrix).trace.re| < p := by
    rw [abs_mul]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (expectation ρ A) (abs_nonneg _)) hp
  rw [constant h]
  unfold fuel
  exact ⟨sub_pos.mpr (abs_lt.mp hs).2,by ring,by ring⟩

omit [DecidableEq I] in
theorem work (A X : Mat I) (g : ℝ → ℝ) (q w p : ℝ) (h : HasDerivAt g w q) :
    HasDerivAt (fun s => fuel A X p (g s)) (-(w*(A*X).trace.re)) q :=
  (h.mul_const _).const_sub _

end Powered

#print axioms Powered.constant
#print axioms Powered.expectation
#print axioms Powered.internal
#print axioms Powered.work
end SixBirdsBH.Closure.Smoothness.NormalProgramme
