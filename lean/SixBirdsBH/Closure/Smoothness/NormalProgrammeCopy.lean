import SixBirdsBH.Closure.Smoothness.NormalProgrammeClock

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

namespace Powered
open PhysicalProcessor HeldDiary

/-- Linear response to an arbitrary overlap variation is zero
on every branch of the untouched reference and during the pulse.
The control block can be an unnormalized off-diagonal block. -/
theorem copy_mean (p : Accuracy) :
    ∃ d : ℝ, 0 < d ∧ 1/(1+Real.exp d) = CalibratedPulses.flip p.b ∧
    ∀ (X : Mat Qubit) (t z : ℝ),
      let Y := X ⊗ₖ thermalBit (CalibratedPulses.flip p.b)
      (overlap * evolved overlap Y t).trace = 0 ∧
      -z * (overlap * evolved overlap Y t).trace.re = 0 := by
  obtain ⟨d,hd,he⟩ := (thermal p.pos p.cap).2.2
  refine ⟨d,hd,he,?_⟩
  intro X t z
  dsimp only
  rw [constant PhysicalProcessor.hermitians.2.2.2,overlap_mean]
  simp

/-- One reserve for every stage and each unknown control state.
The bound is on the physical envelopes before a setting is loaded. -/
def reserve (A : K → Mat I) (B : K → ℝ) (w : ℝ) :=
  1+|w|+∑ k, |B k| * ‖A k‖

theorem protected_mass (A : K → Mat I) (h : ∀ i, (A i).IsHermitian)
    (B : K → ℝ) (w : ℝ) (k : K) (g t : ℝ) (hg : |g| ≤ B k)
    (ρ : Density I) :
    let p := reserve A B w
    |w| < fuel (A k) ρ.matrix p g ∧
    fuel (A k) ρ.matrix p g + g * (A k * evolved (A k) ρ.matrix t).trace.re = p ∧
    fuel (A k) ρ.matrix p 0 = p := by
  have hh : |g| * ‖A k‖ < reserve A B w - |w| := by
    have hu := Finset.single_le_sum (f:=fun i => |B i| * ‖A i‖)
      (fun i _ => by positivity) (Finset.mem_univ k)
    have hc := mul_le_mul_of_nonneg_right (hg.trans (le_abs_self _)) (norm_nonneg (A k))
    unfold reserve
    linarith
  have hb := internal (h k) ρ (reserve A B w - |w|) g t hh
  have hc := internal (h k) ρ (reserve A B w) g t (by linarith [abs_nonneg w])
  refine ⟨?_,hc.2⟩
  unfold fuel at *
  linarith [hb.1]

/-- Every field test is unchanged by a purely internal suffix
even on an entangled state. No product density assumption. -/
theorem disconnected (X : Mat (F × I)) (T : Mat F) (U : Mat I) (hu : Uᴴ * U = 1) :
    let V := (1 : Mat F) ⊗ₖ U
    let B := T ⊗ₖ (1 : Mat I)
    (B * (V * X * Vᴴ)).trace = (B * X).trace := by
  dsimp only
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.trace_mul_comm,← Matrix.mul_assoc,
    ← Matrix.mul_assoc,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,Matrix.one_mul,
    Matrix.mul_one,Matrix.mul_one,hu]

end Powered

#print axioms Powered.copy_mean
#print axioms Powered.protected_mass
#print axioms Powered.disconnected
end SixBirdsBH.Closure.Smoothness.NormalProgramme
