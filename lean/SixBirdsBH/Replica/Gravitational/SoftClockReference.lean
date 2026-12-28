import SixBirdsBH.Replica.Gravitational.SoftClockPointwise

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.SoftClock
open Matrix Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Matrix BigOperators Matrix.Norms.L2Operator
set_option maxHeartbeats 1500000

open SixBirdsQGGR SixBirdsBH.Decoding SixBirdsBH.Evaporation SixBirdsBH.Recovery
open SixBirdsBH.Limits.NativeWordSource SixBirdsBH.Replica.Scrambling

open Real

variable {l : ℝ} {D : ℕ}

def nativeB (l : ℝ) := 2 / √(1 - canonicalHeatQ l ^ 4)
def offPrice (l : ℝ) := 4 * nativeB l
def oldLevel (l : ℝ) (r : ListOf D) : ListOf D := fun i => clipAt l (r i)

/-- The deterministic clipped reference matrix in the frozen tie basis.
W is the relative unitary from that basis to the B eigenbasis. -/
def matter (l : ℝ) (e : ListOf D) (W : Matrix.unitaryGroup (Fin D) ℂ) : Coupling D :=
  W.valᴴ * Matrix.diagonal (fun i => (bohrScalarModeClip (2*nativeB l) (e i) : ℂ)) * W.val

def off (l : ℝ) (e : ListOf D) (W : Matrix.unitaryGroup (Fin D) ℂ) :=
  matter l e W - Matrix.diagonal (fun i => matter l e W i i)

theorem matter_le (l : ℝ) (e : ListOf D) (W : Matrix.unitaryGroup (Fin D) ℂ) :
    ‖matter l e W‖ ≤ 2*nativeB l := by
  let c := 2*nativeB l
  let Z := Matrix.diagonal (fun i => (bohrScalarModeClip c (e i) : ℂ))
  have hc : 0 ≤ c := by unfold c nativeB; positivity
  have he : ‖Z‖ ≤ c := by
    rw [Matrix.l2_opNorm_diagonal,pi_norm_le_iff_of_nonneg hc]
    intro i
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact abs_le.mpr ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩
  have hu := matrix_unitary_norm_le_one W
  have hv : ‖W.valᴴ‖ ≤ 1 := by rw [Matrix.l2_opNorm_conjTranspose]; exact hu
  exact (Matrix.l2_opNorm_mul _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hu).trans
    ((Matrix.l2_opNorm_mul _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hv).trans he)))

theorem off_le (l : ℝ) (e : ListOf D) (W : Matrix.unitaryGroup (Fin D) ℂ) :
    ‖off l e W‖ ≤ offPrice l := by
  have h := matter_le l e W
  have he : ‖Matrix.diagonal (fun i => matter l e W i i)‖ ≤ 2*nativeB l := by
    rw [Matrix.l2_opNorm_diagonal,pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans h)]
    exact fun i => (entry_le _ i i).trans h
  exact (norm_sub_le _ _).trans ((add_le_add h he).trans_eq (by unfold offPrice; ring))

theorem reference_unit (h : 0 < l) (r : ListOf D) (i : Fin D) :
    |oldLevel l r i / bohrRawRadius l| ≤ 1 := clip_unit h _

#print axioms matter_le
#print axioms off_le
#print axioms reference_unit
end SixBirdsBH.Replica.Gravitational.SoftClock
