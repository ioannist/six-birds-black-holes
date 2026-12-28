import SixBirdsBH.Closure.Smoothness.HeldQuadratures
import SixBirdsBH.Closure.Smoothness.HeldPurification

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.HeldDiary
open scoped Matrix Kronecker Matrix.Norms.L2Operator InnerProductSpace
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Replica.Scrambling
open SixBirdsBH.Access SixBirdsBH.Recovery
open Filter
open scoped Topology
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 750000
variable {F R J : Type} [Fintype F] [DecidableEq F] [Fintype R] [DecidableEq R]
    [Fintype J] [DecidableEq J] {n m : ℕ} {d η τ t r : ℝ}

open NormalRecordPrices
variable {A : Type*} [Norm A] {X Y : A → ℝ}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {K : Type} [NormedAddCommGroup K] [NormedSpace ℝ K]

/-- Actual moment data for one bank. All moments and local gains
are taken after the preceding actual stages. The filtered code
vectors retain both branches of the unknown input. -/
structure Stage (K : Type) [NormedAddCommGroup K] where
  ρ : Density Qubit
  excited : Qubit → K
  idle : Qubit → K
  u : Quad K
  translated : Quad K
  localWrite : Quad K
  implemented : Quad K
  entering : Quad K
  qGain : ℝ
  pGain : ℝ
  rowGain : ℝ
  profile : ℝ
  profileRow : ℝ
  outgoing : ℝ
  outgoingRow : ℝ
  pieces : ℕ
  response : Pair → Fin pieces → ℝ
  localMoment : ℝ
  receiver : ℝ
  travel : ℝ

namespace Stage
variable (s : Stage K)

def B (i : Qubit) := ‖s.excited i‖^2 + ‖s.idle i‖^2
def inputScale (d : ℝ) := epsilon d (s.B 0 + s.B 1)
def control (d : ℝ) := spread d s.qGain s.pGain s.rowGain
def kick (d : ℝ) (i : Qubit) :=
  s.inputScale d ^ 2 * (3/2*‖s.excited i‖^2 + 1/2*‖s.idle i‖^2)
def writer (d : ℝ) := Real.sqrt (s.kick d 0) + Real.sqrt (s.kick d 1)

omit [NormedSpace ℝ K] in
theorem kick_nn (d : ℝ) (i : Qubit) : 0 ≤ s.kick d i := by
  unfold kick; positivity

omit [NormedSpace ℝ K] in
theorem kick_le (d : ℝ) (i : Qubit) : s.kick d i ≤ 3/2*s.inputScale d^2*s.B i :=
  conditional (sq_nonneg _) (sq_nonneg _) rfl rfl

omit [NormedSpace ℝ K] in
theorem translated_cost (hd : 0 < d) : s.writer d ≤ d := by
  refine (two_errors (s.kick_nn d 0) (s.kick_nn d 1)).trans ?_
  apply le_trans _ (write_cost hd (s.B 0 + s.B 1)).1
  apply Real.sqrt_le_sqrt
  change _ ≤ 3*s.inputScale d^2*(s.B 0+s.B 1)
  linarith [s.kick_le d 0,s.kick_le d 1]

/-- These are Heisenberg row errors on full purifications. They
are distinct from the state estimates in the next comparison. -/
structure Rows (d : ℝ) : Prop where
  number : ∀ i j, ‖s.u (i,j)‖^2 = (s.ρ.matrix i i).re + 1/2
  write : ‖s.translated-s.u‖ ≤ Real.sqrt (s.inputScale d ^ 2 * (s.B 0 + s.B 1))
  probes : ‖s.localWrite-s.translated‖ ≤ Real.sqrt (s.control d * s.rowGain)
  tune : ‖s.implemented-s.localWrite‖ ≤ precision d s.profile s.profileRow * s.profileRow
  shell : ‖s.entering-s.implemented‖ ≤ precision d s.outgoing s.outgoingRow * s.outgoingRow

theorem entering_cost (hd : 0 < d) (hu : d ≤ 1/32) (h : s.Rows d) :
    Real.sqrt (noise d s.localMoment s.response (fun i => s.entering i)) ≤ d := by
  have he := compare_rows _ _ _ _ _ (rms s.u s.ρ h.number) h.write h.probes h.tune h.shell
  apply receive hd
  exact safe hu _ _ _ _ _ (nonneg _) he
    (write_cost hd _).2 (writer_fan hd s.qGain s.pGain s.rowGain).2.2
    (precise hd s.profile s.profileRow).2.2 (precise hd s.outgoing s.outgoingRow).2.2

end Stage

#print axioms Stage.kick_nn
#print axioms Stage.kick_le
#print axioms Stage.translated_cost
#print axioms Stage.entering_cost
end SixBirdsBH.Closure.Smoothness.HeldDiary
