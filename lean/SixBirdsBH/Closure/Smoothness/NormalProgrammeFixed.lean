import SixBirdsBH.Closure.Smoothness.NormalProgrammeLaw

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

namespace Guarded
open HeldDiary
variable {L : Type} [NormedAddCommGroup L] [NormedSpace ℝ L]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {A : Type*} [Norm A] {X Y : A → ℝ}

/-- The two vectors in a bank template witness ceilings for each
filtered second moment. Only the logical density and the measured
purified rows change when the input changes. -/
def observe (s : Stage L) (ρ : Density Qubit) (u v w y z : Quad L) :=
  {s with ρ := ρ, u := u, translated := v, localWrite := w, implemented := y, entering := z}

def settings (s : Stage L) (d : ℝ) :=
  (s.inputScale d, s.control d, precision d s.profile s.profileRow,
    precision d s.outgoing s.outgoingRow, pointer d, fan d (strength s.response) s.localMoment,
    HeldDiary.dial d s.receiver, HeldDiary.dial d s.travel)

omit [NormedSpace ℝ L] in
theorem unchanged (s : Stage L) (ρ : Density Qubit) (u v w y z : Quad L) (d : ℝ) :
    settings (observe s ρ u v w y z) d = settings s d := rfl

omit [NormedSpace ℝ L] in
theorem ceiling (s : Stage L) (a b : Qubit → L)
    (ha : ∀ i, ‖a i‖ ≤ ‖s.excited i‖) (hb : ∀ i, ‖b i‖ ≤ ‖s.idle i‖)
    {e : Sectors.Occ Unit → H} (he : Orthonormal ℂ e) (off : HeldDiary.Pair → ℂ) :
    (∑ i, Real.sqrt (s.inputScale d ^ 2 *
      (3/2*‖a i‖^2 + 1/2*‖b i‖^2))) ≤ s.cost e d off := by
  apply Finset.sum_le_sum
  intro i _
  rw [Stage.force_eq _ _ he,Stage.kick]
  gcongr
  · exact ha i
  · exact hb i

def enlarge {d e : ℝ} (v : Variation H X Y d) (h : d ≤ e) :
    Variation H X Y e := {v with gap := v.gap.trans h}

/- The actual filtered vectors need only be bounded by the chosen
common ceilings. Do not equate any two input covariances. -/
omit [NormedSpace ℝ L] in
theorem translate (s : Stage L) (a b : Qubit → L)
    (ha : ∀ i, ‖a i‖ ≤ ‖s.excited i‖) (hb : ∀ i, ‖b i‖ ≤ ‖s.idle i‖)
    {e : Sectors.Occ Unit → H} (he : Orthonormal ℂ e) (off : HeldDiary.Pair → ℂ)
    (v : Variation H X Y (∑ i, Real.sqrt (s.inputScale d ^ 2 *
      (3/2*‖a i‖^2 + 1/2*‖b i‖^2)))) :
    Nonempty (Variation H X Y (s.cost e d off)) :=
  ⟨enlarge v (ceiling s a b ha hb he off)⟩
end Guarded

#print axioms Guarded.unchanged
#print axioms Guarded.ceiling
#print axioms Guarded.translate
end SixBirdsBH.Closure.Smoothness.NormalProgramme
