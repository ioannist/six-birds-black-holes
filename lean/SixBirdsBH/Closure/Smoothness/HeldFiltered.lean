import SixBirdsBH.Closure.Smoothness.HeldStage
import SixBirdsBH.Closure.Smoothness.HeldOscillator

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
namespace Stage
variable (s : Stage K) (e : Sectors.Occ Unit → H)

/-- Actual filtered code blocks can have off-diagonal entries.
The complementary occupation is never replaced by a vacuum. -/
def filteredBlock (i : Qubit) (off : Qubit → ℂ) : Mat Qubit :=
  fun a b => if a=b then (if a=i then ((‖s.excited i‖^2:ℝ):ℂ) else ((‖s.idle i‖^2:ℝ):ℂ))
    else off a

def force (d : ℝ) (i : Qubit) (off : Qubit → ℂ) :=
  s.inputScale d ^ 2 * Sectors.moment e i 1 (s.filteredBlock i off)

omit [NormedSpace ℝ K] in
theorem force_eq (he : Orthonormal ℂ e) (d : ℝ) (i : Qubit) (off : Qubit → ℂ) :
    s.force e d i off = s.kick d i := by
  rw [force,Sectors.weighted he,kick]
  fin_cases i <;>
    norm_num [-Complex.ofReal_pow,filteredBlock,Matrix.trace,Matrix.diag_apply,Fin.sum_univ_two] <;> first | left; ring | ring

def cost (d : ℝ) (off : Pair → ℂ) :=
  ∑ i : Qubit, Real.sqrt (s.force e d i (fun j => off (i,j)))

omit [NormedSpace ℝ K] in
theorem met (he : Orthonormal ℂ e) (hd : 0 < d) (off : Pair → ℂ) :
    s.cost e d off ≤ d := by
  rw [cost,Fin.sum_univ_two,s.force_eq e he,s.force_eq e he]
  exact s.translated_cost hd

structure Fields (d : ℝ) : Prop where
  number : ∀ i j, ‖s.u (i,j)‖^2 = Sectors.moment e i j s.ρ.matrix
  write : ‖s.translated-s.u‖ ≤ Real.sqrt (s.inputScale d ^ 2 * (s.B 0 + s.B 1))
  probes : ‖s.localWrite-s.translated‖ ≤ Real.sqrt (s.control d * s.rowGain)
  tune : ‖s.implemented-s.localWrite‖ ≤ precision d s.profile s.profileRow * s.profileRow
  shell : ‖s.entering-s.implemented‖ ≤ precision d s.outgoing s.outgoingRow * s.outgoingRow

omit [NormedSpace ℝ K] in
theorem on_code (he : Orthonormal ℂ e) (h : s.Fields e d) : s.Rows d :=
  ⟨fun i j => (h.number i j).trans (Sectors.ordinary he _ _ _),h.write,h.probes,h.tune,h.shell⟩

end Stage

#print axioms Stage.force_eq
#print axioms Stage.met
#print axioms Stage.on_code
end SixBirdsBH.Closure.Smoothness.HeldDiary
