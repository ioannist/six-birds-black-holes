import SixBirdsBH.Replica.Gravitational.HawkingTrialFluctuations
import SixBirdsBH.Replica.Gravitational.HawkingEmissionProcess

/-! The two pieces of history available before trial i are the
states through i and the gaps strictly before i. -/
noncomputable section
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology
namespace SixBirdsBH.Replica.Gravitational.TimedDrops
set_option maxHeartbeats 1300000

open MeasurableSpace
abbrev Stream := ℕ → ℝ
abbrev World := Stream × Stream

def clocks (i : ℕ) : MeasurableSpace Stream := Filtration.piFinset (Finset.range i)
def known (i : ℕ) : MeasurableSpace World :=
  (emissionPrefix i).comap Prod.fst ⊔ (clocks i).comap Prod.snd
def marked (i : ℕ) : MeasurableSpace World :=
  (emissionPrefix i).comap Prod.fst ⊔ (inferInstance : MeasurableSpace Stream).comap Prod.snd

variable {i j : ℕ}

theorem clocks_le (i : ℕ) : clocks i ≤ (inferInstance : MeasurableSpace Stream) :=
  Filtration.piFinset.le _

theorem known_mono (h : i ≤ j) : known i ≤ known j :=
  sup_le_sup (MeasurableSpace.comap_mono (emissionPrefix.mono h))
    (MeasurableSpace.comap_mono (Filtration.piFinset.mono (Finset.range_mono h)))

theorem more (i : ℕ) : known i ≤ marked i :=
  sup_le_sup le_rfl (MeasurableSpace.comap_mono (clocks_le i))

theorem marked_le (i : ℕ) : marked i ≤ (inferInstance : MeasurableSpace World) :=
  sup_le ((MeasurableSpace.comap_mono (emissionPrefix.le i)).trans measurable_fst.comap_le)
    measurable_snd.comap_le

theorem known_le (i : ℕ) : known i ≤ (inferInstance : MeasurableSpace World) := (more i).trans (marked_le i)

theorem states (i : ℕ) : Measurable[known i,emissionPrefix i] (Prod.fst : World → Stream) :=
  Measurable.of_comap_le le_sup_left

theorem gaps (i : ℕ) : Measurable[known i,clocks i] (Prod.snd : World → Stream) :=
  Measurable.of_comap_le le_sup_right

theorem all_gaps (i : ℕ) : Measurable[marked i] (Prod.snd : World → Stream) :=
  Measurable.of_comap_le le_sup_right

theorem putGap (i : ℕ) (g : Stream) :
    Measurable[emissionPrefix i,marked i] (fun p : Stream => (p,g)) := by
  rw [measurable_iff_comap_le,marked,MeasurableSpace.comap_sup]
  apply sup_le
  · rw [← measurable_iff_comap_le,measurable_comap_iff]
    exact measurable_id
  · rw [← measurable_iff_comap_le,measurable_comap_iff]
    exact measurable_const

theorem putState (i : ℕ) (p : Stream) :
    Measurable[clocks i,known i] (fun g : Stream => (p,g)) := by
  rw [measurable_iff_comap_le,known,MeasurableSpace.comap_sup]
  apply sup_le
  · rw [← measurable_iff_comap_le,measurable_comap_iff]
    exact measurable_const
  · rw [← measurable_iff_comap_le,measurable_comap_iff]
    exact measurable_id

theorem state_at (h : j ≤ i) : Measurable[emissionPrefix i] (fun p : Stream => p j) := by
  rw [emissionPrefix, Filtration.piLE_eq_comap_frestrictLe]
  let k : ↑(Finset.Iic i) := ⟨j,Finset.mem_Iic.2 h⟩
  exact (measurable_pi_apply (X := fun _ => ℝ) k).comp (comap_measurable (Preorder.frestrictLe (π := fun _ => ℝ) i))

theorem gap_at (h : j < i) : Measurable[clocks i] (fun g : Stream => g j) := by
  let k : ↑(Finset.range i) := ⟨j,Finset.mem_range.2 h⟩
  exact (measurable_pi_apply (X := fun _ => ℝ) k).comp (comap_measurable (fun g : Stream => fun j : ↑(Finset.range i) => g j))

def time (i : ℕ) (w : World) := ∑ j ∈ Finset.range i, max (w.2 j) 0
def left (i : ℕ) (t : ℝ) (w : World) := max (t - time i w) 0

theorem time_succ (i : ℕ) (w : World) : time (i+1) w = time i w + max (w.2 i) 0 :=
  Finset.sum_range_succ _ _

theorem time_nonneg (i : ℕ) (w : World) : 0 ≤ time i w :=
  Finset.sum_nonneg fun _ _ => le_max_right _ _

theorem time_mono (w : World) : Monotone (fun i => time i w) :=
  monotone_nat_of_le_succ (fun i => by rw [time_succ]; exact le_add_of_nonneg_right (le_max_right _ _))

theorem time_meas (i : ℕ) : Measurable[known i] (time i) := by
  apply Finset.measurable_fun_sum
  intro j hj
  exact ((gap_at (Finset.mem_range.1 hj)).comp (gaps i)).max measurable_const

theorem left_meas (i : ℕ) (t : ℝ) : Measurable[known i] (left i t) :=
  (measurable_const.sub (time_meas i)).max measurable_const

theorem left_le (i : ℕ) (t : ℝ) (w : World) : left i t w ≤ max t 0 :=
  max_le_max (sub_le_self _ (time_nonneg i w)) le_rfl

#print axioms clocks_le
#print axioms known_mono
#print axioms more
#print axioms marked_le
#print axioms known_le
#print axioms states
#print axioms gaps
#print axioms all_gaps
#print axioms putGap
#print axioms putState
#print axioms state_at
#print axioms gap_at
#print axioms time_succ
#print axioms time_nonneg
#print axioms time_mono
#print axioms time_meas
#print axioms left_meas
#print axioms left_le
end SixBirdsBH.Replica.Gravitational.TimedDrops
