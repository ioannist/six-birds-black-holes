import SixBirdsBH.Replica.Gravitational.TimedCumulative

noncomputable section
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology
namespace SixBirdsBH.Replica.Gravitational.TimedDrops
set_option maxHeartbeats 1300000

namespace Run

variable (A : Run)

/-- All original path restrictions used below hold on one event. -/
structure Live (w : World) : Prop where
  start : w.1 0 = A.U
  heights : ∀ i, w.1 i ∈ Icc 0 A.U
  dec : Antitone w.1
  waits : StrictMono (emissionTrialArrival w.2)
  unbounded : Tendsto (emissionTrialArrival w.2) atTop atTop
  mm : ∀ i, A.m i w ∈ Icc 0 1
  price : ∀ i, A.rate * A.m i w = if A.q ≤ w.1 i / A.U then
    A.scale * rescaledDropMoment A.g A.Φ A.Ω A.U (w.1 i / A.U) 1 else 0

theorem live : ∀ᵐ w ∂A.law, A.Live w := by
  have he : A.law.map Prod.snd = A.ν :=
    (emission_path_law_marginals A.g A.Φ A.Ω A.U A.hg A.hΩ).2
  have hn := emission_trial_arrival_no_explosion A.rate_pos
  change ∀ᵐ g ∂A.ν, _ at hn
  rw [← he] at hn
  have hu : ∀ᵐ w ∂A.law, ∀ i, A.m i w ∈ Icc 0 1 :=
    ae_all_iff.2 (fun i => A.pull (A.means i).2)
  have hc : ∀ᵐ w ∂A.law, ∀ i, A.rate * A.m i w = if A.q ≤ w.1 i / A.U then
      A.scale * rescaledDropMoment A.g A.Φ A.Ω A.U (w.1 i / A.U) 1 else 0 :=
    ae_all_iff.2 (fun i => A.pull (A.first i))
  filter_upwards [A.pull (emission_trial_history_initial A.g A.Φ A.Ω A.U A.hg A.hΩ),
    A.pull (emission_trial_history_decreases (Φ := A.Φ) A.hg A.hΩ A.hU.le),
    ae_of_ae_map measurable_snd.aemeasurable hn,hu,hc] with w h0 hb hg h1 h2
  exact ⟨h0,hb.1,hb.2,hg.1,hg.2,h1,h2⟩

variable {A} {w : World}

theorem Live.pos (h : A.Live w) (i : ℕ) : 0 < w.2 i := by
  have ht := h.waits (Nat.lt_succ_self i)
  rwa [emission_trial_arrival_succ,lt_add_iff_pos_right] at ht

theorem Live.clock (h : A.Live w) (i : ℕ) : time i w = emissionTrialArrival w.2 i := by
  unfold time emissionTrialArrival
  exact Finset.sum_congr rfl fun j _ => max_eq_left (h.pos j).le

theorem Live.diverges (h : A.Live w) : Tendsto (fun i => time i w) atTop atTop :=
  h.unbounded.congr (fun i => (h.clock i).symm)

theorem Live.height (h : A.Live w) (i : ℕ) : w.1 i / A.U ∈ Icc 0 1 :=
  ⟨div_nonneg (h.heights i).1 A.hU.le,(div_le_one A.hU).2 (h.heights i).2⟩

theorem Live.weight (h : A.Live w) (i : ℕ) (t : ℝ) :
    0 ≤ J i t w*A.D i w ∧ J i t w*A.D i w ≤ w.1 i / A.U - w.1 (i+1) / A.U := by
  have he := (bounds i t w).1
  simp only [D,drop,emissionStoppedDrop,← sub_div]
  have hp := div_nonneg (sub_nonneg.2 (h.dec (Nat.le_succ i))) A.hU.le
  split
  · exact ⟨mul_nonneg he.1 hp,mul_le_of_le_one_left hp he.2⟩
  · simpa using hp

theorem Live.amount (h : A.Live w) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    |A.upto n t w| ≤ 1 + A.rate*t := by
  have hr := A.rate_pos
  have he : (∑ i ∈ Finset.range n, A.rate*A.m i w*W i t w) ≤ A.rate*t := by
    calc
      _ ≤ ∑ i ∈ Finset.range n, A.rate*W i t w := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hr.le (h.mm i).2) (bounds i t w).2.1
      _ ≤ _ := by
        rw [← Finset.mul_sum,ticks n ht]
        exact mul_le_mul_of_nonneg_left (min_le_left _ _) hr.le
  have hb : (∑ i ∈ Finset.range n, J i t w*A.D i w) ≤ 1 := by
    calc
      _ ≤ ∑ i ∈ Finset.range n, (w.1 i / A.U - w.1 (i+1) / A.U) :=
        Finset.sum_le_sum fun i _ => (h.weight i t).2
      _ ≤ _ := by
        rw [Finset.sum_range_sub' (fun i => w.1 i / A.U)]
        exact (sub_le_self _ (h.height n).1).trans (h.height 0).2
  have hm : 0 ≤ ∑ i ∈ Finset.range n, A.rate*A.m i w*W i t w :=
    Finset.sum_nonneg fun i _ =>
      mul_nonneg (mul_nonneg hr.le (h.mm i).1) (bounds i t w).2.1
  have hd : 0 ≤ ∑ i ∈ Finset.range n, J i t w*A.D i w :=
    Finset.sum_nonneg fun i _ => (h.weight i t).1
  unfold upto piece
  rw [Finset.sum_sub_distrib,abs_le]
  constructor <;> linarith

end Run

#print axioms Run.live
#print axioms Run.Live.pos
#print axioms Run.Live.clock
#print axioms Run.Live.diverges
#print axioms Run.Live.height
#print axioms Run.Live.weight
#print axioms Run.Live.amount
end SixBirdsBH.Replica.Gravitational.TimedDrops
