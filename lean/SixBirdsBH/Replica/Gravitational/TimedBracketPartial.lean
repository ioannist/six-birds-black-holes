import SixBirdsBH.Replica.Gravitational.TimedBracketIncrement

noncomputable section
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology
namespace SixBirdsBH.Replica.Gravitational.TimedDrops
set_option maxHeartbeats 1300000

namespace Run

variable (A : Run)

theorem change_increment (i : ℕ) {s t : ℝ} (hst : s ≤ t) (S : Set World)
    (hs : MeasurableSet[sight s] S) :
    (∫ w in S, A.changeSq i t w ∂A.law) = ∫ w in S, A.changeSq i s w ∂A.law := by
  obtain ⟨E,he,hE⟩ := hs.2 i
  have hm := sight.le s _ hs
  have hm' := known_le i _ he
  let H := E.indicator (fun _ => (1:ℝ))
  have hh : Measurable[known i] H := measurable_const.indicator he
  have hb : Test A.law H := Test.indicator A.law hm'
  rw [← sub_eq_zero,← integral_sub (A.change_test i t).integrable.integrableOn
    (A.change_test i s).integrable.integrableOn,← integral_indicator hm]
  calc
    _ = ∫ w, H w*A.changeSq i t w-H w*A.changeSq i s w ∂A.law := by
      apply integral_congr_ae
      filter_upwards with w
      rcases lt_or_ge s (time (i+1) w) with h|h
      · by_cases hw : w ∈ S
        · simp [H,hw,(hE w h).1 hw]
        · simp [H,hw,mt (hE w h).2 hw]
      · have ha : A.changeSq i t w = A.changeSq i s w := by
          have he : time i w ≤ s := (time_mono w (Nat.le_succ i)).trans h
          rw [changeSq,changeSq,A.settled he,A.settled (he.trans hst)]
          simp [charge,piece,(past i h).1,(past i h).2,(past i (h.trans hst)).1,(past i (h.trans hst)).2]
        by_cases hw : w ∈ S <;> simp [ha,hw]
    _ = 0 := by
      rw [integral_sub (hb.mul (A.change_test i t)).integrable
        (hb.mul (A.change_test i s)).integrable,A.change_fair i t hh hb,A.change_fair i s hh hb,sub_self]

def cum (n : ℕ) (t : ℝ) (w : World) := ∑ i ∈ Finset.range n, A.charge i t w

theorem changed (n : ℕ) (t : ℝ) (w : World) :
    (A.upto n t w)^2 - A.cum n t w = ∑ i ∈ Finset.range n, A.changeSq i t w := by
  induction n with
  | zero => simp [upto,cum]
  | succ n ih =>
    rw [Finset.sum_range_succ,← ih,upto_succ,changeSq,cum,cum,Finset.sum_range_succ]
    ring

theorem change_through (n : ℕ) {s t : ℝ} (hst : s ≤ t) (S : Set World)
    (hs : MeasurableSet[sight s] S) :
    (∫ w in S, (A.upto n t w)^2 - A.cum n t w ∂A.law) =
      ∫ w in S, (A.upto n s w)^2 - A.cum n s w ∂A.law := by
  simp_rw [changed]
  rw [integral_finset_sum _ (fun i _ => (A.change_test i t).integrable.integrableOn),
    integral_finset_sum _ (fun i _ => (A.change_test i s).integrable.integrableOn)]
  exact Finset.sum_congr rfl fun i _ => A.change_increment i hst S hs

theorem charge_seen (i : ℕ) (t : ℝ) : Measurable[known (i+1)] (A.charge i t) := by
  have hx := (gap_at (Nat.lt_succ_self i)).comp (gaps (i+1))
  have hl := (left_meas i t).mono (known_mono (Nat.le_succ i)) le_rfl
  have hw : Measurable[known (i+1)] (W i t) := hl.min (hx.max measurable_const)
  exact (measurable_const.mul ((A.v_seen i).mono (known_mono (Nat.le_succ i)) le_rfl)).mul hw

theorem charge_visible (i : ℕ) (t : ℝ) : Measurable[sight t] (A.charge i t) := by
  refine visible (A.charge_test i t).1 (fun j => ?_)
  rcases lt_trichotomy i j with h|rfl|h
  · exact ⟨_,(A.charge_seen i t).mono (known_mono h) le_rfl,fun _ _ => rfl⟩
  · refine ⟨fun w => A.rate * A.v i w * left i t w,
      (measurable_const.mul (A.v_seen i)).mul (left_meas i t),?_⟩
    intro w hw
    simp [charge,(before i hw).2]
  · refine ⟨fun _ => 0,measurable_const,fun w hw => ?_⟩
    simp [charge,(empty i (hw.le.trans (time_mono w h))).2]

theorem cum_visible (n : ℕ) (t : ℝ) : Measurable[sight t] (A.cum n t) :=
  Finset.measurable_fun_sum _ (fun i _ => A.charge_visible i t)

def Q (t : ℝ) (w : World) := limsup (fun n => A.cum n t w) atTop

theorem Q_seen (t : ℝ) : Measurable[sight t] (A.Q t) := by
  letI : MeasurableSpace World := sight t
  exact Measurable.limsup (f := fun n => A.cum n t) (fun n => A.cum_visible n t)

theorem Q_fixed {w : World} {n : ℕ} {t : ℝ} (ht : t ≤ time n w) :
    A.Q t w = A.cum n t w := by
  have he : ∀ᶠ k in atTop, A.cum k t w = A.cum n t w := by
    filter_upwards [eventually_ge_atTop n] with k hk
    symm
    apply Finset.sum_subset (Finset.range_mono hk)
    intro i _ hi
    have hg : n ≤ i := le_of_not_gt fun e => hi (Finset.mem_range.2 e)
    rw [charge,(empty i (ht.trans (time_mono w hg))).2,mul_zero]
  exact (tendsto_const_nhds.congr' (he.mono fun _ e => e.symm)).limsup_eq

end Run

#print axioms Run.change_increment
#print axioms Run.changed
#print axioms Run.change_through
#print axioms Run.charge_seen
#print axioms Run.charge_visible
#print axioms Run.cum_visible
#print axioms Run.Q_seen
#print axioms Run.Q_fixed
end SixBirdsBH.Replica.Gravitational.TimedDrops
