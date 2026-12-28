import SixBirdsBH.Replica.Gravitational.TimedTrialIncrement

noncomputable section
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology
namespace SixBirdsBH.Replica.Gravitational.TimedDrops
set_option maxHeartbeats 1300000

/-- Before trial i+1, an event observable by t can be decided on
the first i gaps and states through i, given survival to t. -/
def observed (t : ℝ) : MeasurableSpace World where
  MeasurableSet' S := MeasurableSet S ∧ ∀ i, ∃ E, MeasurableSet[known i] E ∧
    ∀ w, t < time (i+1) w → (w ∈ S ↔ w ∈ E)
  measurableSet_empty := ⟨MeasurableSet.empty,fun i => ⟨∅,(known i).measurableSet_empty,fun _ _ => Iff.rfl⟩⟩
  measurableSet_compl := by
    rintro S ⟨hs,hp⟩
    refine ⟨hs.compl,fun i => ?_⟩
    obtain ⟨E,he,h⟩ := hp i
    exact ⟨Eᶜ,he.compl,fun w hw => not_congr (h w hw)⟩
  measurableSet_iUnion := by
    intro f h
    refine ⟨MeasurableSet.iUnion (fun j => (h j).1),fun i => ?_⟩
    choose E he hE using fun j => (h j).2 i
    refine ⟨⋃ j, E j,MeasurableSet.iUnion he,fun w hw => ?_⟩
    simp only [mem_iUnion,hE _ w hw]

def sight : Filtration ℝ (inferInstance : MeasurableSpace World) where
  seq := observed
  mono' := by
    intro s t h S hs
    refine ⟨hs.1,fun i => ?_⟩
    obtain ⟨E,he,hE⟩ := hs.2 i
    exact ⟨E,he,fun w hw => hE w (h.trans_lt hw)⟩
  le' _ _ h := h.1

theorem visible {X : World → ℝ} {t : ℝ} (hm : Measurable X)
    (h : ∀ i, ∃ Y : World → ℝ, Measurable[known i] Y ∧
      ∀ w, t < time (i+1) w → X w = Y w) : Measurable[sight t] X := by
  intro S hs
  refine ⟨hm hs,fun i => ?_⟩
  obtain ⟨Y,hy,hE⟩ := h i
  exact ⟨Y ⁻¹' S,hy hs,fun w hw => by simp only [mem_preimage,hE w hw]⟩

theorem before (i : ℕ) {w : World} {t : ℝ} (h : t < time (i+1) w) :
    J i t w = 0 ∧ W i t w = left i t w := by
  rw [time_succ] at h
  have hp := sub_lt_iff_lt_add'.2 h
  refine ⟨?_,min_eq_left (max_le hp.le (le_max_right _ _))⟩
  unfold J arrived left
  split
  · rename_i h'
    have hh := max_eq_left h'.1.le
    rw [hh] at hp
    exact (not_le_of_gt (max_lt hp h'.1) h'.2).elim
  · rfl

theorem empty (i : ℕ) {w : World} {t : ℝ} (h : t ≤ time i w) :
    J i t w = 0 ∧ W i t w = 0 := by
  have he : left i t w = 0 := max_eq_right (sub_nonpos.2 h)
  simp [J,W,he,arrived,elapsed]

theorem past (i : ℕ) {w : World} {t : ℝ} (h : time (i+1) w ≤ t) :
    J i t w = (if 0 < w.2 i then 1 else 0) ∧ W i t w = max (w.2 i) 0 := by
  rw [time_succ] at h
  have h1 : max (w.2 i) 0 ≤ left i t w :=
    le_trans (by linarith : max (w.2 i) 0 ≤ t - time i w) (le_max_left _ _)
  have he := (le_max_left _ _).trans h1
  simp [J,W,arrived,elapsed,he,min_eq_right h1]

namespace Run

variable (A : Run)

theorem piece_visible (i : ℕ) (t : ℝ) : Measurable[sight t] (A.piece i t) := by
  refine visible (A.piece_test i t).1 (fun j => ?_)
  rcases lt_trichotomy i j with h|rfl|h
  · exact ⟨_,(A.piece_seen i t).mono (known_mono h) le_rfl,fun _ _ => rfl⟩
  · refine ⟨fun w => A.rate * A.m i w * left i t w,(measurable_const.mul (A.m_seen i)).mul (left_meas i t),?_⟩
    intro w hw
    simp [piece,(before i hw).1,(before i hw).2]
  · refine ⟨fun _ => 0,measurable_const,fun w hw => ?_⟩
    have hh := empty i (hw.le.trans (time_mono w h))
    simp [piece,hh.1,hh.2]

theorem increment (i : ℕ) {s t : ℝ} (hst : s ≤ t) (S : Set World)
    (hs : MeasurableSet[sight s] S) :
    (∫ w in S, A.piece i t w ∂A.law) = ∫ w in S, A.piece i s w ∂A.law := by
  obtain ⟨E,he,hE⟩ := hs.2 i
  have hm := sight.le s _ hs
  have hm' := known_le i _ he
  let H := E.indicator (fun _ => (1:ℝ))
  have hh : Measurable[known i] H := measurable_const.indicator he
  have hb : Test A.law H := Test.indicator A.law hm'
  rw [← sub_eq_zero,← integral_sub (A.piece_test i t).integrable.integrableOn
    (A.piece_test i s).integrable.integrableOn,← integral_indicator hm]
  calc
    _ = ∫ w, H w*A.piece i t w-H w*A.piece i s w ∂A.law := by
      apply integral_congr_ae
      filter_upwards with w
      rcases lt_or_ge s (time (i+1) w) with h|h
      · by_cases hw : w ∈ S
        · simp [H,hw,(hE w h).1 hw]
        · simp [H,hw,mt (hE w h).2 hw]
      · have ha : A.piece i t w = A.piece i s w := by
          simp [piece,(past i h).1,(past i h).2,(past i (h.trans hst)).1,(past i (h.trans hst)).2]
        by_cases hw : w ∈ S <;> simp [ha,hw]
    _ = 0 := by
      rw [integral_sub (hb.mul (A.piece_test i t)).integrable
        (hb.mul (A.piece_test i s)).integrable,A.fair t hh hb,A.fair s hh hb,sub_self]

end Run

#print axioms visible
#print axioms before
#print axioms empty
#print axioms past
#print axioms Run.piece_visible
#print axioms Run.increment
end SixBirdsBH.Replica.Gravitational.TimedDrops
