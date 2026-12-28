import SixBirdsBH.Replica.Gravitational.TimedUnstoppedEstimate

noncomputable section
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology
namespace SixBirdsBH.Replica.Gravitational.TimedDrops
set_option maxHeartbeats 1300000

namespace Run

variable (A : Run)

def scaled : Filtration ℝ (inferInstance : MeasurableSpace World) where
  seq s := sight (s/A.scale)
  mono' := fun _ _ h => sight.mono (div_le_div_of_nonneg_right h A.scale_pos.le)
  le' _ := sight.le _

def adjusted (s : ℝ) (w : World) := A.M (s/A.scale) w

theorem adjusted_fair : Martingale A.adjusted A.scaled A.law :=
  ⟨fun s => A.martingale.1 (s/A.scale), fun _ _ h =>
    A.martingale.2 _ _ (div_le_div_of_nonneg_right h A.scale_pos.le)⟩

theorem adjusted_square (s : ℝ) : Integrable (fun w => (A.adjusted s w)^2) A.law :=
  (A.finite (s/A.scale)).sq.integrable

theorem adjusted_price {T : ℝ} (hT : 0 ≤ T) :
    (∫ w, (worst A.adjusted T w)^2 ∂A.law) ≤ 4*V*T/A.U := by
  have he : worst A.adjusted T = worst A.M (T/A.scale) := by
    funext w
    unfold worst
    congr 1
    ext z
    constructor
    · rintro ⟨s,hs,rfl⟩
      exact ⟨s/A.scale,⟨div_nonneg hs.1 A.scale_pos.le,
        div_le_div_of_nonneg_right hs.2 A.scale_pos.le⟩,rfl⟩
    · rintro ⟨t,ht,rfl⟩
      refine ⟨t*A.scale,⟨mul_nonneg ht.1 A.scale_pos.le,
        (le_div_iff₀ A.scale_pos).1 ht.2⟩,?_⟩
      simp only [adjusted,mul_div_cancel_right₀ _ A.scale_pos.ne']
  rw [he]
  exact A.noise hT

def driftSum (s : ℝ) (w : World) :=
  ∑ i ∈ Finset.range (A.current s w+1), (if A.q ≤ A.x i w then
    rescaledDropMoment A.g A.Φ A.Ω A.U (A.x i w) 1 else 0) *
    (A.scale*W i (s/A.scale) w)

variable {A} {w : World} {s : ℝ}

theorem Live.telescope (h : A.Live w) {n : ℕ} (hi : ∀ i < n, A.q ≤ A.x i w) :
    (∑ i ∈ Finset.range n, A.D i w) = 1-A.x n w := by
  have h0 : A.x 0 w = 1 := by rw [x,h.start,div_self A.hU.ne']
  rw [← h0, ← Finset.sum_range_sub' (fun i => A.x i w)]
  apply Finset.sum_congr rfl
  intro i hj
  have hq := hi i (Finset.mem_range.1 hj)
  unfold x at hq
  rw [D,drop,emissionStoppedDrop,if_pos hq,x,x,sub_div]

theorem Live.loss (h : A.Live w) (hs : 0 ≤ s) :
    (∑ i ∈ Finset.range (A.current s w), A.D i w) =
      1-emissionHeightAt A.g A.U w (A.clamp s w) := by
  classical
  by_cases he : w ∈ A.exitBy s
  · have hn : A.index w ≤ A.current s w := by
      by_contra! hlt
      exact (not_le_of_gt (h.timed hs).2) ((time_mono w hlt).trans
        ((le_div_iff₀' A.scale_pos).2 he.2))
    rw [clamp,if_pos he,A.normalized,h.at_stamp,← h.telescope (A.prior (w := w))]
    symm
    apply Finset.sum_subset (Finset.range_mono hn)
    intro i _ hi
    have hg : A.index w ≤ i := le_of_not_gt fun e => hi (Finset.mem_range.2 e)
    have hlt : w.1 i/A.U < A.q :=
      lt_of_le_of_lt (div_le_div_of_nonneg_right (h.dec hg) A.hU.le) (A.below he.1)
    rw [D,drop,emissionStoppedDrop,if_neg hlt.not_ge]
  · rw [clamp,if_neg he,A.normalized]
    exact h.telescope fun i hi => h.still hs he i hi.le

/-- The compensator is the integral of the pre-jump drift. Each elapsed W,
including the unfinished gap, is measured in scaled time by multiplying by scale. -/
theorem Live.compensated (h : A.Live w) (hs : 0 ≤ s) :
    A.adjusted s w = emissionHeightAt A.g A.U w (A.clamp s w) - 1 + A.driftSum s w := by
  have ht := h.timed hs
  have hj : (∑ i ∈ Finset.range (A.current s w+1), J i (s/A.scale) w * A.D i w) =
      1-emissionHeightAt A.g A.U w (A.clamp s w) := by
    rw [Finset.sum_range_succ,(before _ ht.2).1,zero_mul,add_zero,← h.loss hs]
    apply Finset.sum_congr rfl
    intro i hi
    have hl : time (i+1) w ≤ s/A.scale := (time_mono w (Finset.mem_range.1 hi)).trans ht.1
    rw [(past i hl).1,if_pos (h.pos i),one_mul]
  rw [adjusted,A.ends ht.2.le,upto]
  simp only [piece,Finset.sum_sub_distrib,hj]
  have hm : (∑ i ∈ Finset.range (A.current s w+1), A.rate*A.m i w*W i (s/A.scale) w) =
      A.driftSum s w := by
    apply Finset.sum_congr rfl
    intro i _
    rw [h.price,x]
    split <;> ring
  rw [hm]
  ring

end Run

#print axioms Run.adjusted_fair
#print axioms Run.adjusted_square
#print axioms Run.adjusted_price
#print axioms Run.Live.telescope
#print axioms Run.Live.loss
#print axioms Run.Live.compensated
end SixBirdsBH.Replica.Gravitational.TimedDrops
