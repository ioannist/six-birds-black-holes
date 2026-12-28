import SixBirdsBH.Singularity.FormationReady
import SixBirdsBH.Singularity.FormationAveraging

noncomputable section
namespace SixBirdsBH.Singularity.Formation
open scoped NNReal Topology
open Filter Set
set_option maxHeartbeats 1300000

namespace Plant
def allowance (l w D : ℝ) :=
  min (1/400) (min (1/(4*D)) ((l*w/8)/(4*(16*D+2))))

theorem allowance_pos {l w D : ℝ} (hl : 0 < l) (hw : 0 < w) (hd : 1 ≤ D) :
    0 < allowance l w D := by
  have hp := zero_lt_one.trans_le hd
  unfold allowance
  positivity

theorem onset {l S : ℝ} (hl : l ≤ 1) {I : ℝ → ℝ} (hi : ContinuousAt I S)
    (hz : I S = 0) : ∃ w > 0, w ≤ 8 ∧ l*w/8 ≤ 1 ∧ ∀ t ∈ Icc S (S+w), I t ≤ 1/2 := by
  have h : ∀ᶠ t in 𝓝 S, I t < 1/2 :=
    hi.eventually (gt_mem_nhds (show I S < 1/2 by rw [hz]; norm_num))
  obtain ⟨ε,hε,he⟩ := Metric.eventually_nhds_iff.mp h
  let w := min 8 (ε/2)
  have hw : 0 < w := lt_min (by norm_num) (half_pos hε)
  have hn : w ≤ 8 := min_le_left _ _
  refine ⟨w,hw,hn,by nlinarith,?_⟩
  intro t ht
  apply le_of_lt
  apply he
  rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr ht.1)]
  linarith [ht.2,show w ≤ ε/2 from min_le_right _ _]

structure Ground (p : Plant) where
  core : Core
  smooth : core.Smoothing
  identity : p.P = smooth.P
  total : p.total = smooth.total
  end_radius : p.L = 3*core.L
  low : 0 < p.l
  lapse : ∀ t ∈ p.calendar, ∀ r ∈ p.tube, p.B (t,r) ∈ Icc p.l p.b
  high : 1 ≤ (p.b:ℝ)
  cut : ∀ r ∈ p.tube, p.cut r ∈ Icc 0 1
  beyond : ∀ r ≥ 1, p.cut r = 1
  D : ℝ
  widen : 1 ≤ D
  stock : 0 < p.stock
  diffuse : ∀ r ∈ p.tube, 0 ≤ p.diffuse r ∧ p.diffuse r ≤ p.stock ∧
    p.diffuse r ≤ D*p.stock*r^3
  floor : ℝ
  ep : 0 < floor
  share : floor ≤ p.stock
  transfer : ∀ r ∈ p.tube, 0 < p.cut r → floor ≤ p.diffuse r
  w : ℝ
  hp : 0 < w
  end_time : w ≤ 8
  available : p.l*w/8 ≤ 1
  small : p.stock ≤ allowance p.l w D
  pre : ∀ t ∈ Icc p.first p.S, p.incoming t = 0 ∧ p.retained t = 1
  early : ∀ t ∈ Icc p.first p.S, ∀ r ∈ p.tube, 1-(p.l*w/8)/8 ≤ p.B (t,r)
  start : ∀ t ∈ Icc p.S (p.S+w), p.incoming t ≤ 1/2

namespace Ground
variable {p : Plant} (g : Ground p)

def front (b : Blend p) (f : Family p) : Front p := by
  have hh := g.widen
  have hw := g.hp
  have hl := g.low
  have hs := le_min_iff.mp g.small
  refine ⟨g.w,g.D,(p.l*g.w/8)/8,hw,by unfold mark; linarith [g.end_time],by linarith,
    g.stock,by positivity,g.available,le_rfl,(le_min_iff.mp hs.2).2,by linarith [hs.1],
    g.pre,g.early,?_,fun r hr => ⟨(g.diffuse _ hr).2.1,(b.limits hr.1).2.1⟩,?_⟩
  · intro r hr
    have hv := hr.1
    have hD := zero_lt_one.trans_le hh
    have ha := g.stock
    have ht : 0 ≤ g.D*p.stock*r := by positivity
    rcases le_total r 1 with hm | hm
    · have hq := pow_le_of_le_one hv hm (show (3:ℕ) ≠ 0 by decide)
      linarith only [ht,(g.diffuse _ hr).2.2,mul_le_mul_of_nonneg_left hq (mul_pos hD ha).le]
    · have hq := one_le_mul_of_one_le_of_one_le hh hm
      linarith only [ht,(g.diffuse _ hr).2.1,mul_le_mul_of_nonneg_left hq ha.le]
  · intro t ht
    have hu : t ∈ p.calendar := by
      unfold calendar first last
      exact ⟨by linarith [ht.1],by linarith [ht.2,g.end_time]⟩
    exact ⟨⟨(f.held _ hu).2.1,g.start _ ht⟩,(f.held _ hu).1⟩

end Ground
end Plant

#print axioms Plant.allowance_pos
#print axioms Plant.onset
#print axioms Plant.Ground.front
end SixBirdsBH.Singularity.Formation
