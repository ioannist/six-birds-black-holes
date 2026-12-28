import SixBirdsBH.Singularity.FormationFilled
import SixBirdsBH.Singularity.FormationShapeJet

noncomputable section
namespace SixBirdsBH.Singularity.Formation
open scoped NNReal Topology
open Filter Set
set_option maxHeartbeats 1300000

namespace Plant
namespace Source
open MeasureTheory
namespace Mean
variable {f : FrontData} {μ w a t r d c K l η : ℝ} {e : Held f μ} {u : ℝ → ℝ}
variable (m : Mean e a d u η)
def hold (e : Held f μ) (a d t x : ℝ) :=
  e.remain t*(μ*f.s.mass x-(e.plant a).removed d)
def weight (e : Held f μ) (a d t : ℝ) :=
  1+(1-e.remain t)*((e.plant a).stock-(e.plant a).removed d)
theorem core_size (f : FrontData) : ∀ᶠ a in 𝓝[>] (0:ℝ), 3*f.s.L*a ≤ 1 := by
  have hp : 0 < 3*f.s.L := by linarith [f.s.large]
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (div_pos zero_lt_one hp))] with a ha
  exact (mul_comm _ _).le.trans ((lt_div_iff₀ hp).mp ha).le

include m
theorem true_mass (hs : 3*f.s.L*a ≤ 1) (ht : dist t (f.S+8) ≤ 2*η) (hr : r ∈ window) :
    ∀ᶠ x in 𝓝 r, (e.plant a).M d t x =
      (e.plant a).removed d + hold e a d t x + weight e a d t * (e.plant a).Q x := by
  obtain ⟨w,h⟩ := m.admissible
  let s := (e.ground a h.width h.stock).controls h.radius h.safe
  filter_upwards [lt_mem_nhds (show (1:ℝ) < r by linarith [hr.1])] with x hx
  have he := s.constant (x/a) ((le_div_iff₀ h.radius).mpr (hs.trans hx.le))
  change (e.plant a).P (x/(e.plant a).a) = _ at he
  rw [M,core,he,Plant.regular,s.beyond _ hx.le,show (e.plant a).incoming t = 1 from m.settled ht]
  unfold hold weight removed
  change _ + (e.remain t*(μ*f.s.mass x-_ * 1) +
    (1+(1-e.remain t)*_)*_) = _
  ring

theorem full_slope (hs : 3*f.s.L*a ≤ 1) (ht : dist t (f.S+8) ≤ 2*η) (hr : r ∈ window) :
    ∃ z, 1/16 < z ∧ HasDerivAt (fun x => (e.plant a).C d (t,x)/x) z r := by
  obtain ⟨w,h⟩ := m.admissible
  let s := (e.ground a h.width h.stock).controls h.radius h.safe
  obtain ⟨he,hq,hn⟩ := s.paid h.radius h.trial (s.window_in hr)
  rw [s.beyond r (by linarith [hr.1]),mul_one] at hn
  have hx : 0 ≤ (e.plant a).removed d+hold e a d t r :=
    add_nonneg he (mul_nonneg (e.interval t).1 hn)
  have hw : 1 ≤ weight e a d t :=
    le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr (e.interval t).2) (sub_nonneg.mpr hq))
  have hd : HasDerivAt (hold e a d t) (e.remain t*(μ*(r^2*f.s.shape r))) r :=
    ((((f.s.dm r).const_mul μ).sub_const _).const_mul _)
  have hb : e.remain t*(μ*(r^2*f.s.shape r)) ≤ 1/1000 := by
    rw [← mul_assoc]
    have hm := mul_le_of_le_one_left h.stock.1.le (e.interval t).2
    exact (mul_le_of_le_one_right (mul_nonneg (e.interval t).1 h.stock.1.le)
      (f.s.diluted r)).trans (hm.trans h.stock.2.1)
  obtain ⟨z,hz,hz'⟩ := cap_at (blend (p:=e.plant a) rfl) hr hd hx hb hw
  refine ⟨z,hz,hz'.congr_of_eventuallyEq ?_⟩
  filter_upwards [m.true_mass hs ht hr] with x hx'
  simp only [C,hx']
end Mean

end Source
end Plant

#print axioms Plant.Source.Mean.core_size
#print axioms Plant.Source.Mean.true_mass
#print axioms Plant.Source.Mean.full_slope
end SixBirdsBH.Singularity.Formation
