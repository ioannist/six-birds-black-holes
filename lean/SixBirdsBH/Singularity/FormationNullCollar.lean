import SixBirdsBH.Singularity.FormationMeanBounds
import SixBirdsBH.Singularity.FormationMeanSigns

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
include m
theorem cone (ht : dist t (f.S+8) ≤ 2*η) (hr : r ∈ window) :
    1/2 ≤ e.B (t,r) ∧ (e.plant a).G d t r ∈ Icc (0:ℝ) (1/2) := by
  obtain ⟨w,h⟩ := m.admissible
  let g := e.ground a h.width h.stock
  let b : Blend (e.plant a) := blend rfl
  let s := g.controls h.radius h.safe
  obtain ⟨U,hu⟩ := stock_stable f.s μ
  obtain ⟨V,hv⟩ := stable (u:=two) two_diff
  let j := e.family a h.stock hu hv
  have hz : t ∈ Icc (f.S-4) (f.S+9) := by
    rw [Real.dist_eq,abs_le] at ht
    constructor <;> linarith [ht.1,ht.2,m.small]
  have hh := collar s b j (g.front b j) h.radius h.trial hz hr
  have hp := e.paid h.stock hz (e.tube (s.window_in hr))
  exact ⟨le_trans (by norm_num [low] : (1:ℝ)/2 ≤ low) hp.1,hh.2.le,h.upper hz (s.window_in hr)⟩

end Mean

def price (f : FrontData) (C : ℝ) := 8*budget f C+4

theorem price_pos {f : FrontData} {C : ℝ} (hb : CutoffBounds C) :
    0 < price f C := by unfold price; linarith [budget_pos (f:=f) hb]

theorem outward_bill {g z l B R V L : ℝ} (hg : g ∈ Icc (0:ℝ) (1/2))
    (hB : 1/2 ≤ B) (hz : z ∈ Ioc (0:ℝ) 1) (hl : l ∈ Ioc (0:ℝ) 1)
    (hL : 0 < L) (hr : |R| ≤ 2*L*z) (hv : |V| ≤ 2*(L/l+1)) :
    |(V+g*R)/B| ≤ (8*L+4)/l := by
  have hp := hl.1
  have hh : 0 < B := by linarith
  have hv' : |V| * l ≤ 2*(L+l) := by
    have h := mul_le_mul_of_nonneg_right hv hp.le
    rw [mul_assoc,add_mul,div_mul_cancel₀ _ hp.ne',one_mul] at h
    exact h
  have hw : |R| ≤ 2*L := hr.trans (mul_le_of_le_one_right (by positivity) hz.2)
  have he : |g*R| ≤ 2*L := by
    rw [abs_mul,abs_of_nonneg hg.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith [hg.2])).trans hw
  have hy : |g*R| * l ≤ 2*L :=
    (mul_le_of_le_one_right (abs_nonneg _) hl.2).trans he
  rw [abs_div,abs_of_pos hh,div_le_div_iff₀ hh hp]
  linarith only [mul_le_mul_of_nonneg_right (abs_add_le V (g*R)) hp.le,hv',hy,hl.2,
    mul_le_mul_of_nonneg_left hB (show 0 ≤ 8*L+4 by positivity)]

end Source
end Plant

#print axioms Plant.Source.Mean.cone
#print axioms Plant.Source.price_pos
#print axioms Plant.Source.outward_bill
end SixBirdsBH.Singularity.Formation
