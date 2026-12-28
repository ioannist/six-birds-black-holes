import SixBirdsBH.Singularity.FormationZones
import SixBirdsBH.Singularity.MatchedHistoryRetardedAndForming

noncomputable section
namespace SixBirdsBH.Singularity.Formation
open scoped NNReal Topology
open Filter Set
set_option maxHeartbeats 1300000

namespace Plant
structure Front (p : Plant) where
  width : ℝ
  D : ℝ
  e : ℝ
  hp : 0 < width
  end_time : p.S+width ≤ p.mark
  dp : 0 < D
  stock : 0 < p.stock
  ep : 0 < e
  available : p.l * width / 8 ≤ 1
  lapseCap : e ≤ (p.l*width/8)/8
  stockCap : p.stock ≤ (p.l*width/8)/(4*(16*D+2))
  bulk : p.stock ≤ 1/16
  pre : ∀ t ∈ Icc p.first p.S, p.incoming t = 0 ∧ p.retained t = 1
  preLapse : ∀ t ∈ Icc p.first p.S, ∀ r ∈ p.tube, 1-e ≤ p.B (t,r)
  before : ∀ r ∈ p.tube, 2*p.diffuse r ≤ (2*D*p.stock*(1/2*4)^2)*r
  limit : ∀ r ∈ p.tube, p.diffuse r ≤ p.stock ∧ p.Q r ≤ 1
  small : ∀ t ∈ Icc p.S (p.S+width), p.incoming t ∈ Icc 0 (1/2) ∧ p.retained t ∈ Icc 0 1

namespace Front
variable {p : Plant} {c K t r : ℝ} (f : Front p)
include f

theorem pre_mass (ht : t ∈ Icc p.first p.S) : p.M 1 t r = p.diffuse r := by
  obtain ⟨h₁,h₂⟩ := f.pre t ht
  simp [M,core,regular,removed,h₁,h₂]

theorem half (ht : t ∈ Icc p.S (p.S+f.width)) (hr : r ∈ p.tube) :
    p.M 1 t r ≤ 9/16 := by
  obtain ⟨hx,hy⟩ := f.limit r hr
  obtain ⟨⟨ha,hb⟩,⟨hc,hd⟩⟩ := f.small _ ht
  have hh := mul_le_mul_of_nonneg_left hx hc
  have hm := mul_le_of_le_one_right
    (add_nonneg ha (mul_nonneg (sub_nonneg.mpr hd) f.stock.le)) hy
  simp only [M,regular,removed,core,sub_self,zero_mul,zero_div,zero_add,sub_zero]
  linarith only [hh,hm,hb,f.bulk]

theorem overshoots (s : Setting p c K) {u : ℝ → ℝ} (h : p.Track 1 u) :
    2*(1+p.stock) < u p.mark := by
  have pre : Icc p.first p.S ⊆ p.calendar := Icc_subset_Icc_right (by unfold last; linarith)
  have tail' : Icc p.S p.mark ⊆ p.calendar :=
    Icc_subset_Icc (by unfold first; linarith) p.clocks.2.1.le
  have main := (Icc_subset_Icc_right (a:=p.S) f.end_time).trans tail'
  refine forming_precursor_wired_baseline_overshoot
    (B:=fun t r => p.B (t,r)) (mass:=p.M 1) (speed:=fun t => p.G 1 t (u t))
    f.hp f.end_time s.low f.dp f.stock f.ep f.available f.lapseCap f.stockCap
    h.1 h.2.1 (h.2.2.1.mono tail') (fun t ht => (h.2.2.2 _ (pre ht)).2)
    ?_ (fun t ht => (s.lapse _ (main ht) _ (h.atTube (main ht))).1)
    (fun t ht => f.half ht (h.atTube (main ht))) ?_
  · intro t ht
    have hr := h.atTube (pre ht)
    have hC := (s.positive_C (Or.inr rfl : (1:ℝ) ∈ p.trials c K) (pre ht) hr).1
    have hb : 0 ≤ 1-f.e := by linarith [f.lapseCap,f.available]
    have hm : 1-2*f.D*p.stock*(1/2*4)^2 ≤ p.C 1 (t,u t) := by
      unfold C
      simp only [f.pre_mass ht]
      apply sub_le_sub_left
      rcases hr.1.eq_or_lt with hz|hz
      · rw [← hz,div_zero]
        have := f.dp
        have := f.stock
        positivity
      exact (div_le_iff₀ hz).mpr (f.before _ hr)
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hm hb |>.trans
        (mul_le_mul_of_nonneg_right (f.preLapse _ ht _ hr) hC.le)) (by norm_num)
  · intro t ht
    rw [h.ode (main ht)]
    unfold G C
    ring

end Front
end Plant

#print axioms Plant.Front.pre_mass
#print axioms Plant.Front.half
#print axioms Plant.Front.overshoots
end SixBirdsBH.Singularity.Formation
