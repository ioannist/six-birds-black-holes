import SixBirdsBH.Singularity.FormationVelocity
import SixBirdsBH.Singularity.FormationArrival

noncomputable section
namespace SixBirdsBH.Singularity.Formation
open scoped NNReal Topology
open Filter Set
set_option maxHeartbeats 1300000

namespace Plant

theorem grow {u v J t : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hJ : 1 ≤ J) (ht : t ≤ 12) :
    gronwallBound u J v t ≤ (u+12*v)*Real.exp (J*12) := by
  have hp : 0 < J := by linarith
  have he := (gronwallBound_mono hu hv hp.le) ht
  apply he.trans
  rw [gronwallBound,if_neg hp.ne',add_mul]
  have hl : 0 ≤ Real.exp (J*12)-1 := sub_nonneg.mpr (Real.one_le_exp (by positivity))
  exact add_le_add le_rfl (mul_le_mul ((div_le_self hv hJ).trans (by linarith))
    (sub_le_self _ zero_le_one) hl (by positivity))

/-- The diffuse-only speed is independent of the core family. -/
def base (p : Plant) (t r : ℝ) :=
  p.B (t,r)*(1 - 2*(p.retained t*p.diffuse r +
    (p.incoming t + (1-p.retained t)*p.stock)*p.Q r)/r)/2

theorem baseline (p : Plant) : p.G 1 = p.base := by
  funext t r
  simp [G,C,M,core,regular,removed,base]

theorem Chart.reference {p : Plant} (f : Chart p) :
    ∃ J : ℝ≥0, 1 ≤ (J:ℝ) ∧ ∀ t ∈ p.calendar, LipschitzOnWith J (p.base t) p.tube := by
  obtain ⟨J,hJ⟩ := f.uniform 1 1
  refine ⟨max 1 J,?_,fun t ht => ?_⟩
  · exact_mod_cast (le_max_left (1:ℝ≥0) J)
  · rw [← p.baseline]
    refine LipschitzOnWith.of_dist_le_mul (fun x hx y hy => ?_)
    exact ((hJ 1 (Or.inr rfl) t ht).dist_le_mul _ hx _ hy).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast (le_max_right (1:ℝ≥0) J)) dist_nonneg)

namespace Setting
variable {p : Plant} {c K t r d : ℝ} (s : Setting p c K)
include s
variable {v u : ℝ → ℝ}
theorem late {J : ℝ≥0} (f : Front p) (hJ : 1 ≤ (J:ℝ))
    (hbase : ∀ t ∈ p.calendar, LipschitzOnWith J (p.base t) p.tube)
    (h : p.Track (K*p.a) u) (hv : p.Track 1 v)
    (htime : travel p.L p.l p.a K ≤ 12)
    (herr : error p.b p.L p.l p.total J p.a K < 2*p.stock) :
    2 < u p.mark := by
  obtain ⟨t,ht,he,hx⟩ := s.reach h htime
  have ht' : t ∈ p.calendar := ⟨ht.1,ht.2.trans p.clocks.2.1.le⟩
  have hi : Ico t p.mark ⊆ p.calendar :=
    Ico_subset_Icc_self.trans (Icc_subset_Icc ht.1 p.clocks.2.1.le)
  rw [← p.baseline] at hbase
  refine forming_fast_trial_preserves_overshoot
    (domain:=fun _ => p.tube) (G:=p.G 1) (K:=J)
    (velocity:=fun z => p.G (K*p.a) z (u z))
    (velocityError:=velocityGap p.b p.total p.a)
    ht.2 h.2.1.continuous.continuousOn hv.2.1.continuous.continuousOn
    (fun z hz => (h.2.2.2 z (hi hz)).2) (fun z hz => (hv.2.2.2 z (hi hz)).2)
    (fun z hz => hbase _ (hi hz)) (fun z hz => ⟨h.atTube (hi hz),hv.atTube (hi hz)⟩)
    (s.entrance hv ht' he hx) ?_ ?_
  · intro z hz
    exact s.changed s.right (hi hz) (h.atTube (hi hz))
      (he ▸ h.2.2.1 ht' (hi hz) hz.1)
  · have hl := s.low
    have hL : 0 < p.L := by linarith [s.past]
    have hb := p.b.coe_nonneg
    have hk := s.pos
    have hw := s.total
    have hbnd := grow (u:=distIn p.b p.L p.l p.a K)
      (v:=velocityGap p.b p.total p.a) (J:=J) (t:=p.mark-t)
      (by unfold distIn travel; positivity) (by unfold velocityGap; positivity)
      hJ (by linarith [ht.1,p.clocks.2.2.1])
    unfold error at herr
    linarith only [f.overshoots s hv,hbnd,herr]

end Setting
end Plant

#print axioms Plant.grow
#print axioms Plant.baseline
#print axioms Plant.Chart.reference
#print axioms Plant.Setting.late
end SixBirdsBH.Singularity.Formation
