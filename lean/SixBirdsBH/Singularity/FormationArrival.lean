import SixBirdsBH.Singularity.FormationFlow

noncomputable section
namespace SixBirdsBH.Singularity.Formation
open scoped NNReal Topology
open Filter Set
set_option maxHeartbeats 1300000

namespace Plant
namespace Chart
variable {p : Plant} {c K t r d : ℝ} (f : Chart p)
include f

theorem arrival {ray : ℝ → ℝ → ℝ} (h : ∀ d ∈ p.trials c K, p.Track d (ray d)) :
    ContinuousOn (fun d => ray d p.mark) (Icc (c*p.a) (K*p.a)) := by
  obtain ⟨J,hJ⟩ := f.uniform c K
  have ha : Continuous p.slope := (f.speedContinuous 1).sub (f.speedContinuous 0)
  have hc : IsCompact (p.calendar ×ˢ p.tube) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨L,hL⟩ := hc.bddAbove_image ha.norm.continuousOn
  have hi : Ico p.first p.mark ⊆ p.calendar :=
    Ico_subset_Icc_self.trans (Icc_subset_Icc_right p.clocks.2.1.le)
  refine forming_ray_arrival_continuous (G:=p.G) (tube:=fun _ => p.tube) (K:=J)
    (parameterRate:=L) p.clocks.1.le
    (fun d hd => (h d (Or.inl hd)).2.1.continuous.continuousOn)
    (fun d hd t ht => ((h d (Or.inl hd)).2.2.2 t (hi ht)).2)
    (fun d hd t ht => hJ d (Or.inl hd) t (hi ht))
    (fun d hd t ht => (h d (Or.inl hd)).atTube (hi ht)) (fun d hd => (h d (Or.inl hd)).1) ?_
  intro d hd e he t ht r hr
  rw [p.affine d,p.affine e,Real.dist_eq,Real.dist_eq,show
    p.G 0 t r+d*p.slope (t,r)-(p.G 0 t r+e*p.slope (t,r)) = (d-e)*p.slope (t,r) by ring,
    abs_mul,mul_comm |d-e|]
  exact mul_le_mul_of_nonneg_right
    (hL (mem_image_of_mem _ (show (t,r) ∈ p.calendar ×ˢ p.tube from ⟨hi ht,hr⟩))) (abs_nonneg _)

/-- Clamp only the ordinate of the intermediate value test.
At a zero the clamp is necessarily inactive. -/
theorem crossing {y : ℝ → ℝ} (h : c ≤ K) (hy : ContinuousOn y (Icc c K))
    (hs : y c < 1) (hf : 2 < y K)
    (ha : ∀ r ∈ window, p.B (p.mark,r) ∈ Ico (999/1000:ℝ) 1) :
    ∃ d ∈ Ioo c K, y d = 2*p.B (p.mark,y d) ∧ y d ∈ Ioo (99/50:ℝ) (101/50) := by
  let L (r : ℝ) := max (999/1000) (min (p.B (p.mark,r)) 1)
  have hl : Continuous L := continuous_const.max
    ((f.B.comp (continuous_const.prodMk continuous_id)).min continuous_const)
  have lb (x : ℝ) : 999/1000 ≤ L x := le_max_left _ _
  have ub (x : ℝ) : L x ≤ 1 := max_le (by norm_num) (min_le_right _ _)
  obtain ⟨d,hd,he⟩ := forming_tuned_anchor_exists h hy hl
    (by linarith [lb (y c)]) hf (ub _)
  have hw : y d ∈ Ioo (99/50:ℝ) (101/50) := by
    constructor <;> linarith [lb (y d),ub (y d)]
  obtain ⟨hb,hu⟩ := ha _ (Ioo_subset_Icc_self hw)
  unfold L at he
  rw [min_eq_left hu.le,max_eq_right hb] at he
  exact ⟨d,hd,he,hw⟩
end Chart
end Plant

#print axioms Plant.Chart.arrival
#print axioms Plant.Chart.crossing
end SixBirdsBH.Singularity.Formation
