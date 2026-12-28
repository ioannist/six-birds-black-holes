import SixBirdsBH.Singularity.MatchedSourceRadialIntegral

noncomputable section
namespace SixBirdsBH.Singularity.MatchedSource
open scoped Matrix BigOperators Topology
open MatchedHistory MatchedHistoryCoframeAndStock Filter Set
set_option maxHeartbeats 1300000

namespace Weyl
namespace Radial
def walk (f : ℝ → ℝ) (r : ℝ) := ∫ x in (4:ℝ)..r, f x
def logValue (f : ℝ → ℝ) (r : ℝ) := walk f r - ⨆ t, walk f t
def B (f : ℝ → ℝ) (r : ℝ) := Real.exp (logValue f r)

theorem walk_d {f : ℝ → ℝ} (hc : Continuous f) (r : ℝ) :
    HasDerivAt (walk f) (f r) r :=
  intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

theorem logarithm {f : ℝ → ℝ} (hc : Continuous f) (r : ℝ) :
    HasDerivAt (fun z => Real.log (B f z)) (f r) r := by
  simp only [B,Real.log_exp]
  exact (walk_d hc r).sub_const _

theorem limit {K k : ℝ} {f : ℝ → ℝ} (hk : 0 < k) (hK : 0 < K)
    (hc : Continuous f) (hp : ∀ x, 0 ≤ f x) (hu : ∀ x ≥ 4, f x ≤ base K k x) :
    Tendsto (logValue f) atTop (𝓝 0) := by
  have hm : Monotone (walk f) := by
    apply monotone_of_deriv_nonneg (fun x => (walk_d hc x).differentiableAt)
    intro x; rw [(walk_d hc x).deriv]; exact hp x
  let G := fun x => walk f x + integral K k x
  have hd (x : ℝ) (hx : 4 ≤ x) : HasDerivAt G (f x + -base K k x) x :=
    (walk_d hc x).add (primitive K hk (by linarith))
  have hg : AntitoneOn G (Ici 4) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici _)
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    have hh : 4 ≤ x := interior_subset hx
    rw [(hd x hh).deriv]
    linarith only [hu x hh]
  have hw : BddAbove (range (walk f)) := by
    refine ⟨G 4,?_⟩
    rintro _ ⟨x,rfl⟩
    rcases le_total x 4 with h|h
    · exact (hm h).trans (le_add_of_nonneg_right (by unfold integral; positivity))
    have hx : 0 < x := by linarith
    have hh := hg (mem_Ici.mpr le_rfl) (mem_Ici.mpr h) h
    exact (le_add_of_nonneg_right (show 0 ≤ integral K k x by unfold integral; positivity)).trans hh
  simpa only [sub_self] using (tendsto_atTop_ciSup hm hw).sub_const (⨆ t, walk f t)

theorem currency {K k r : ℝ} {f : ℝ → ℝ} (hk : 0 < k) (hK : 0 < K)
    (hc : Continuous f) (hp : ∀ x, 0 ≤ f x) (hu : ∀ x ≥ 4, f x ≤ base K k x)
    (hr : 4 ≤ r) : -logValue f r ∈ Icc 0 (K/(r*r^k)) ∧
    (B f r)⁻¹-1 ≤ Real.exp K*K/(r*r^k) := by
  have hr' : 1 ≤ r := by linarith
  have hd := normalized hK hk hr' (limit hk hK hc hp hu)
    (f:=f) (fun x hx => ⟨(walk_d hc x).sub_const _,hp x,hu x (hr.trans hx)⟩)
  have he := Real.exp_le_exp.mpr (hd.2.trans (price hK hk hr').2)
  have ht := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (logValue f r))
    (Real.exp_pos (-logValue f r)).le
  rw [← Real.exp_add,add_neg_cancel,Real.exp_zero] at ht
  refine ⟨hd,?_⟩
  rw [B,← Real.exp_neg,mul_div_assoc]
  exact le_trans (by linarith only [ht])
    (mul_le_mul he hd.2 hd.1 (Real.exp_pos _).le)

end Radial
end Weyl

#print axioms Weyl.Radial.walk_d
#print axioms Weyl.Radial.logarithm
#print axioms Weyl.Radial.limit
#print axioms Weyl.Radial.currency
end SixBirdsBH.Singularity.MatchedSource
