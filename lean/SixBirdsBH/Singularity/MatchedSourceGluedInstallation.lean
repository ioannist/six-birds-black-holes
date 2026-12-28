import SixBirdsBH.Singularity.MatchedSourceGluedSite

noncomputable section
namespace SixBirdsBH.Singularity.MatchedSource
open scoped Matrix BigOperators Topology
open MatchedHistory MatchedHistoryCoframeAndStock Filter Set
set_option maxHeartbeats 1300000

namespace Weyl
namespace Calendar
variable (p : Calendar)
open Polynomial
open scoped ContDiff

theorem smooth : ContDiff ℝ ∞ p.ν := by
  have ht : ContDiff ℝ ∞ p.t := by unfold t phase; fun_prop
  have hm : ContDiff ℝ ∞ p.mix := by
    exact Real.smoothTransition.contDiff.comp ((ht.div_const _).sub contDiff_const)
  have he (q : ℝ[X]) : ContDiff ℝ ∞ (p.jet q) :=
    (expNegInvGlue.contDiff_polynomial_eval_inv_mul q).comp ht
  have hc : ContDiff ℝ ∞ p.second :=
    contDiff_const.mul (((he _).mul contDiff_const).mul contDiff_const)
  exact ((contDiff_const.sub hm).mul hc.neg).add hm

theorem install {v₀ S v₁ ℓ D : ℝ} {H : ℝ → ℝ} (hl : 0 < ℓ) (hd : 0 < D)
    (ht : v₀ < S) (hx : S ≤ v₁) (hc : Continuous H)
    (hs : ∀ z, 0 ≤ H z) (hz : ∀ z ≤ S, H z = 0) :
    ∃ p : Calendar, p.H = H ∧ p.v₀ = v₀ ∧ p.v₁ = v₁ ∧ p.ℓ = ℓ ∧ p.D = D ∧ p.edge < S := by
  let ε := min (1/32:ℝ) ((S-v₀)/(2*ℓ))
  have he : 0 < ε := lt_min (by norm_num) (div_pos (sub_pos.mpr ht) (by positivity))
  have hw : ε ≤ 1/32 := min_le_left _ _
  have hu : ε*(2*ℓ) ≤ S-v₀ := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hj : v₀+ℓ*ε < S := by linarith
  exact ⟨⟨v₀,v₁,ℓ,D,ε,H,hl,hd,he,by linarith,hj.le.trans hx,hc,hs,
    fun z h => hz z (h.trans hj.le)⟩,rfl,rfl,rfl,rfl,rfl,hj⟩

end Calendar
end Weyl

#print axioms Weyl.Calendar.smooth
#print axioms Weyl.Calendar.install
end SixBirdsBH.Singularity.MatchedSource
