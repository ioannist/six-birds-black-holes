import SixBirdsBH.Closure.Smoothness.RetimedAllowance
import SixBirdsBH.Closure.Smoothness.RetimedSmallLoss

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.NarrowStation
set_option maxHeartbeats 1100000
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
variable (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (skew : ∀ x y, B x y = -B y x)
variable {x y v w t z : E} {r : ℝ} {S : Submodule ℝ E}

open SixBirdsBH.Singularity.Retirement Filter Set Real
open scoped Topology
namespace Shield

open scoped ContDiff
variable (p : Clock)

theorem smooth_loss : ContDiff ℝ ∞ p.lam := by
  have hφ : ContDiff ℝ ∞ φ := contDiff_const.sub smoothTransition.contDiff
  have hp : ContDiff ℝ ∞ p.phase := by unfold Clock.phase; fun_prop
  have hg : ContDiff ℝ ∞ p.g := by
    refine contDiff_iff_contDiffAt.mpr fun x => ?_
    rcases lt_or_ge x 0 with hx|hx
    · have h₁ := (hφ.comp hp).contDiffAt (x:=x)
      have hd : ContDiffAt ℝ ∞ (fun u : ℝ => p.ε/u^2) x :=
        contDiffAt_const.div (contDiffAt_id.pow 2) (pow_ne_zero _ hx.ne)
      refine ((h₁.mul hd).add (((contDiffAt_const (c:=(1:ℝ))).sub h₁).mul
        (contDiffAt_const (c:=p.c)))).congr_of_eventuallyEq ?_
      filter_upwards with u
      change p.g u = φ (p.phase u)*(p.ε/u^2)+(1-φ (p.phase u))*p.c
      rcases le_total u (-p.U/8) with h|h
      · simp [Clock.g, Clock.frozen,min_eq_left h]
      have he : 1 ≤ p.phase u := (one_le_div p.start).mpr (by linarith)
      rw [p.constant_rate h,φ_last he]
      ring
    · refine (contDiffAt_const (c:=p.c)).congr_of_eventuallyEq ?_
      filter_upwards [eventually_gt_nhds (show -p.U/8 < x by linarith [p.start])] with u hu
      exact p.constant_rate hu.le
  have hq : ContDiff ℝ ∞ p.price := hg.mul (hφ.comp (contDiff_id.sub contDiff_const))
  have hl : deriv p.lam = fun x => -p.price x := funext fun x => (p.lam_rate x).deriv
  exact contDiff_infty_iff_deriv.mpr ⟨fun x => (p.lam_rate x).differentiableAt,
    by rw [hl]; exact hq.neg⟩

def ready (u : ℝ) := smoothTransition (u-p.rel)

theorem temporal (u : ℝ) :
    ready p u ∈ Icc (0:ℝ) 1 ∧ 0 ≤ deriv (ready p) u ∧
    HasDerivAt (ready p) (deriv (ready p) u) u ∧
    (u ≤ p.rel → ready p u = 0) ∧ (p.u₀ ≤ u → ready p u = 1) := by
  have hm : Monotone (ready p) := fun a b h => smoothTransition.monotone (show a-p.rel ≤ b-p.rel by linarith)
  have hc : ContDiff ℝ 1 (ready p) :=
    smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)
  exact ⟨⟨smoothTransition.nonneg _,smoothTransition.le_one _⟩,hm.deriv_nonneg,
    (hc.differentiable (by simp) _).hasDerivAt,fun hu =>
      smoothTransition.zero_of_nonpos (sub_nonpos.mpr hu),fun hu =>
      smoothTransition.one_of_one_le (by unfold Clock.u₀ at hu; linarith)⟩

end Shield

#print axioms Shield.smooth_loss
#print axioms Shield.temporal
end SixBirdsBH.Closure.Smoothness.NarrowStation
