import SixBirdsBH.Singularity.RetirementTubeStock

noncomputable section
namespace SixBirdsBH.Singularity.Retirement
open scoped Topology
open Filter Set MeasureTheory
set_option maxHeartbeats 1100000

namespace Readout
variable {p : Frozen} {b a M : ℝ} {w : Clock} (t : Tube p b)
  (ha : 0 < a) (hak : a < p.k) (hw : w.Fits)

def physical (p : Frozen) (b a : ℝ) (w : Clock) (M u : ℝ) :=
  M * bondi p b a w (u/M)

theorem power (w : Clock) :
    Tendsto (fun u => w.q u/u^(-w.σ)) atTop (𝓝 ((w.L⁻¹)^(-w.σ))) := by
  let T := max w.u₂ w.pad
  have hh : w.pad ≤ T := le_max_right _ _
  have he (u : ℝ) (hu : T < u) : w.q u = (w.base T+w.L⁻¹*(u-T))^(-w.σ) ∧
      w.lam u = w.star := by
    refine ⟨?_,w.law ((le_max_left _ _).trans hu.le)⟩
    rw [Clock.q,w.affine (hh.trans hu.le),w.affine hh]
    congr 1
    ring
  exact (fractional_bondi_power_tail (w.pos T) (inv_pos.mpr w.scale) w.power he
    (fun u _ => w.q_rate u) (fun u _ => w.lam_rate u)).2

include t ha hak hw
theorem earlier {u : ℝ} (hu : u ≤ w.early) :
    bondi p b a w u = (1-w.ε/(-u))*p.μ ∧
    HasDerivAt (bondi p b a w) (-(w.ε/u^2)*p.μ) u := by
  have hx := (w.ordered hw)
  have he := (hu.trans hx.1).trans_lt hx.2.1
  refine ⟨(before t ha hak he.le).trans (by rw [w.exact_past hw hu]),?_⟩
  have hd := (w.lam_rate u).mul_const p.μ
  rw [w.live he.le,w.exact_rate hu] at hd
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [gt_mem_nhds he] with v hv
  exact before t ha hak (le_of_lt hv)

theorem balance (hM : 0 < M) :
    let m := physical p b a w M
    Tendsto m atTop (𝓝 0) ∧
    ∀ u ≥ M*w.u₀, 0 < -deriv m u ∧
      IntegrableOn (fun s => -deriv m s) (Ioi u) ∧ (∫ s in Ioi u, -deriv m s) = m u := by
  intro m
  obtain ⟨L,hl,hz,_⟩ := strict_loss t ha hak hw
  have h₀ : Tendsto m atTop (𝓝 0) := by
    simpa [m,physical] using (hz.comp (tendsto_id.atTop_div_const hM)).const_mul M
  have he (u : ℝ) (hu : M*w.u₀ ≤ u) : HasDerivAt m (-L (u/M)) u ∧ 0 < L (u/M) := by
    obtain ⟨hd,hp⟩ := hl _ ((le_div_iff₀ hM).mpr (by linarith))
    refine ⟨?_,hp⟩
    have hh := (hd.comp u ((hasDerivAt_id' u).div_const M)).const_mul M
    exact hh.congr_deriv (by field_simp)
  have hn : Tendsto (fun s => -m s) atTop (𝓝 0) := by simpa using h₀.neg
  refine ⟨h₀,?_⟩
  intro u hu
  have h₁ (x : ℝ) (hx : x ∈ Ici u) : HasDerivAt (fun s => -m s) (-deriv m x) x :=
    (he x (hu.trans hx)).1.differentiableAt.hasDerivAt.neg
  have h₂ (x : ℝ) (hx : u ≤ x) : 0 < -deriv m x := by
    obtain ⟨hd,hp⟩ := he x (hu.trans hx)
    rwa [hd.deriv,neg_neg]
  have h₃ (x : ℝ) (hx : x ∈ Ioi u) := (h₂ x hx.le).le
  refine ⟨h₂ _ le_rfl,integrableOn_Ioi_deriv_of_nonneg' h₁ h₃ hn,?_⟩
  simpa using integral_Ioi_of_hasDerivAt_of_nonneg' h₁ h₃ hn

end Readout

#print axioms Readout.power
#print axioms Readout.earlier
#print axioms Readout.balance
end SixBirdsBH.Singularity.Retirement
