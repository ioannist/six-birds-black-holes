import SixBirdsBH.Singularity.RetirementAreaRate
import SixBirdsBH.Singularity.RetirementJetPowers

noncomputable section
namespace SixBirdsBH.Singularity.Retirement
open scoped Topology
open Filter Set MeasureTheory
set_option maxHeartbeats 1100000

namespace Area
variable {A B : ℝ → ℝ} {a b x y r : ℝ}

theorem jet {k : ℝ} (ha : Jet k A 0 0) (hb : Jet k B 0 0)
    (hp : ∀ᶠ u in atTop, 0 < A u ∧ 0 < B u) : Jet k (branch A B) 1 0 := by
  let X := branch A B
  have hx : Tendsto X atTop (𝓝 1) :=
    limit ha.value hb.value (hp.mono fun _ h => ⟨h.1.le,h.2.le⟩) ⟨le_rfl,by norm_num⟩
  have hf : Tendsto (fun u => factor (A u) (B u) (X u) (X u)) atTop (𝓝 1) := by
    simpa [factor] using vary ha.value hb.value hx hx zero_lt_one zero_lt_one
  have hd : Tendsto (fun u =>
      (u^(1+k)*deriv A u/X u+u^(1+k)*deriv B u/(X u)^2) /
       factor (A u) (B u) (X u) (X u)) atTop (𝓝 0) := by
    simpa using (((ha.rate.div hx one_ne_zero).add
      (hb.rate.div (hx.pow 2) (by norm_num))).div hf one_ne_zero)
  refine ⟨hx,?_,hd.congr' ?_⟩
  · filter_upwards [ha.smooth,hb.smooth,hp] with u hu hv h
    exact (rate hu.hasDerivAt hv.hasDerivAt h.1 h.2).differentiableAt
  filter_upwards [ha.smooth,hb.smooth,hp] with u hu hv h
  rw [(rate hu.hasDerivAt hv.hasDerivAt h.1 h.2).deriv]
  unfold X
  ring
end Area

#print axioms Area.jet
end SixBirdsBH.Singularity.Retirement
