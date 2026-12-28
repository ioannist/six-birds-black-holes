import SixBirdsBH.Singularity.RetirementJetSecond
import SixBirdsBH.Singularity.RetirementAreaJet

noncomputable section
namespace SixBirdsBH.Singularity.Retirement
open scoped Topology
open Filter Set MeasureTheory
set_option maxHeartbeats 1300000

namespace Area
variable {A B : ℝ → ℝ} {k : ℝ}

theorem moving {t : ℝ} (ha : DifferentiableAt ℝ A t) (hb : DifferentiableAt ℝ B t)
    (hp : 0 < A t) (hq : 0 < B t) :
    (euler A t / branch A B t + euler B t / (branch A B t)^2) /
      factor (A t) (B t) (branch A B t) (branch A B t) = euler (branch A B) t := by
  unfold euler
  rw [(rate ha.hasDerivAt hb.hasDerivAt hp hq).deriv]
  ring

theorem second (ha : Second k A 0 0) (hb : Second k B 0 0)
    (hp : ∀ᶠ u in atTop, 0 < A u ∧ 0 < B u) : Second k (branch A B) 1 0 := by
  have hx := jet ha.first hb.first hp
  let X := branch A B
  have he : (fun t => (euler A t / X t + euler B t / (X t)^2) /
       factor (A t) (B t) (X t) (X t)) =ᶠ[atTop] euler X := by
    filter_upwards [ha.first.smooth,hb.first.smooth,hp] with t a b h
    exact moving a b h.1 h.2
  -- First recover continuity of the derivative, using only first jets
  -- of X in the denominator of the implicit derivative formula.
  have hd : Jet k (fun t => factor (A t) (B t) (X t) (X t)) 1 0 := by
    simpa [factor,X] using ((Jet.const 1).add
      (ha.first.div (hx.mul hx) (by norm_num))).add
      ((hb.first.mul (hx.add hx)).div (hx.mul hx).square (by norm_num))
  have hz : Jet k (euler X) 0 0 := by
    have hh := ((ha.next.toJet.div hx zero_lt_one).add
      (hb.next.toJet.div hx.square (by norm_num))).div hd zero_lt_one
    exact (hh.rule (by norm_num) (by ring)).swap he
  have hc : CJet k X 1 0 := hx.recover hz
  have hf : CJet k (fun t => factor (A t) (B t) (X t) (X t)) 1 0 := by
    simpa [factor] using ((CJet.const 1).add
      (ha.one.div (hc.mul hc) (by norm_num))).add
      ((hb.one.mul (hc.add hc)).div (hc.mul hc).square (by norm_num))
  have hu := ((ha.next.div hc zero_lt_one).add
      (hb.next.div hc.square (by norm_num))).div hf zero_lt_one
  exact ⟨hx,(hu.rule (by norm_num) (by ring)).swap he⟩
end Area

#print axioms Area.moving
#print axioms Area.second
end SixBirdsBH.Singularity.Retirement
