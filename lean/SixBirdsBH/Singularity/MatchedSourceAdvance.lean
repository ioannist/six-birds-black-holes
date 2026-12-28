import SixBirdsBH.Singularity.MatchedSourceSites

noncomputable section
namespace SixBirdsBH.Singularity.MatchedSource
open scoped Matrix BigOperators Topology
open MatchedHistory MatchedHistoryCoframeAndStock Filter Set
set_option maxHeartbeats 1300000

namespace Ingress
open Sphere

/-- The measured logarithmic slope on the bounded-advance exterior.
The expression includes the cutoff annulus (0 ≤ χ ≤ 1) and the
unmixed Weyl region (χ=1). The coefficient j is c(v) of (1802). -/
structure Far (B : ℝ → ℝ) (C c H m ρ W r R s t κ M : ℝ) (T : Form) where
  lapse : 0 < B ρ
  away : 0 < ρ
  share : 0 < c
  floor : 0 < W
  incoming : 0 ≤ H
  absorbed : H ≤ B ρ*m
  escape : 1/2 ≤ C
  χ : ℝ
  j : ℝ
  rem : ℝ
  base : ℝ
  chi : χ ∈ Icc (0:ℝ) 1
  sign : j ≤ 0
  ample : 16*c*ρ*W ≤ base
  error : |rem| ≤ 8*c*ρ*W
  jet : HasDerivAt (fun x => Real.log (B x)) (base + χ*(-6*j/ρ^3+rem)) ρ
  radial : r = C^2 * deriv (fun x => Real.log (B x)) ρ/(2*ρ) + 2*m/(B ρ*ρ^2)
  ingoing : s = 2*deriv (fun x => Real.log (B x)) ρ/ρ
  angle : c*W ≤ t+R
  coupling : 0 < κ
  scale : 0 < M
  sym : Tᵀ = T
  small : ∀ i j, |T i j| ≤ (c/128)*W/(κ*M^2)

namespace Far
variable {B : ℝ → ℝ} {C c H m ρ W r R s t κ M : ℝ} {T : Form}
variable (p : Far B C c H m ρ W r R s t κ M T)
include p

theorem slope : 8*c*ρ*W ≤ deriv (fun x => Real.log (B x)) ρ := by
  rw [p.jet.deriv]
  have hr := p.away
  have hc := p.share
  have hw := p.floor
  have hp := div_nonneg (show 0 ≤ -6*p.j by linarith [p.sign]) (pow_pos hr 3).le
  have h := mul_le_mul_of_nonneg_left
    (show -(8*c*ρ*W) ≤ -6*p.j/ρ^3+p.rem by linarith [(abs_le.mp p.error).1]) p.chi.1
  nlinarith only [p.ample,h,mul_le_mul_of_nonneg_right p.chi.2
    (show 0 ≤ 8*c*ρ*W by positivity)]

theorem exterior : Pad (B ρ) c H m
    (C^2 * deriv (fun x => Real.log (B x)) ρ/(2*ρ)) 1 ρ W r R s t ((κ*M^2) • T) := by
  have hρ := p.away
  have hc := p.share
  have hW := p.floor
  have hκ := p.coupling
  have hM := p.scale
  refine ⟨p.lapse,hρ,hc,hW,p.incoming,⟨1,le_rfl,by simpa using p.absorbed⟩,
    p.radial,?_,?_,p.angle,?_,?_⟩
  · rw [le_div_iff₀ (by positivity)]
    calc
      _ = (1/4:ℝ)*(8*c*ρ*W) := by ring
      _ ≤ _ := mul_le_mul (by nlinarith [p.escape]) p.slope (by positivity) (sq_nonneg _)
  · rw [p.ingoing,le_div_iff₀ hρ]
    nlinarith only [p.slope,show 0 < c*ρ*W by positivity]
  · rw [Matrix.transpose_smul,p.sym]
  · intro i j
    rw [Matrix.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (show 0 < κ*M^2 by positivity)]
    have hh := (le_div_iff₀ (by positivity)).mp (p.small i j)
    linarith only [hh]

theorem active :
    let E := rev nullMetric4D nullMetric4D (source (dust (B ρ) H 1 ρ)+(κ*M^2) • T)
    let A := block r R s t - E
    r-dust (B ρ) H 1 ρ = C^2 * deriv (fun x => Real.log (B x)) ρ/(2*ρ) +
      2*(B ρ*m-H)/(B ρ^2*ρ^2) ∧ c*W ≤ r-dust (B ρ) H 1 ρ ∧
    Site 9 nullMetric4D (block r R s t) E (A 0 1) ∧
    Positive (kinetic nullMetric4D A (A 0 1)) := by
  refine ⟨?_,p.exterior.pay,.advance (.inr rfl) p.exterior,p.exterior.returned⟩
  have hb := p.lapse
  have hr := p.away
  rw [p.radial,dust]
  field_simp
  ring

end Far
end Ingress

#print axioms Ingress.Far.slope
#print axioms Ingress.Far.exterior
#print axioms Ingress.Far.active
end SixBirdsBH.Singularity.MatchedSource
