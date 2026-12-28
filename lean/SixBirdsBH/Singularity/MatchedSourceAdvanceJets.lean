import SixBirdsBH.Singularity.MatchedSourceRates

noncomputable section
namespace SixBirdsBH.Singularity.MatchedSource
open scoped Matrix BigOperators Topology
open MatchedHistory MatchedHistoryCoframeAndStock Filter Set
set_option maxHeartbeats 1300000

namespace Ingress
namespace Size
open Sphere

def join (stock d Y χ : ℝ) (remain μ O : ℝ → ℝ) (v : ℝ) :=
  (1-χ)*(remain v*(stock-d/Y)+μ v+(1-remain v)*stock)+χ*O v

/-- Inputs before the mass derivative, switch and physical lapse
cost have been combined. Both branches use the same coefficient χ. -/
structure Trace (s : Size) (B : ℝ → ℝ) (C H m ρ r R n t M : ℝ) (A : Form) where
  lapse : 0 < B ρ
  debit : (B ρ)⁻¹-1 ≤ s.L/(ρ*ρ^s.k)
  incoming : H ∈ Icc 0 s.Q
  χ : ℝ
  chi : χ ∈ Icc (0:ℝ) 1
  stock : ℝ
  d : ℝ
  y : ℝ
  remain : ℝ → ℝ
  μ : ℝ → ℝ
  O : ℝ → ℝ
  v : ℝ
  u : ℝ
  onset : ∃ U h : ℝ, 0 < d ∧ 0 ≤ h ∧ s.σ = U*d ∧ y = U*H+h/16
  held : HasDerivAt remain (-y) v
  driven : HasDerivAt μ H v
  remote : HasDerivAt O u v
  weyl : 0 < H → ∃ z e, s.ν ≤ z ∧ |e| ≤ s.L/ρ^2 ∧ u = H+z/ρ+e
  off : H = 0 → 0 ≤ u
  mass : m = deriv (join stock d (ρ^s.k) χ remain μ O) v
  escape : 1/2 ≤ C
  j : ℝ
  rem : ℝ
  a : ℝ
  sign : j ≤ 0
  ample : 16*s.c ≤ a
  remainder : |rem| ≤ s.L/ρ^4
  jet : HasDerivAt (fun x => Real.log (B x)) (a/(ρ^2*ρ^s.k)+χ*(-6*j/ρ^3+rem)) ρ
  radial : r = C^2 * deriv (fun x => Real.log (B x)) ρ/(2*ρ) + 2*m/(B ρ*ρ^2)
  ingoing : n = 2*deriv (fun x => Real.log (B x)) ρ/ρ
  angle : s.c*s.W ρ ≤ t+R
  sym : Aᵀ = A

namespace Trace
variable {s : Size} {B : ℝ → ℝ} {C H m ρ r R n t M : ℝ} {A : Form}
variable (p : Trace s B C H m ρ r R n t M A)

theorem rates (hρ : 0 < ρ) :
    Rates s ρ (B ρ) H (H+p.y*p.d/ρ^s.k) p.u m p.χ := by
  obtain ⟨U,h,hd,hh,he,hy⟩ := p.onset
  have hy' : s.σ*H ≤ p.y*p.d := by
    rw [he,hy]
    linarith only [mul_nonneg hh hd.le]
  refine ⟨p.lapse,p.debit,p.incoming,add_le_add le_rfl
    (div_le_div_of_nonneg_right hy' (by positivity)),?_,p.off,p.chi,?_⟩
  · intro h
    obtain ⟨z,e,h₁,h₂,h₃⟩ := p.weyl h
    linarith only [h₃,(abs_le.mp h₂).1,div_le_div_of_nonneg_right h₁ hρ.le]
  · have hh := ((((p.held.mul_const (p.stock-p.d/ρ^s.k)).add p.driven).add
      ((p.held.const_sub 1).mul_const p.stock)).const_mul (1-p.χ)).add
        (p.remote.const_mul p.χ)
    refine p.mass.trans (hh.deriv.trans ?_)
    ring

end Trace
end Size
end Ingress

#print axioms Ingress.Size.Trace.rates
end SixBirdsBH.Singularity.MatchedSource
