import SixBirdsBH.Singularity.RetirementAreaJet

noncomputable section
namespace SixBirdsBH.Singularity.Retirement
open scoped Topology
open Filter Set MeasureTheory
set_option maxHeartbeats 1100000

/-- Constants of the actual postpulse exterior. M is the forming increment.
Ms and d are the limiting seed mass and its leading deficit. -/
structure Frozen where
  k : ℝ
  Ms : ℝ
  M : ℝ
  d : ℝ
  a : ℝ
  ν : ℝ
  q : ℝ
  d₁ : ℝ
  d₀ : ℝ
  small : k ∈ Ioo (0:ℝ) (1/8)
  seed : 0 < Ms
  pulse : 0 < M
  deficit : 0 < d
  lapse : 0 < a
  speed : 0 < ν
  freeze : 0 < q

namespace Frozen
variable (p : Frozen) {r : ℝ}
def z (r : ℝ) := r^(-p.k)
def T (r : ℝ) := r^(-(1-2*p.k))
def H (r : ℝ) := r⁻¹
def μ := p.Ms+p.M
def B₀ := (p.M+p.ν/2)*p.q^2
def A (r : ℝ) := p.M*p.q*p.z r^2
def poly (r : ℝ) := p.B₀ - p.d₁*p.q*p.T r - p.d₀*p.T r^2
def D (r : ℝ) := (p.z r^2)^2*p.poly r
def V (r : ℝ) := (2*p.M+p.ν)*p.q*p.z r^2-p.d₁*H r
def HA (r : ℝ) := H r*p.A r
def HD (r : ℝ) := H r*p.D r
def X := Area.branch p.HA p.HD
def x (r : ℝ) := p.HA r / p.X r^2
def y (r : ℝ) := p.HD r / (p.X r^2*p.X r)
def J (r : ℝ) := 1+p.x r+2*p.y r
def W (r : ℝ) := 2*p.A r/p.X r+3*p.D r/p.X r^2
def m (r : ℝ) := p.Ms-p.d*(p.z r*p.X r^(-p.k))
def E (r : ℝ) := Real.exp (p.a/(1+p.k)*(H r*p.z r*p.X r^(-(1+p.k))))
def mass (r : ℝ) :=
  p.m r*p.X r*p.J r^2+p.E r*(p.M*p.X r+p.V r)*p.J r -
    p.W r*(1+p.X r*p.J r)/2

theorem μ_pos : 0 < p.μ := add_pos p.seed p.pulse
theorem B_pos : 0 < p.B₀ := mul_pos (add_pos p.pulse (half_pos p.speed))
  (pow_pos p.freeze _)

theorem z_jet : Jet p.k p.z 0 (-p.k) := Jet.slow p.small.1
theorem T_jet : Jet p.k p.T 0 0 :=
  Jet.fast p.small.1 (by linarith [p.small.2])
theorem H_jet : Jet p.k H 0 0 := by
  simpa only [Real.rpow_neg_one,H] using
    (Jet.fast p.small.1 (s:=1) (by linarith [p.small.2]))

theorem A_jet : Jet p.k p.A 0 0 := by
  simpa [A] using (Jet.const (p.M*p.q)).mul p.z_jet.square
theorem poly_jet : Jet p.k p.poly p.B₀ 0 := by
  simpa [poly] using ((Jet.const p.B₀).sub
    ((Jet.const (p.d₁*p.q)).mul p.T_jet)).sub ((Jet.const p.d₀).mul p.T_jet.square)
theorem D_jet : Jet p.k p.D 0 0 := by
  simpa [D] using p.z_jet.square.square.mul p.poly_jet
theorem V_jet : Jet p.k p.V 0 0 := by
  simpa [V] using ((Jet.const ((2*p.M+p.ν)*p.q)).mul p.z_jet.square).sub
    ((Jet.const p.d₁).mul p.H_jet)

theorem HA_jet : Jet p.k p.HA 0 0 := by
  simpa [HA] using p.H_jet.mul p.A_jet
theorem HD_jet : Jet p.k p.HD 0 0 := by
  simpa [HD] using p.H_jet.mul p.D_jet

theorem both : ∀ᶠ r in atTop, 0 < p.HA r ∧ 0 < p.HD r := by
  filter_upwards [eventually_gt_atTop (0:ℝ),p.poly_jet.value.eventually
    (lt_mem_nhds p.B_pos)] with r hr h
  change 0 < p.poly r at h
  have he : 0 < p.z r := Real.rpow_pos_of_pos hr _
  have hx := p.pulse
  have hq := p.freeze
  unfold HA HD H A D
  constructor <;> positivity

theorem X_jet : Jet p.k p.X 1 0 :=
  Area.jet p.HA_jet p.HD_jet p.both

theorem branch : ∀ᶠ r in atTop, Area.At (p.HA r) (p.HD r) (p.X r) :=
  p.both.mono fun _ h => Area.solves h.1.le h.2.le

end Frozen

#print axioms Frozen.μ_pos
#print axioms Frozen.B_pos
#print axioms Frozen.z_jet
#print axioms Frozen.T_jet
#print axioms Frozen.H_jet
#print axioms Frozen.A_jet
#print axioms Frozen.poly_jet
#print axioms Frozen.D_jet
#print axioms Frozen.V_jet
#print axioms Frozen.HA_jet
#print axioms Frozen.HD_jet
#print axioms Frozen.both
#print axioms Frozen.X_jet
#print axioms Frozen.branch
end SixBirdsBH.Singularity.Retirement
