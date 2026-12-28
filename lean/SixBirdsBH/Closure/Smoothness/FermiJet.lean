import SixBirdsBH.Closure.Smoothness.FermiScale

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.UnifiedFourD.Fermi
open scoped Topology
open Filter Set MeasureTheory
set_option maxHeartbeats 1100000

/-- Local coefficients of the padded shell-free Fermi coordinates
and the amplitude. All bounds are those of the seed geometry. -/
structure Jet (s : Data) (q x : ℝ) where
  N : ℝ
  Nx : ℝ
  Nt : ℝ
  A : ℝ
  Ax : ℝ
  At : ℝ
  Y : ℝ → ℝ
  Yx : ℝ
  Yt : ℝ
  axis : Y 0 = 0
  grad : ∀ z ∈ Icc 0 (s.X q), deriv Y z ∈ Icc s.m s.D ∧ DifferentiableAt ℝ Y z
  radial : HasDerivAt Y Yx x
  drift : |Yt| ≤ s.D*x*q
  level : A ∈ Icc s.a s.D
  space : |Ax| ≤ s.D*q
  time : |At| ≤ s.D*q
  seed : |N-1| ≤ s.D*x^2*q^2
  step : |Nx| ≤ s.D*x*q^2
  clock : |Nt| ≤ s.D*x^2*q^3

namespace Jet
variable {s : Data} {q x : ℝ} (j : Jet s q x)
def F := 1 + j.A*s.p.f (s.δ q) (j.Y x)
def Lx := (j.Ax*s.p.f (s.δ q) (j.Y x) +
  j.A*(s.p.slope (s.δ q) (j.Y x)*j.Yx))/j.F
def Lt := (j.At*s.p.f (s.δ q) (j.Y x) +
  j.A*(s.p.slope (s.δ q) (j.Y x)*j.Yt))/j.F

theorem limits (hx : x ∈ Icc 0 (s.X q)) :
    s.m*x ≤ j.Y x ∧ j.Y x ≤ s.D*x ∧ j.Yx ∈ Icc s.m s.D := by
  have hh := compare hx.1 j.axis (m:=s.m) (M:=s.D) (fun z hz => by
    obtain ⟨hl,hd⟩ := j.grad z ⟨hz.1,hz.2.trans hx.2⟩
    exact ⟨_,hl,hd.hasDerivAt⟩)
  exact ⟨hh.1,hh.2,j.radial.deriv ▸ (j.grad x hx).1⟩

theorem shape (h : s.Ready q) (hx : x ∈ Icc 0 (s.X q)) (hy : j.Y x ≤ s.δ q) :
    s.p.f (s.δ q) (j.Y x) ∈ Icc 0 (s.D^2*x^2) ∧
    s.p.slope (s.δ q) (j.Y x) ∈ Icc (s.η*(s.m*x)/2) (s.D*x) := by
  obtain ⟨h₁,h₂,_⟩ := j.limits hx
  have hy₀ := (mul_nonneg s.slope.le hx.1).trans h₁
  have hl := s.p.values (s.δ q) hy₀
  have hh := s.p.slopes (mul_pos s.thin h.small.1) s.near s.on (y:=j.Y x) ⟨hy₀,hy⟩
  refine ⟨⟨hl.1,hl.2.trans ?_⟩,?_,hh.2.trans h₂⟩
  · rw [← mul_pow]; exact pow_le_pow_left₀ hy₀ h₂ 2
  · exact le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ s.near.1.le)
      (by norm_num)) hh.1

theorem factor (h : s.Ready q) (hx : x ∈ Icc 0 (s.X q)) (hy : j.Y x ≤ s.δ q) :
    j.F ∈ Icc (1:ℝ) 2 := by
  have hh := (j.shape h hx hy).1
  have ha := mul_nonneg (s.floor.le.trans j.level.1) hh.1
  have hb := mul_le_mul j.level.2 hh.2 hh.1 s.dp.le
  have hc := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1 hx.2 2) (pow_nonneg s.dp.le 3)
  unfold F
  constructor <;> linarith only [ha,hb,hc,h.factor]
end Jet

#print axioms Jet.limits
#print axioms Jet.shape
#print axioms Jet.factor
end SixBirdsBH.Closure.Smoothness.UnifiedFourD.Fermi
