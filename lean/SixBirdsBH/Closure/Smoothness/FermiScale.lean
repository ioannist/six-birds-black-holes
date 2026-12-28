import SixBirdsBH.Closure.Smoothness.FermiBend

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.UnifiedFourD.Fermi
open scoped Topology
open Filter Set MeasureTheory
set_option maxHeartbeats 1100000

/-- Bounds fixed on the normalized, padded Fermi chart,
independent of the displaced initial condition and the dilation. -/
structure Data where
  p : Profile
  η : ℝ
  near : η ∈ Ioo (0:ℝ) 1
  on : ∀ z ∈ Icc (0:ℝ) η, 1/2 ≤ p.φ z
  ε : ℝ
  m : ℝ
  a : ℝ
  D : ℝ
  thin : 0 < ε
  slope : 0 < m
  floor : 0 < a
  wide : 1 ≤ D

namespace Data
variable (s : Data) {q x : ℝ}
def δ (q : ℝ) := s.ε*q
def X (q : ℝ) := s.δ q/s.m
def c := s.a*s.η*s.m^2/8
def k := 3*s.c/32
def K := 8*s.D^3 + s.k
def b := s.K+1

theorem dp : 0 < s.D := zero_lt_one.trans_le s.wide
theorem cube : s.D ≤ s.D^3 := by
  nlinarith [s.wide,mul_nonneg (sub_nonneg.mpr s.wide) (sq_nonneg s.D)]
theorem cp : 0 < s.c := by
  have := s.floor
  have := s.near.1
  have := s.slope
  unfold c
  positivity
theorem kp : 0 < s.k := by unfold k; have := s.cp; positivity
theorem big : 0 < s.K := by unfold K; have := s.dp; have := s.kp; positivity
theorem speed : 0 < s.b ∧ s.K < s.b^2 := by
  unfold b
  constructor <;> nlinarith [s.big]

/-- q is the inverse mass in Planck units. -/
structure Ready (q : ℝ) : Prop where
  small : q ∈ Ioc (0:ℝ) 1
  radius : s.X q ≤ 1
  factor : s.D^3*(s.X q)^2 ≤ 1
  principal : s.D^3*q ≤ s.c
  error : 6*s.D^3*q ≤ s.k
  lapse : s.D*q ≤ 1/2
  guard : s.b*s.X q < 1/4

theorem cofinal : ∀ᶠ q in 𝓝[>] (0:ℝ), s.Ready q := by
  have cont {f : ℝ → ℝ} {a : ℝ} (hf : Continuous f) (h : f 0 < a) :
      ∀ᶠ z in 𝓝[>] (0:ℝ), f z < a :=
    (hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds h)
  have hc : Continuous s.X := (continuous_const.mul continuous_id).div_const _
  have hx : s.X 0 = 0 := by simp [X,δ]
  filter_upwards [self_mem_nhdsWithin,cont (a:=1) continuous_id zero_lt_one,
    cont (a:=1) hc (by rw [hx]; norm_num),
    cont (a:=1) (continuous_const (y:=s.D^3) |>.mul (hc.pow 2)) (by simp [hx]),
    cont (a:=s.c) (f:=fun q => s.D^3*q) (by fun_prop) (by simpa using s.cp),
    cont (a:=s.k) (f:=fun q => 6*s.D^3*q) (by fun_prop) (by simpa using s.kp),
    cont (a:=1/2) (f:=fun q => s.D*q) (by fun_prop) (by norm_num),
    cont (a:=1/4) ((continuous_const (y:=s.b)).mul hc) (by simp [hx])]
    with q h h₁ h₂ h₃ h₄ h₅ h₆ h₇
  exact ⟨⟨h,h₁.le⟩,h₂.le,h₃.le,h₄.le,h₅.le,h₆.le,h₇⟩

end Data

#print axioms Data.dp
#print axioms Data.cube
#print axioms Data.cp
#print axioms Data.kp
#print axioms Data.big
#print axioms Data.speed
#print axioms Data.cofinal
end SixBirdsBH.Closure.Smoothness.UnifiedFourD.Fermi
