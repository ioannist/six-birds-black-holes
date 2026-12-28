import SixBirdsBH.Singularity.MatchedSourceWeylPrice

noncomputable section
namespace SixBirdsBH.Singularity.MatchedSource
open scoped Matrix BigOperators Topology
open MatchedHistory MatchedHistoryCoframeAndStock Filter Set
set_option maxHeartbeats 1300000

namespace Weyl

/-- All time derivatives are in the area chart (ρ held fixed).
The static jets are evaluated at the moving *seed* radius. -/
structure Motion where
  ρ : ℝ
  v : ℝ
  x : ℝ → ℝ
  c : ℝ → ℝ
  d : ℝ → ℝ
  a : ℝ → ℝ
  b : ℝ → ℝ
  H : ℝ
  ν : ℝ
  E : ℝ → ℝ
  m : ℝ → ℝ
  A : ℝ
  D : ℝ
  positive : 1 ≤ ρ
  seed : 0 < x v
  cold : c v ≤ 0
  flat : d v ≤ 0
  move : DifferentiableAt ℝ x v
  held : ∀ᶠ t in 𝓝 v, x t+c t*(x t)⁻¹+d t*((x t)⁻¹)^2 = ρ
  dc : HasDerivAt c (a v) v
  dd : HasDerivAt d (b v) v
  da : HasDerivAt a (-H) v
  db : HasDerivAt b (2*a v-ν) v
  mass : HasDerivAt m (A*(x v)⁻¹) (x v)
  lapse : HasDerivAt E (-D*((x v)⁻¹)^2*E (x v)) (x v)

namespace Motion
variable (p : Motion)
def u := p.ρ⁻¹
def y (z : ℝ) := (p.x z)⁻¹
def Ω := p.ρ*p.y p.v
def J := 1-p.c p.v*(p.y p.v)^2-2*p.d p.v*(p.y p.v)^3
def X := -(p.a p.v*p.Ω+p.b p.v*p.u*p.Ω^2)*p.J⁻¹
def Y := -p.X*p.Ω^2
def P := p.c p.v*p.Ω^2+p.d p.v*p.u*p.Ω^3
def Q := -(2*p.c p.v*p.Ω+3*p.d p.v*p.u*p.Ω^2)
def S := -2*p.a p.v*p.u*p.P-2*p.c p.v*p.u*p.Y-3*p.b p.v*p.Ω^2-
  6*p.d p.v*p.u^2*p.Ω*p.Y
def F := -2*(p.A*p.Ω^2*p.X+p.m (p.x p.v)*p.Y)
def V := -p.D*p.Ω^2*p.E (p.x p.v)*p.X*p.u
def G := (p.E (p.x p.v)-1)*p.ρ
def C (z : ℝ) := compactness (p.m (p.x z)) (p.y z)
def q (z : ℝ) := ratio p.u (p.c z) (p.d z) (p.y z)
def actual (z : ℝ) := measured p.ρ (p.C z) (p.q z) (p.E (p.x z)) (p.a z) (p.b z) (p.y z)
def box : Box := ![p.u,p.y p.v,p.c p.v,p.d p.v,p.a p.v,p.b p.v,p.m (p.x p.v),
  p.A,p.D,p.H,p.ν,p.Ω,p.J⁻¹,p.E (p.x p.v),p.G]

theorem pos : 0 < p.ρ := by linarith [p.positive]
theorem one : p.ρ*p.u = 1 := mul_inv_cancel₀ p.pos.ne'
theorem y₀ : 0 < p.y p.v := inv_pos.mpr p.seed

theorem lower : 1 ≤ p.J := by
  unfold J
  linarith only [mul_nonpos_of_nonpos_of_nonneg p.cold (sq_nonneg (p.y p.v)),
    mul_nonpos_of_nonpos_of_nonneg p.flat (pow_pos p.y₀ 3).le]

theorem order : p.ρ ≤ p.x p.v := by
  have he := p.held.self_of_nhds
  change p.x p.v + p.c p.v*p.y p.v + p.d p.v*(p.y p.v)^2 = p.ρ at he
  linarith only [he,mul_nonpos_of_nonpos_of_nonneg p.cold p.y₀.le,
    mul_nonpos_of_nonpos_of_nonneg p.flat (sq_nonneg (p.y p.v))]

theorem change : p.y p.v = p.u*p.Ω := by rw [Ω,← mul_assoc,mul_comm p.u,p.one,one_mul]

theorem area : p.Ω = 1+p.c p.v*(p.y p.v)^2+p.d p.v*(p.y p.v)^3 := by
  have he := p.held.self_of_nhds
  have hp := p.seed
  unfold Ω y
  rw [← he]
  field_simp

theorem gap : p.y p.v = p.u+p.u^3*p.P := by
  have hh := p.area
  rw [p.change] at hh
  rw [p.change,P]
  linear_combination p.u*hh

end Motion
end Weyl

#print axioms Weyl.Motion.pos
#print axioms Weyl.Motion.one
#print axioms Weyl.Motion.y₀
#print axioms Weyl.Motion.lower
#print axioms Weyl.Motion.order
#print axioms Weyl.Motion.change
#print axioms Weyl.Motion.area
#print axioms Weyl.Motion.gap
end SixBirdsBH.Singularity.MatchedSource
