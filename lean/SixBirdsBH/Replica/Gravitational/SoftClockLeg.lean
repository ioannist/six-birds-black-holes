import SixBirdsBH.Replica.Gravitational.SoftClockRadial

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.SoftClock
open Matrix Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Matrix BigOperators
set_option maxHeartbeats 320000

open Real

/-- Real elementary normalization of the complete fixed-neck transform, at u>0. -/
def rho (u : ℝ) := u*sinh (2*π*u)/π^2
def jacobiLeg (u : ℝ) := √(((1+(2*u)^2)*π*(2*u)/sinh (2*π*u))/6)
def geom (b : ℝ) := sinh (b/4)^4 / cosh (b/4)^2
def legged (u b : ℝ) := π / √6 *
    (sin (u*b)*cosh (b/2) - 2*u*cos (u*b)*sinh (b/2)) /
    (sinh (b/4)^3*sinh (2*π*u))
def jacobi (u b : ℝ) := legged u b / jacobiLeg u

def sinWeight (u : ℝ) := 1 / √(1+(2*u)^2)
def cosWeight (u : ℝ) := 2*u / √(1+(2*u)^2)
def amplitude := 2 / √(2*π)

theorem rho_pos {u : ℝ} (hu : 0 < u) : 0 < rho u := by
  have hh := sinh_pos_iff.mpr (by positivity : 0 < 2*π*u)
  unfold rho
  positivity

theorem leg_cancel {u : ℝ} (hu : 0 < u) :
    √(rho u)*π / (√6*jacobiLeg u*sinh (2*π*u)) = 1/(√(2*π)*√(1+(2*u)^2)) := by
  have hs := sinh_pos_iff.mpr (by positivity : 0 < 2*π*u)
  have he : 0 < 1+(2*u)^2 := by positivity
  have hr := rho_pos hu
  have hm : 0 < (1+(2*u)^2)*π*(2*u)/sinh (2*π*u)/6 := by positivity
  unfold jacobiLeg
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [div_pow,mul_pow,Real.sq_sqrt hr.le,mul_pow,mul_pow,Real.sq_sqrt hm.le,
    Real.sq_sqrt (by positivity : (0:ℝ) ≤ 6),div_pow,mul_pow (√(2*π)) (√(1+(2*u)^2)),
    Real.sq_sqrt he.le,
    Real.sq_sqrt (by positivity : 0 ≤ 2*π)]
  unfold rho
  field_simp
  <;> ring

theorem geom_cancel {b : ℝ} (hb : 0 < b) :
    √(geom b) / sinh (b/4)^3 = 2 / sinh (b/2) := by
  have hs := sinh_pos_iff.mpr (by positivity : 0 < b/4)
  have hc := cosh_pos (b/4)
  have he : √(geom b) = sinh (b/4)^2 / cosh (b/4) := by
    rw [geom,show (4:ℕ) = 2*2 by decide,pow_mul,← div_pow,Real.sqrt_sq (by positivity)]
  have hs' : sinh (b/2) = 2*sinh (b/4)*cosh (b/4) := by
    rw [← sinh_two_mul]
    congr 1
    ring
  rw [he,hs']
  field_simp

theorem weighted_jacobi {u b : ℝ} (hu : 0 < u) (hb : 0 < b) :
    √(rho u)*√(geom b)*jacobi u b =
      amplitude * (cotan (b/2) * (sin (u*b)*sinWeight u) - cos (u*b)*cosWeight u) := by
  have hs := sinh_pos_iff.mpr (half_pos hb)
  calc
    _ = √(rho u)*π / (√6*jacobiLeg u*sinh (2*π*u)) * (√(geom b) / sinh (b/4)^3) *
        (sin (u*b)*cosh (b/2) - 2*u*cos (u*b)*sinh (b/2)) := by
      unfold jacobi legged
      simp only [div_eq_mul_inv,_root_.mul_inv_rev]
      ring
    _ = _ := by
      rw [leg_cancel hu,geom_cancel hb]
      unfold amplitude sinWeight cosWeight cotan
      have he : 0 < √(1+(2*u)^2) := by positivity
      field_simp

#print axioms rho_pos
#print axioms leg_cancel
#print axioms geom_cancel
#print axioms weighted_jacobi
end SixBirdsBH.Replica.Gravitational.SoftClock
