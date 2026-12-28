import SixBirdsBH.Replica.Gravitational.ThermalOrdinaryShort
import SixBirdsBH.Replica.Gravitational.ThermalOrdinaryMemory

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.ThermalOrdinary
open SixBirdsBH.Access.ThermalCoolingHeralded SixBirdsQGGR SixBirdsBH.Replica.Scrambling Filter MeasureTheory Real
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology InnerProductSpace Kronecker ENNReal NNReal
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1300000
open scoped ComplexConjugate
open ThermalMark ThermalWindow
variable {x y u h s a b d φ κ β C R q : ℝ}
variable {μ t T δ ε : ℝ} {n : ℕ}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

namespace Row
variable (w : Row H F q)

def sigma (s : ℝ) (x : H) := ∫ r in Set.Ioi (0:ℝ), ohm r • w.free s x r

theorem sigma_norm (s : ℝ) (x : H) : ‖w.sigma s x‖ ≤ π * ‖x‖ :=
  weighted_norm _ (w.free_norm s x)

theorem equation (hst : s ≤ T) (x : H) : w.D T s x =
    q^2 • ∫ r in Set.Ioc 0 (T-s), ohm r • w.kept T s x r := by
  rw [D,w.ccr _ _ hst,smul_smul]
  have h : Complex.I*q * (-Complex.I*q) = ((q^2:ℝ):ℂ) := by
    push_cast
    rw [show Complex.I*q * (-Complex.I*q) = -(Complex.I*Complex.I)* (q:ℂ)^2 by ring,
      Complex.I_mul_I];ring
  rw [h,Complex.coe_smul];rfl

theorem approximation [CompleteSpace H] (hr : 0 < R) (hu : R ≤ T-s) (x : H) (hx : ‖x‖ ≤ 1) :
    ‖w.D T s x - q^2 • w.M T s (w.sigma s x)‖ ≤ q^2 * toll q R := by
  have hn := weighted (w.free s x) (w.bareCont s (w.b s x)) (w.free_norm s x)
  rw [w.equation (by linarith),←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),
    sigma,← (w.M T s).integral_comp_comm hn.integrableOn]
  simp_rw [map_smul]
  exact mul_le_mul_of_nonneg_left (cutoff w.pos hr hu (w.kept T s x) (fun r => w.M T s (w.free s x r))
    (w.cont T s (w.b s x)) ((w.M T s).continuous.comp (w.bareCont s (w.b s x)))
    (fun r => (w.kept_norm _ _ _ _).trans hx)
    (fun r => (w.contract _ _ _).trans ((w.free_norm _ _ _).trans hx))
    (fun _ hr => w.compare T s x hx hr)) (sq_nonneg _)

end Row

#print axioms Row.sigma
#print axioms Row.sigma_norm
#print axioms Row.equation
#print axioms Row.approximation
end SixBirdsBH.Replica.Gravitational.ThermalOrdinary
