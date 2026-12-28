import SixBirdsBH.Replica.Gravitational.ThermalMarkPolynomial
import SixBirdsBH.Replica.Gravitational.ThermalMarkAverage

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.ThermalMark
open SixBirdsBH.Access.ThermalCoolingHeralded SixBirdsQGGR SixBirdsBH.Replica.Scrambling Filter MeasureTheory Real
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology InnerProductSpace Kronecker ENNReal NNReal
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1300000
open scoped ComplexConjugate
variable {μ t T δ ε : ℝ} {D n : ℕ}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

namespace Bands
variable (b : Bands H) {x : H}

def step (x : H) : ℕ → H
  | 0 => x
  | n+1 => b.S (step x n)

theorem climbs (hx : x ∈ b.cap D) (n : ℕ) : b.step x n ∈ b.cap (D+n) := by
  induction n with
  | zero => exact hx
  | succ n ih => exact b.shifted ih

theorem cost (hx : x ∈ b.cap D) (h : b.Flat (D+n) 1) :
    ‖b.step x n‖ ≤ 4^n * ‖x‖ := by
  induction n with
  | zero => simp [step]
  | succ n ih =>
    have hh : b.Flat (D+n) 1 := fun i hi => h i (by omega)
    rw [step,pow_succ',mul_assoc]
    exact (b.bounded (b.climbs hx n) hh).trans (mul_le_mul_of_nonneg_left (ih hh) (by norm_num))

end Bands

/-- Bounded spectral calculus of S², with any unitary polar completion W.
Only exact identities, including the identity on the kernel of S. -/
structure Polar (b : Bands H) where
  W : H →ₗ[ℂ] H
  iso : ∀ x, ‖W x‖ = ‖x‖
  law : H → Measure ℝ
  pos : ∀ x, ∀ᵐ t ∂(law x), 0 ≤ t
  mom : ∀ x (k : ℕ), Integrable (fun t => t^k) (law x) ∧
                         (∫ t, t^k ∂(law x)) = ‖b.step x k‖^2
  act : Polynomial ℝ → H → H
  plus : ∀ p q x, act (p+q) x = act p x + act q x
  mono : ∀ (k : ℕ) a x, act (Polynomial.monomial k a) x = a • b.step x (2*k)
  calc_sq : ∀ (p : Polynomial ℝ) x, Integrable (fun t => (√t - p.eval t)^2) (law x) ∧
    ‖W (b.S x) - act p x‖^2 = ∫ t, (√t - p.eval t)^2 ∂(law x)

namespace Polar
variable {b : Bands H} {x : H} {p : Polynomial ℝ}
variable (a : Polar b)

/-- A fixed-degree approximation even when ‖S‖ is unbounded in the family.
Every power used here is applied to an actual finite-grade vector. -/
theorem approx (hx : x ∈ b.cap D) (h : b.Flat (D+n) 1)
    (hp : Envelope p n ε) (he : 0 ≤ ε) :
    ‖a.W (b.S x) - a.act p x‖ ≤ 2*ε*‖x‖ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  have hc := (a.mom x 0).1.const_mul (ε^2)
  have hd := (a.mom x n).1.const_mul (ε^2/16^n)
  have hu := integral_mono_ae (a.calc_sq p x).1 (hc.add hd)
    (show ∀ᵐ t ∂a.law x, (√t - p.eval t)^2 ≤ ε^2*t^0 + ε^2/16^n*t^n from
      (a.pos x).mono fun t ht => by simpa using hp t ht)
  rw [(a.calc_sq p x).2]
  apply hu.trans
  simp only [Pi.add_apply]
  rw [integral_add hc hd,integral_const_mul,integral_const_mul,(a.mom x 0).2,
    (a.mom x n).2, Bands.step]
  have hv := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (b.cost hx h) 2)
    (show 0 ≤ ε^2 / 16^n by positivity)
  rw [mul_pow,← pow_mul,mul_comm n, pow_mul,show (4:ℝ)^2=16 by norm_num,
    ← mul_assoc,div_mul_cancel₀ _ (by positivity)] at hv
  nlinarith [sq_nonneg (ε*‖x‖)]
end Polar

#print axioms Bands.step
#print axioms Bands.climbs
#print axioms Bands.cost
#print axioms Polar.approx
end SixBirdsBH.Replica.Gravitational.ThermalMark
