import SixBirdsBH.Replica.Gravitational.WallOrbitReturn

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.WallInverse
open Filter MeasureTheory MeasureTheory.Measure Set Real
open scoped ENNReal Topology Interval
set_option maxHeartbeats 650000

open BohrThermalEmissionContinuumReturn BohrBeyEquilibrium
variable {lam : ℝ} {f g : ℝ → ℝ}

open BohrSpectralQuantiles
variable {D : ℕ} {a b C K : ℝ} (hl : 0 < lam) (hd : 0 < D)

variable {X : Fin D → ℝ}

variable {V v : ℝ → ℝ}

open BohrBeyRigidity

variable (bey : BeyTheorem24)

variable {x x' y y' A B U L r m : ℝ} {Y : Fin D → ℝ}
  {F G : ℝ → ℝ → ℝ} {R : ℕ → ℝ → ℝ → ℝ}

/-- Only first-coordinate moduli are needed to price a signed mode. -/
structure PairLip (b K : ℝ) (F : ℝ → ℝ → ℝ) : Prop where
  nn : 0 ≤ K
  size : ∀ x, |x| ≤ b → ∀ y, |y| ≤ b → |F x y| ≤ K
  move : ∀ x, |x| ≤ b → ∀ y, |y| ≤ b → ∀ x', |x'| ≤ b → ∀ y', |y'| ≤ b →
    |F x y - F x' y'| ≤ K*(|x-x'|+|y-y'|)

theorem Kink.pair_lip (h : Kink b K F) : PairLip b K F := by
  refine ⟨h.nn,h.size,?_⟩
  intro x hx y hy x' hx' y' hy'
  rw [mul_add]
  exact (abs_sub_le _ (F x' y) _).trans (add_le_add
    (h.first y hy x hx x' hx') (h.last x' hx' y hy y' hy'))

theorem PairLip.swap (h : PairLip b K F) : PairLip b K (fun x y => F y x) := by
  refine ⟨h.nn,fun x hx y hy => h.size y hy x hx,?_⟩
  intro x hx y hy x' hx' y' hy'
  rw [add_comm]
  exact h.move y hy x hx y' hy' x' hx'

structure WindControl (lam b : ℝ) (R : ℕ → ℝ → ℝ → ℝ) (P : ℕ → ℝ) : Prop where
  meas : ∀ n, Measurable (Function.uncurry (R n))
  bound : ∀ n, PairLip b (P n) (R n)
  prices : Summable (fun n => P n * level lam n)

def windTerm (lam : ℝ) (R : ℕ → ℝ → ℝ → ℝ) (x y : ℝ) (n : ℕ) (X : Fin D → ℝ) :=
  R n x y * clipped lam n X

def wind (lam : ℝ) (R : ℕ → ℝ → ℝ → ℝ) (X : Fin D → ℝ) (x y : ℝ) :=
  (D:ℝ)⁻¹ * ∑' n, windTerm lam R x y n X

#print axioms PairLip
#print axioms Kink.pair_lip
#print axioms PairLip.swap
#print axioms WindControl
#print axioms windTerm
#print axioms wind
end SixBirdsBH.Replica.Gravitational.WallInverse
