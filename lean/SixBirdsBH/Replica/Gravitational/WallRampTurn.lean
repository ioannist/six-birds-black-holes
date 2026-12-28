import SixBirdsBH.Replica.Gravitational.WallRampTransport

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

variable {r M L : ℝ} {ψ : ℝ → ℝ}

variable {x x' y y' : ℝ} {F G : ℝ → ℝ → ℝ} {A B : ℝ}

def rise (x y : ℝ) := max (y-x) 0
def fall (x y : ℝ) := max (x-y) 0
def turn (x x' y : ℝ) := rise x y - rise x' y

theorem turn_mono (h : x ≤ x') : Monotone (turn x x') := by
  intro u v huv
  unfold turn rise
  grind

theorem turn_cont (x x' : ℝ) : Continuous (turn x x') := by unfold turn rise;fun_prop

theorem turn_range (h : x ≤ x') (y : ℝ) : turn x x' y ∈ Icc 0 |x-x'| := by
  rw [abs_of_nonpos (sub_nonpos.mpr h)]
  unfold turn rise
  exact mem_Icc.mpr (by grind)

theorem fall_eq (x y : ℝ) : fall x y = rise x y + (x-y) := by
  unfold fall rise
  grind

def zig (F : ℝ → ℝ → ℝ) (x x' y y' : ℝ) :=
  (F x y - F x' y) - (F x y' - F x' y')

structure Kink (b K : ℝ) (F : ℝ → ℝ → ℝ) : Prop where
  cont : Continuous (Function.uncurry F)
  nn : 0 ≤ K
  size : ∀ x, |x| ≤ b → ∀ y, |y| ≤ b → |F x y| ≤ K
  first : ∀ y, |y| ≤ b → Lip b K (fun x => F x y)
  last : ∀ x, |x| ≤ b → Lip b K (F x)
  mixed : ∀ x, |x| ≤ b → ∀ x', |x'| ≤ b → x ≤ x' → ∀ y, |y| ≤ b → ∀ y', |y'| ≤ b →
    |zig F x x' y y'| ≤ K*(|x-x'| * |y-y'|+|turn x x' y - turn x x' y'|)

theorem turn_price (y y' : ℝ) (h : 1 ≤ K) (x x' : ℝ) :
    |turn x x' y - turn x x' y'| ≤ K*(|x-x'| * |y-y'|+|turn x x' y - turn x x' y'|) :=
  (le_add_of_nonneg_left (mul_nonneg (abs_nonneg _) (abs_nonneg _))).trans
    (le_mul_of_one_le_left (by positivity) h)

#print axioms rise
#print axioms fall
#print axioms turn
#print axioms turn_mono
#print axioms turn_cont
#print axioms turn_range
#print axioms fall_eq
#print axioms zig
#print axioms Kink
#print axioms turn_price
end SixBirdsBH.Replica.Gravitational.WallInverse
