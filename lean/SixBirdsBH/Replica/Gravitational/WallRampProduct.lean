import SixBirdsBH.Replica.Gravitational.WallRampBills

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

theorem zig_mul (F G : ℝ → ℝ → ℝ) (x x' y y' : ℝ) :
    zig (fun u v => F u v * G u v) x x' y y' =
     (F x y * zig G x x' y y' + (F x y - F x' y)*(G x' y - G x' y')) +
     ((F x y - F x y')*(G x y' - G x' y') + zig F x x' y y'*G x' y') := by
  unfold zig
  ring

theorem Kink.mul (h : Kink b A F) (k : Kink b B G) :
    Kink b (4*A*B) (fun u v => F u v * G u v) := by
  have hn := mul_nonneg h.nn k.nn
  have he : 2*A*B ≤ 4*A*B := by linarith
  refine ⟨h.cont.mul k.cont,by linarith,?_,?_,?_,?_⟩
  · intro x hx y hy
    exact (price_mul (h.size x hx y hy) (k.size x hx y hy)).trans (by linarith)
  · intro y hy
    exact lip_enlarge (product_lip (h.first y hy) (k.first y hy)
      (fun x hx => h.size x hx y hy) (fun x hx => k.size x hx y hy)) he
  · intro x hx
    exact lip_enlarge (product_lip (h.last x hx) (k.last x hx) (h.size x hx) (k.size x hx)) he
  · intro x hx x' hx' ho y hy y' hy'
    rw [zig_mul]
    let r := turn x x' y - turn x x' y'
    have h₁ := price_mul (h.size x hx y hy) (k.mixed x hx x' hx' ho y hy y' hy')
    have h₂ := price_rect (h.first y hy x hx x' hx') (k.last x' hx' y hy y' hy') h.nn k.nn r
    have h₃ := price_rect (h.last x hx y hy y' hy') (k.first y' hy' x hx x' hx') h.nn k.nn r
    have h₄ := price_mul (h.mixed x hx x' hx' ho y hy y' hy') (k.size x' hx' y' hy')
    exact (price_add (price_add h₁ h₂) (price_add h₃ h₄)).trans_eq (by unfold r;ring)

#print axioms zig_mul
#print axioms Kink.mul
end SixBirdsBH.Replica.Gravitational.WallInverse
