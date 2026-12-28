import SixBirdsBH.Replica.Gravitational.WallRampProduct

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

variable (hab : bohrRawRadius lam ≤ b) (hX : ∀ i, |X i| ≤ b)
  (hx : close hl X r) (hM : ceiling lam M) (hr : 0 ≤ r)

structure Row (b K : ℝ) (f : ℝ → ℝ) : Prop where
  cont : Continuous f
  nn : 0 ≤ K
  size : ∀ x, |x| ≤ b → |f x| ≤ K
  lip : Lip b K f

theorem Row.mul (hf : Row b A f) (hg : Row b B g) : Row b (2*A*B) (fun x => f x * g x) := by
  have hn := mul_nonneg hf.nn hg.nn
  exact ⟨hf.cont.mul hg.cont,by linarith,fun x hx =>
    (price_mul (hf.size x hx) (hg.size x hx)).trans (by linarith),
    product_lip hf.lip hg.lip hf.size hg.size⟩

def toll (lam M r : ℝ) (D : ℕ) :=
  r + 2*bohrRawRadius lam*(D:ℝ)⁻¹ + (M*(2*r)+2*(D:ℝ)⁻¹)

include hd hx hM hr

theorem cost_toll :
    cost hl X ≤ toll lam M r D :=
  (close_cost hl hx hd).trans (le_add_of_nonneg_right
    (add_nonneg (mul_nonneg hM.1 (by positivity)) (by positivity)))

theorem pay (hf : Row b K f) (hab : bohrRawRadius lam ≤ b) (hX : ∀ i, |X i| ≤ b) :
    |delta hl X f| ≤ K * toll lam M r D :=
  (transport hl hd hab hX hf.cont hf.nn hf.lip).trans
    (mul_le_mul_of_nonneg_left (cost_toll hl hd hx hM hr) hf.nn)

include hab hX

theorem Kink.ordered (h : Kink b K F)
    (hu : |x| ≤ b) (hv : |x'| ≤ b) (ho : x ≤ x') :
    |delta hl X (F x) - delta hl X (F x')| ≤ K*toll lam M r D*|x-x'| := by
  have hn := h.nn
  rw [←delta_sub hl _ (left h.cont _) (left h.cont _)]
  have he := ramp_transport hl hd hab hX hx hM hr (turn_cont x x') (turn_mono ho) (turn_range ho)
    (f := fun y => F x y - F x' y) ((left h.cont x).sub (left h.cont x'))
    (K := K*|x-x'|) (by positivity) hn
    (fun y hy z hz => (h.mixed x hu x' hv ho y hy z hz).trans_eq (by ring))
  refine he.trans ((add_le_add (mul_le_mul_of_nonneg_left
    (close_cost hl hx hd) (by positivity)) le_rfl).trans_eq ?_)
  unfold toll
  ring

#print axioms Row
#print axioms Row.mul
#print axioms toll
#print axioms cost_toll
#print axioms pay
#print axioms Kink.ordered
end SixBirdsBH.Replica.Gravitational.WallInverse
