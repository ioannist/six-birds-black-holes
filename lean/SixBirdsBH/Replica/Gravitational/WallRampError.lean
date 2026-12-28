import SixBirdsBH.Replica.Gravitational.WallRampShared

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

theorem price_first (h : Continuous (Function.uncurry F)) (k : Continuous (Function.uncurry G)) :
    shared X F G - target hl F G =
      delta hl X (prime hl F G) + leftover hl X F G := by
  have hc : Continuous (traceRow hl F) := (on_q hl).cont h
  have hd : Continuous (traceRow hl G) := (on_q hl).cont k
  have he : Continuous (center hl F G) := hc.mul hd
  have hu := adjoint_cont hl h hd
  have hv := adjoint_cont hl k hc
  have hs : Continuous (fun x => center hl F G x + adjointRow hl F (traceRow hl G) x) :=
    he.add hu
  rw [four_terms hl]
  unfold prime leftover crossTerm target
  rw [delta_add hl X hs hv,delta_add hl X he hu,
    ←pert_swap hl h hd,←pert_swap hl k hc]
  simp only [delta,pert,prob]
  ring

include hd hab hX hx hM hr

theorem Kink.cross (h : Kink b A F) (k : Kink b B G) :
    |crossTerm hl X F G| ≤ 2*A*B*(toll lam M r D)^2 := by
  have hf := h.perturb hl hd hab hX hx hM hr
  have hg := k.trace hl hab
  exact (pay hl hd hx hM hr (hf.mul hg) hab hX).trans_eq (by ring)

theorem Kink.both (h : Kink b A F) (k : Kink b B G) :
    |sample X (fun x => pert hl X F x * pert hl X G x)| ≤ A*B*(toll lam M r D)^2 := by
  have hf := h.perturb hl hd hab hX hx hM hr
  have hg := k.perturb hl hd hab hX hx hM hr
  refine sample_price hd fun i => ?_
  exact (price_mul (hf.size _ (hX i)) (hg.size _ (hX i))).trans_eq (by ring)

theorem Kink.rest (h : Kink b A F) (k : Kink b B G) :
    |shared X F G - target hl F G - delta hl X (prime hl F G)| ≤
      5*A*B*(toll lam M r D)^2 := by
  rw [price_first hl h.cont k.cont,add_sub_cancel_left]
  exact (price_add (price_add (h.cross hl hd hab hX hx hM hr k)
    (k.cross hl hd hab hX hx hM hr h)) (h.both hl hd hab hX hx hM hr k)).trans_eq (by ring)

#print axioms price_first
#print axioms Kink.cross
#print axioms Kink.both
#print axioms Kink.rest
end SixBirdsBH.Replica.Gravitational.WallInverse
