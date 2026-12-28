import SixBirdsBH.Replica.Gravitational.PinchSymmetry

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.Pinch
open Filter MeasureTheory
open scoped BigOperators Topology
set_option maxHeartbeats 620000


variable {c n k m d : ℕ} {l q r : ℝ} {a b t : Fin c} {Q : Fin c → Fin c → ℝ}
open Polynomial

variable {p u v f g y : ℝ[X]}

variable (hq : q ∈ Set.Icc (0:ℝ) 1)

include hq in
theorem evaluate (hu : Project q u f) (hv : Project q v g) (p : ℝ[X]) :
    link q u v (bc p) (cb p) = state q (onA (g*p*f*p)) := by
  have he : link q u v (bc p) (cb p) =
      state q (cc u * (onA p * bb v * onA p)) := by
    have hh := cyclic hq (Sym B * onA p) (cc u * onA p * Sym B * onA v)
    simpa only [link,bc,cb,cc,bb,both,mul_assoc] using hh
  have hb : bb v ∈ plain Cc := mul_mem (mul_mem
    (present (by decide : B ≠ Cc)) (allowed' v)) (present (by decide : B ≠ Cc))
  have hc : state q (cc u * (onA p * bb v * onA p)) =
      state q (onA f * (onA p * bb v * onA p)) :=
    partner hu _ (mul_mem (mul_mem (allowed' _) hb) (allowed' _))
  have hz : state q (bb v * (onA p * onA f * onA p)) =
      state q (onA g * (onA p * onA f * onA p)) :=
    hv _ (mul_mem (mul_mem (allowed _) (allowed _)) (allowed _))
  rw [he,hc]
  have hr := cyclic hq (onA f * onA p) (bb v * onA p)
  simp only [map_mul,mul_assoc] at hr hz ⊢
  exact hr.trans hz

include hq in
theorem nesting (hp : Project q p y) (hu : Project q u f) (hv : Project q v g) :
    2 * form q (error p y) u v + form q (skew p) u v =
      4 * state q (onA (g*p*f*p)) := by
  rw [double hq hp,evaluate hq hu hv]

#print axioms evaluate
#print axioms nesting
end SixBirdsBH.Replica.Gravitational.Pinch
