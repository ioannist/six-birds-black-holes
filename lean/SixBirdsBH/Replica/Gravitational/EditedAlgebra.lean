import SixBirdsBH.Replica.Gravitational.EditedObserve
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.MarkedLimit.Edited
open Matrix Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Matrix BigOperators Matrix.Norms.L2Operator
set_option maxHeartbeats 960000
open SoftClock TwinRecord HardRecord BohrSpectralQuantiles BohrBeyEquilibrium BohrThermalEmissionContinuumReturn BohrBeyRigidity
variable {l a C β lo hi Φ M K L q g Ω T F S : ℝ} {D : ℕ}
variable {W : Type*} [MeasurableSpace W]

open SourceLimit
variable {n : ℕ → ℕ} {δ ε η r : ℝ} {k m : ℕ}
variable {H : Type*} [MetricSpace H] [CompactSpace H]
open RecordKernel
variable {R : ℝ} {j : ℕ}


/-- Finite sums of tilted history probes. Each summand invokes the
already proved tape comparison at a single nonnegative shifted inverse
temperature, on the same Hamiltonian. -/
inductive Span : C(Memory R k,ℝ) → Prop
| atom {u : ℝ} (hu : 0 ≤ u) {A : ℝ≥0} {f : C(History R k,ℝ)}
    (hf : LipschitzWith A f) : Span (probe u f)
| add {f g : C(Memory R k,ℝ)} (hf : Span f) (hg : Span g) : Span (f + g)

theorem lip_mul {A B : ℝ≥0} {f g : C(H,ℝ)}
    (hf : LipschitzWith A f) (hg : LipschitzWith B g) :
    LipschitzWith (A*‖g‖₊ + B*‖f‖₊) ⇑(f*g) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  have h := hf.dist_le_mul x y
  have t := hg.dist_le_mul x y
  rw [Real.dist_eq] at h t ⊢
  simp only [ContinuousMap.mul_apply,NNReal.coe_add,NNReal.coe_mul,coe_nnnorm]
  rw [show f x*g x - f y*g y = (f x-f y)*g x + (g x-g y)*f y by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,add_mul,mul_right_comm (A:ℝ),mul_right_comm (B:ℝ)]
  exact add_le_add (mul_le_mul h (g.norm_coe_le_norm _) (abs_nonneg _) (by positivity))
    (mul_le_mul t (f.norm_coe_le_norm _) (abs_nonneg _) (by positivity))

theorem probe_mul {f g : C(History R k,ℝ)} (u v : ℝ) :
    probe u f * probe v g = probe (u+v) (f*g) := by
  ext x
  simp only [ContinuousMap.mul_apply,probe,ContinuousMap.coe_mk]
  rw [add_mul,neg_add,Real.exp_add]
  ring

theorem Span.mul {f g : C(Memory R k,ℝ)} (hf : Span f) (hg : Span g) :
    Span (f*g) := by
  induction hf with
  | atom hu h =>
    induction hg with
    | atom hv t =>
      rw [probe_mul]
      exact Span.atom (add_nonneg hu hv) (lip_mul h t)
    | add _ _ h₁ h₂ =>
      rw [mul_add]
      exact .add h₁ h₂
  | add _ _ h₁ h₂ =>
    rw [add_mul]
    exact .add h₁ h₂

theorem const_span (a : ℝ) : Span (ContinuousMap.const (Memory R k) a) := by
  have he : ContinuousMap.const (Memory R k) a =
      probe 0 (ContinuousMap.const (History R k) a) := by ext; simp [probe]
  rw [he]
  exact Span.atom le_rfl (LipschitzWith.const _)

def probes (R : ℝ) (k : ℕ) : Subalgebra ℝ C(Memory R k,ℝ) where
  carrier := {f | Span f}
  mul_mem' := Span.mul
  add_mem' := Span.add
  algebraMap_mem' := const_span

#print axioms lip_mul
#print axioms probe_mul
#print axioms Span.mul
#print axioms const_span
#print axioms probes
end SixBirdsBH.Replica.Gravitational.MarkedLimit.Edited
