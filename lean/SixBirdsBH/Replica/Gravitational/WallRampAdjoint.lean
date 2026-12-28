import SixBirdsBH.Replica.Gravitational.WallRampTrace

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

def insideRow (X : Fin D → ℝ) (F : ℝ → ℝ → ℝ) (x : ℝ) := sample X (F x)
def adjointRow (F : ℝ → ℝ → ℝ) (f : ℝ → ℝ) (y : ℝ) := ∫ x, F x y * f x ∂prob hl

theorem adjoint_cont (hc : Continuous (Function.uncurry F)) (hf : Continuous f) :
    Continuous (adjointRow hl F f) :=
  (on_q hl).cont (F := fun y x => F x y * f x)
    ((hc.comp continuous_swap).mul (hf.comp continuous_snd))

theorem sample_swap (hc : Continuous (Function.uncurry F)) (hf : Continuous f) :
    (∫ x, insideRow X F x * f x ∂prob hl) = sample X (adjointRow hl F f) := by
  simp only [insideRow,sample,adjointRow,mul_assoc,Finset.sum_mul]
  rw [integral_const_mul,integral_finset_sum _ (f := fun i x => F x (X i)*f x)
    (fun i _ => (on_q hl).int ((right hc _).mul hf))]

theorem q_swap_weight (hc : Continuous (Function.uncurry F)) (hf : Continuous f) :
    (∫ x, traceRow hl F x * f x ∂prob hl) = ∫ y, adjointRow hl F f y ∂prob hl := by
  simp only [traceRow,←integral_mul_const,adjointRow]
  exact (on_q hl).swap (on_q hl) (F := fun x y => F x y * f x)
    (hc.mul (hf.comp continuous_fst))

theorem pert_swap (hc : Continuous (Function.uncurry F)) (hf : Continuous f) :
    (∫ x, pert hl X F x * f x ∂prob hl) = delta hl X (adjointRow hl F f) := by
  have ha : Continuous (insideRow X F) :=
    continuous_const.mul (continuous_finset_sum _ fun i _ => right hc (X i))
  have hb : Continuous (traceRow hl F) := (on_q hl).cont hc
  change (∫ x, (insideRow X F x-traceRow hl F x)*f x ∂prob hl) = _
  simp_rw [sub_mul]
  rw [integral_sub (f := fun x => insideRow X F x * f x)
    (g := fun x => traceRow hl F x * f x) ((on_q hl).int (ha.mul hf)) ((on_q hl).int (hb.mul hf)),
    sample_swap hl hc hf,q_swap_weight hl hc hf]
  rfl

#print axioms insideRow
#print axioms adjointRow
#print axioms adjoint_cont
#print axioms sample_swap
#print axioms q_swap_weight
#print axioms pert_swap
end SixBirdsBH.Replica.Gravitational.WallInverse
