import SixBirdsBH.Replica.Gravitational.RecordKernelOperation
import SixBirdsBH.Replica.Gravitational.RecordKernelStrings

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.RecordKernel
open Matrix Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Matrix BigOperators Matrix.Norms.L2Operator
set_option maxHeartbeats 320000
open scoped ComplexOrder MatrixOrder
variable {W I : Type*} [MeasurableSpace W] [Fintype I] [DecidableEq I]
variable {n : ℕ}

local instance : MeasurableSpace (Matrix I I ℂ) := borel _
local instance : BorelSpace (Matrix I I ℂ) := ⟨rfl⟩


def run (E : I → ℝ) (O : Matrix I I ℂ) (g Ω δ : ℝ) :
    (n : ℕ) → (Fin n → Option ℝ) → Matrix I I ℂ
  | 0, _ => 1
  | n+1, f => run E O g Ω δ n (Fin.tail f) * op E O g Ω δ (f 0)

theorem run_eq (E : I → ℝ) (O : Matrix I I ℂ) (g Ω δ : ℝ)
    (f : BohrRadiation E n) (j i : I) :
    run E O g Ω δ n (fun t => (f t).map Subtype.val) j i =
      retainedEmissionSequence E O g Ω δ n (bohrRadiationChart E n (f,j)) i := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    have hc : bohrRadiationChart E (n+1) (f,j) =
        (f 0, bohrRadiationChart E n (Fin.tail f,j)) := rfl
    rw [run, hc, retained_bohr_record_prefix, Matrix.mul_apply, op_eq]
    exact Finset.sum_congr rfl fun k _ => congrArg (· * _) (ih (Fin.tail f) k)

variable {E : W → I → ℝ} {O : W → Matrix I I ℂ} {π : W → I → ℝ}

theorem run_meas (hE : Measurable E) (hO : Measurable O) (g Ω δ : ℝ)
    (p : Fin n → Bool) (x : W → Fin n → ℝ) (hx : Measurable x) :
    Measurable (fun w => run (E w) (O w) g Ω δ n (mask p (x w))) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have ht : Measurable (fun w => Fin.tail (x w) : W → Fin n → ℝ) :=
      measurable_pi_lambda _ fun i => (measurable_pi_apply i.succ).comp hx
    exact (ih (Fin.tail p) _ ht).mul
      (op_meas hE hO g Ω δ (p 0) ((measurable_pi_apply 0).comp hx))

theorem born (hE : Measurable E) (hO : Measurable O) (g Ω δ : ℝ)
    (hπ : Measurable π) {f : W → (Fin n → Option ℝ) → ℝ} (hf : Sections f) :
    Measurable (fun w => bohrQuantumRecordExpectation (E w) (O w) g Ω δ (π w) n (f w)) := by
  unfold bohrQuantumRecordExpectation
  simp_rw [← run_eq]
  let R (w : W) (r : Fin n → Option ℝ) := ∑ j : I,
    (∑ i : I, π w i * Complex.normSq (run (E w) (O w) g Ω δ n r j i)) * f w r
  apply strings E hE R
  intro p x hx
  have hm := run_meas hE hO g Ω δ p x hx
  refine Finset.measurable_sum _ fun j _ =>
    Measurable.mul (Finset.measurable_sum _ fun i _ => ?_) (hf p x hx)
  exact ((measurable_pi_apply i).comp hπ).mul
    (Complex.continuous_normSq.measurable.comp ((entry j i).comp hm))

theorem fixed {f : (Fin n → Option ℝ) → ℝ} (hf : Borel f) :
    Sections (fun _ : W => f) :=
  fun p _ hx => (hf p).comp hx

#print axioms run_eq
#print axioms run_meas
#print axioms born
#print axioms fixed
end SixBirdsBH.Replica.Gravitational.RecordKernel
