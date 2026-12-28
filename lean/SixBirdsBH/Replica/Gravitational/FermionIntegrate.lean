import SixBirdsBH.Replica.Gravitational.FermionConvex
import SixBirdsBH.Replica.Gravitational.FermionBank
import Mathlib.MeasureTheory.SpecificCodomains.Pi

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.Fermion
open SixBirdsBH.Evaporation Matrix Filter MeasureTheory
open scoped BigOperators Matrix Topology ComplexConjugate
set_option maxHeartbeats 580000
variable {n m k d : ℕ}


open Set ProbabilityTheory
variable {ι : Type} [Fintype ι] (W : ι → List (Fin 2))

open scoped NNReal
abbrev Signs (m : ℕ) := Fin (2*m) × Fin (2*m) → Bool
abbrev μ (m : ℕ) := synchronizedSpinGaussian (c:=2) (n:=m)
abbrev batch (s : Signs m) (g : Fin (2*m) → ℝ) := synchronizedSpinField (c:=2) (n:=m) s g

-- The scalar polynomial estimate from SynchronizedReplicaTrace, here
-- for the tested finite list before taking the convex average.
private theorem monomial_int {I : Type*} [Fintype I] [DecidableEq I]
    (v : I → ℝ≥0) (l : List I) (z : ℂ) :
    Integrable (fun g : I → ℝ => z * ((l.map g).prod : ℝ))
      (Measure.pi (fun i => gaussianReal 0 (v i))) := by
  classical
  have hl (g : I → ℝ) : (l.map g).prod = ∏ i, g i^(l.count i) := by
    rw [Finset.prod_list_map_count]
    apply Finset.prod_subset (Finset.subset_univ _)
    intro i _ hi
    rw [List.count_eq_zero_of_not_mem (fun h => hi (List.mem_toFinset.mpr h)),pow_zero]
  simp_rw [hl,Complex.ofReal_prod,Complex.ofReal_pow]
  apply Integrable.const_mul
  exact Integrable.fintype_prod (f := fun i (x : ℝ) => ((x : ℂ)^(l.count i)))
    (fun i => by
      have h := centered_gaussian_power_integrable (v i) (l.count i)
      simpa only [Complex.ofRealCLM_apply,Complex.ofReal_pow] using (Complex.ofRealCLM.integrable_comp h))

theorem word_integrable (s : Signs m) (w : List (Fin 2)) :
    Integrable (fun g => (word (batch s g) w).trace) (μ m) := by
  have he (g) : word (batch s g) w = orderedFactors (fun j => batch s g (w.get j)) :=
    by simp [orderedFactors,word,←List.map_ofFn]
  simp_rw [he]
  unfold batch synchronizedSpinField μ synchronizedSpinGaussian
  simp_rw [ordered_matrix_trace_expand]
  exact integrable_finset_sum _ (fun y _ => monomial_int _ _ _)

def conditional (s : Signs m) (w : List (Fin 2)) :=
  (∫ g, (word (batch s g) w).trace ∂μ m).re / (Fintype.card (Basis (Fin (2*m))) : ℝ)

theorem conditional_mem (s : Signs m) : (conditional s ∘ W) ∈ closure (values W) := by
  haveI : IsProbabilityMeasure (μ m) := by unfold μ synchronizedSpinGaussian; infer_instance
  let z := fun g j => law (batch s g) (W j)
  have he (j) : Integrable (fun g => z g j) (μ m) :=
    ((word_integrable s (W j)).re).div_const _
  have hv : (∫ g, z g ∂μ m) = conditional s ∘ W := by
    funext j
    rw [eval_integral (f:=z) he]
    dsimp only [z,law,τ,conditional,Function.comp_apply]
    rw [integral_div]
    exact congrArg (· / _) (integral_re (𝕜:=ℂ) (word_integrable s (W j)))
  rw [←hv]
  exact (convex W).integral_mem isClosed_closure
    (.of_forall fun g => subset_closure ⟨_,sample s g,rfl⟩) (Integrable.of_eval he)

#print axioms word_integrable
#print axioms conditional_mem
end SixBirdsBH.Replica.Gravitational.Fermion
