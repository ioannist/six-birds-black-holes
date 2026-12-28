import SixBirdsBH.Replica.Gravitational.SoftClockReadout
import Mathlib.Probability.Kernel.Composition.MeasureCompProd

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.SoftClock
open Matrix Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Matrix BigOperators Matrix.Norms.L2Operator
set_option maxHeartbeats 1500000

open ProbabilityTheory

abbrev Draw := (ℕ → ℝ) × (ℕ → ℕ → ℂ)
abbrev ListOf (D : ℕ) := Fin D → ℝ
abbrev Entries (D : ℕ) := Fin D → Fin D → ℂ

def rawAt (D : ℕ) (p : Draw) : ListOf D := fun i => p.1 i
def pairAt (D : ℕ) (p : Draw) : Coupling D := fun i j => p.2 i j

def record {D : ℕ} (p : ListOf D × Entries D) : Draw :=
  (fun i => if h : i < D then p.1 ⟨i,h⟩ else 0,
    fun i j => if h : i < D then if k : j < D then p.2 ⟨i,h⟩ ⟨j,k⟩ else 0 else 0)

variable {D : ℕ}
theorem raw_meas (D : ℕ) : Measurable (rawAt D) :=
  measurable_pi_lambda _ fun i => (measurable_pi_apply i.val).comp measurable_fst

theorem pair_meas (D : ℕ) (i j : Fin D) : Measurable fun p => pairAt D p i j :=
  (measurable_pi_apply j.val).comp ((measurable_pi_apply i.val).comp measurable_snd)

theorem record_meas : Measurable (record (D := D)) := by
  apply Measurable.prodMk
  · refine measurable_pi_lambda _ fun i => ?_
    by_cases h : i < D
    · simp only [dif_pos h]
      exact (measurable_pi_apply (⟨i,h⟩ : Fin D)).comp measurable_fst
    · simp only [dif_neg h]
      exact measurable_const
  · refine measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j => ?_
    by_cases h : i < D
    · by_cases k : j < D
      · simp only [dif_pos h,dif_pos k]
        exact (measurable_pi_apply (⟨j,k⟩ : Fin D)).comp
          ((measurable_pi_apply (⟨i,h⟩ : Fin D)).comp measurable_snd)
      · simp only [dif_pos h,dif_neg k]
        exact measurable_const
    · simp only [dif_neg h]
      exact measurable_const

theorem same_draw (p : ListOf D × Entries D) :
    rawAt D (record p) = p.1 ∧ pairAt D (record p) = p.2 := by
  constructor
  · funext i
    simp [rawAt,record]
  · ext i j
    simp [pairAt,record]

/-- Joint finite output of the old source. The unused coordinates are zero
so dimension can vary without changing the sampler space. -/
def joint (lam : ℝ) (K : Kernel (ListOf D) (Entries D)) : Measure Draw :=
  ((wallLaw lam D).compProd K).map record

theorem original {lam : ℝ} (hlam : 0 < lam) (hD : 2 ≤ D)
    (K : Kernel (ListOf D) (Entries D)) [IsMarkovKernel K] :
    IsProbabilityMeasure (joint lam K) ∧ (joint lam K).map (rawAt D) = wallLaw lam D := by
  haveI := wall_prob hlam hD
  unfold joint
  refine ⟨Measure.isProbabilityMeasure_map record_meas.aemeasurable,?_⟩
  rw [Measure.map_map (raw_meas D) record_meas,
    show (rawAt D ∘ record) = (Prod.fst : ListOf D × Entries D → _) from
      funext fun p => (same_draw p).1]
  exact Measure.fst_compProd _ _

#print axioms raw_meas
#print axioms pair_meas
#print axioms record_meas
#print axioms same_draw
#print axioms original
end SixBirdsBH.Replica.Gravitational.SoftClock
