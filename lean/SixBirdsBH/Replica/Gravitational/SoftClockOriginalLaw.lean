import SixBirdsBH.Replica.Gravitational.SoftClockJointSample
import SixBirdsBH.Replica.Gravitational.SoftClockSource

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.SoftClock
open Matrix Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Matrix BigOperators Matrix.Norms.L2Operator
set_option maxHeartbeats 1500000

open ProbabilityTheory
variable {l a : ℝ} {D : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The measured source really pushes forward to the joint spectrum
and matrix of the prescribed draw, without matrix-entry resampling. -/
theorem source_law (h : 0 < l) (ha : 0 < a) (hd : 2 ≤ D)
    (v : Fin D → E) (s : ListOf D) (A : Coupling D)
    (hs : ∀ i, |s i / bohrRawRadius l| ≤ 1) :
    let μ := selected h ha v
    let B := byValues μ s A l a
    let T (w : Sample) := record (readRaw D w,(fun i j => B w i j : Entries D))
    let P (x : Trial D) := record (x.1,(fun i j => sourceMatrix h ha v s A x i j : Entries D))
    μ.map T = (prior l D).map P ∧
    (μ.prod softBohrUniform).map (Prod.map T id) =
      ((prior l D).prod softBohrUniform).map (Prod.map P id) ∧
    (∀ x, rawAt D (P x) = x.1 ∧ pairAt D (P x) = sourceMatrix h ha v s A x) := by
  intro μ B T P
  haveI := wall_prob h hd
  haveI : IsProbabilityMeasure (prior l D) := by unfold prior; infer_instance
  haveI : IsProbabilityMeasure μ := (measured_source h ha hd v).1
  haveI : IsProbabilityMeasure softBohrUniform := soft_bohr_uniform_probability
  have hb : Measurable (fun w => (fun i j => B w i j : Entries D)) :=
    measurable_pi_lambda _ fun i => measurable_pi_lambda _ (values_meas μ s A h hs i)
  have ht : Measurable T := record_meas.comp ((read_meas D).prodMk hb)
  have he : T ∘ gather h ha v = P := by
    funext x
    unfold Function.comp T B P
    rw [matrix_eq h ha hd,(gathered h ha v x).1]
  have hm : Measurable P := he ▸ ht.comp (gather_meas h ha v)
  have hj : μ.map T = (prior l D).map P := by
    unfold μ selected
    rw [Measure.map_map ht (gather_meas h ha v),he]
  refine ⟨hj,?_,fun x => same_draw (x.1,fun i j => sourceMatrix h ha v s A x i j)⟩
  rw [← Measure.map_prod_map μ softBohrUniform ht measurable_id,
    ← Measure.map_prod_map (prior l D) softBohrUniform hm measurable_id,hj]

#print axioms source_law
end SixBirdsBH.Replica.Gravitational.SoftClock
