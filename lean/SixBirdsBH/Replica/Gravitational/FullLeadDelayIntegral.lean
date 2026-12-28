import SixBirdsBH.Replica.Gravitational.FullLeadCrossing

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.FullLead
open SixBirdsQGGR SixBirdsBH.Replica.Scrambling Filter Set
open scoped Matrix Matrix.Norms.L2Operator Topology InnerProductSpace
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1300000
variable {Λ I R E G : Type} [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    {l : Filter Λ}

open MeasureTheory FourierTransform SchwartzMap
open scoped SchwartzMap Real ComplexConjugate ContDiff

namespace Flow
variable {d : Gap} (p : Flow d E G)
variable {r : ℝ} {a b : ℝ → ℝ} {x : ℝ → E}

theorem moving (hr : 0 < r) (ha : Continuous a) (hb : Continuous b) (hx : Continuous x) :
    Continuous (fun t => p.V r (a t) (b t) (x t)) :=
  (p.strong r hr).comp (ha.prodMk (hb.prodMk hx))

theorem spinning (r : ℝ) (c : Bool) (ha : Continuous a) (hx : Continuous x) :
    Continuous (fun t => p.spin r (a t) c (x t)) := by
  unfold spin phase
  fun_prop

theorem visiting (r : ℝ) (c : Option Bool) (ha : Continuous a) (hx : Continuous x) :
    Continuous (fun t => p.visit r (a t) c (x t)) := by
  cases c with
  | none => exact hx
  | some b =>
    simp only [visit]
    exact Continuous.smul (by unfold phase; fun_prop) (p.spinning r b ha hx)

theorem measured (hr : 0 < r) (i j : Atom) (a : Option Bool) (s t : ℝ) :
    Measurable (p.delay i j a s r t) := by
  have hc : Continuous (p.line i a s r) :=
    p.moving hr continuous_id continuous_const continuous_const
  have hl (b : Bool) :
      Continuous (fun v => p.term r t v b j (p.line i a s r v)) :=
    continuous_const.inner (p.spinning r b continuous_const (p.moving hr continuous_const
      continuous_id (p.spinning r b continuous_id hc)))
  have he (b : Bool) : Continuous (fun v => p.across i j a s r t v b) :=
    continuous_const.inner (p.spinning r b continuous_const (p.moving hr continuous_const
      continuous_const (p.visiting r a continuous_const
        (p.moving hr continuous_const continuous_id (p.spinning r b continuous_id
          (p.moving hr continuous_id continuous_const continuous_const))))))
  have hm : Measurable (p.ordered i j a s r t) :=
    Measurable.ite (p := fun v => s ≤ v) measurableSet_Ici
      ((hl true).add (hl false)).measurable ((he true).add (he false)).measurable
  exact (hm.indicator measurableSet_Ioi).comp
    (by fun_prop : Measurable fun u => t - r^2*u)

def memory (i j : Atom) (a : Option Bool) (s r t u : ℝ) :=
  d.correlation u * p.delay i j a s r t u

theorem mem (hr : 0 < r) (i j : Atom) (a : Option Bool) (s t : ℝ) :
    IntegrableOn (p.memory i j a s r t) (Ioi 0) := by
  refine Integrable.mono' (d.correlation_mem.norm.mul_const (16:ℝ))
    (d.correlation_mem.aestronglyMeasurable.mul
      (p.measured hr i j a s t).aestronglyMeasurable) ?_
  exact Eventually.of_forall fun u => by
    rw [memory,norm_mul]
    exact mul_le_mul_of_nonneg_left (p.delay_bound _ _ _ _ _ _ _) (norm_nonneg _)
end Flow

#print axioms Flow.moving
#print axioms Flow.spinning
#print axioms Flow.visiting
#print axioms Flow.measured
#print axioms Flow.mem
end SixBirdsBH.Replica.Gravitational.FullLead
