import SixBirdsBH.Replica.Gravitational.FullLeadExactField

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

def remainder (i j : Atom) (a : Option Bool) (s r t u : ℝ) :=
  d.correlation u * (symbol d u j * p.amp i j a s r t - p.delay i j a s r t u)

theorem majorant (i j : Atom) (a : Option Bool) (s r t u : ℝ) :
    ‖p.remainder i j a s r t u‖ ≤ ‖d.correlation u‖ * 20 := by
  rw [remainder,norm_mul]
  refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (norm_nonneg _)
  rw [norm_mul]
  exact (add_le_add (mul_le_mul (symbol_bound d _ _) (p.amp_bound _ _ _ _ _ _)
    (norm_nonneg _) (by norm_num)) (p.delay_bound _ _ _ _ _ _ _)).trans (by norm_num)

theorem expand (i j : Atom) (a : Option Bool) (s r t : ℝ) :
    p.remainder i j a s r t = (fun u =>
      d.correlation u * symbol d u j * p.amp i j a s r t - p.memory i j a s r t u) := by
  funext u
  rw [remainder,mul_sub,← mul_assoc,memory]

theorem remain_mem (i j : Atom) (a : Option Bool) (s : ℝ) {r : ℝ} (hr : 0 < r)
    (t : ℝ) : IntegrableOn (p.remainder i j a s r t) (Ioi 0) := by
  rw [p.expand]
  exact ((symbol_mem d j).mul_const _).sub (p.mem hr i j a s t)

theorem defect (h : p.Field) (i j : Atom) (a : Option Bool) {s r t : ℝ}
    (hs : 0 ≤ s) (hr : 0 < r) (ht : s < t) :
    deriv (p.amp i j a s r) t + pole d j * p.amp i j a s r t =
      ∫ u in Ioi 0, p.remainder i j a s r t u := by
  rw [p.expand]
  rw [integral_sub ((symbol_mem d j).mul_const _) (p.mem hr i j a s t),
    integral_mul_const,rate,(p.evolution h i j a hs hr ht).deriv,sub_eq_neg_add]

theorem vanish (h : p.Field) (i j : Atom) (a : Option Bool) {s t : ℝ}
    (hs : 0 ≤ s) (ht : s < t) :
    Tendsto (fun r => deriv (p.amp i j a s r) t + pole d j * p.amp i j a s r t)
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have hp : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r := self_mem_nhdsWithin
  have hl : Tendsto (fun r => ∫ u in Ioi 0, p.remainder i j a s r t u)
      (𝓝[>] (0:ℝ)) (𝓝 (∫ _ in Ioi (0:ℝ), (0:ℂ))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun u => ‖d.correlation u‖ * 20)
      (hp.mono fun r hr => (p.remain_mem i j a s hr t).aestronglyMeasurable)
      (Eventually.of_forall fun r => Eventually.of_forall (p.majorant i j a s r t))
      (d.correlation_mem.norm.mul_const _) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    change 0 < u at hu
    simpa only [mul_zero] using
      (p.collision h.lower i j a hs ht u hu.le).const_mul (d.correlation u)
  rw [integral_zero] at hl
  exact hl.congr' (hp.mono fun r hr => (p.defect h i j a hs hr ht).symm)
end Flow

#print axioms Flow.majorant
#print axioms Flow.expand
#print axioms Flow.remain_mem
#print axioms Flow.defect
#print axioms Flow.vanish
end SixBirdsBH.Replica.Gravitational.FullLead
