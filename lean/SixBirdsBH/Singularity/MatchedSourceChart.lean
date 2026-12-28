import SixBirdsBH.Singularity.MatchedSourceWeak

noncomputable section
namespace SixBirdsBH.Singularity.MatchedSource
open scoped Matrix BigOperators Topology
open MatchedHistory MatchedHistoryCoframeAndStock Filter Set
set_option maxHeartbeats 1300000

open MeasureTheory
variable {D : Type*} [TopologicalSpace D] [CompactSpace D] [MeasurableSpace D]
  [BorelSpace D] {μ : Measure D} [IsFiniteMeasure μ]

def chartCost (κ : ℝ) (p : D → ℝ) (K : D → Form)
    (w : ℝ → D → ℝ) (j : ℝ → D → Form) (t : ℝ) (x : D) :=
  density κ (p x) (K x) (w t x) (j t x)
def chartRate (κ : ℝ) (p : D → ℝ) (K : D → Form)
    (w w' : ℝ → D → ℝ) (j j' : ℝ → D → Form) (t : ℝ) (x : D) :=
  rateX κ (p x) (K x) (w t x) (w' t x) (j t x) (j' t x)

variable {κ ε : ℝ} {K : D → Form} {p : D → ℝ}
  {w w' : ℝ → D → ℝ} {j j' : ℝ → D → Form}

/-- The compact set contains the support of the given test. Only
the density and inverse metric are differentiated. -/
theorem frozen (he : 0 < ε) (hp : Continuous p) (hK : Continuous K)
    (hv : Continuous (Function.uncurry w)) (hv' : Continuous (Function.uncurry w'))
    (hm : Continuous (Function.uncurry j)) (hm' : Continuous (Function.uncurry j'))
    (hw : ∀ t ∈ Icc (-ε) ε, ∀ x, HasDerivAt (fun u => w u x) (w' t x) t)
    (hj : ∀ t ∈ Icc (-ε) ε, ∀ x a b, HasDerivAt (fun u => j u x a b) (j' t x a b) t) :
    HasDerivAt (fun t => ∫ x, chartCost κ p K w j t x ∂μ)
      (∫ x, chartRate κ p K w w' j j' 0 x ∂μ) 0 := by
  let G := chartCost κ p K w j
  let H := chartRate κ p K w w' j j'
  have hg : Continuous (Function.uncurry G) := by
    change Continuous (fun z : ℝ × D =>
      density κ (p z.2) (K z.2) (Function.uncurry w z) (Function.uncurry j z))
    unfold density lag
    simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply]
    fun_prop
  have hh : Continuous (Function.uncurry H) := by
    change Continuous (fun z : ℝ × D =>
      rateX κ (p z.2) (K z.2) (Function.uncurry w z) (Function.uncurry w' z)
        (Function.uncurry j z) (Function.uncurry j' z))
    unfold rateX lag
    simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply]
    fun_prop
  have hc (t : ℝ) : Continuous (G t) :=
    hg.comp (continuous_const.prodMk continuous_id)
  have hc' (t : ℝ) : Continuous (H t) :=
    hh.comp (continuous_const.prodMk continuous_id)
  have ht := (isCompact_Icc (a:=-ε) (b:=ε)).prod (isCompact_univ (X:=D))
  obtain ⟨B,hB⟩ := ht.exists_bound_of_continuousOn hh.continuousOn
  have hi : Integrable (G 0) μ :=
    (hc 0).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=G) (F':=H) (bound:=fun _ => B) (Icc_mem_nhds (neg_neg_of_pos he) he)
    (Eventually.of_forall fun t => (hc t).aestronglyMeasurable) hi
    (hc' 0).aestronglyMeasurable ?_ (integrable_const _) ?_).2
  · filter_upwards with x
    exact fun t ht => hB (t,x) ⟨ht,mem_univ _⟩
  · filter_upwards with x
    exact fun t ht => first (w:=fun u => w u x) (j:=fun u => j u x)
      (p x) (K x) (w' t x) (j' t x) (hw t ht x) (hj t ht x)

#print axioms frozen
end SixBirdsBH.Singularity.MatchedSource
