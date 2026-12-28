import SixBirdsBH.Singularity.MatchedSourceChart

noncomputable section
namespace SixBirdsBH.Singularity.MatchedSource
open scoped Matrix BigOperators Topology
open MatchedHistory MatchedHistoryCoframeAndStock Filter Set
set_option maxHeartbeats 1300000

open MeasureTheory
variable {D : Type*} [TopologicalSpace D] [CompactSpace D] [MeasurableSpace D]
  [BorelSpace D] {μ : Measure D} [IsFiniteMeasure μ]

variable {κ ε : ℝ} {K : D → Form} {p : D → ℝ}
  {w w' : ℝ → D → ℝ} {j j' : ℝ → D → Form}

/-- Applied to the chart of an arbitrary compact variation after
the smooth change of variables. J is the known Euler pairing on that
very test. No differentiability premise is imposed on the source
or on either of the frozen coefficients as functions of the labels. -/
theorem cancel (g R T : D → Form) (J : ℝ)
    (he : 0 < ε) (hp : Continuous p) (hK : Continuous K)
    (hv : Continuous (Function.uncurry w)) (hv' : Continuous (Function.uncurry w'))
    (hm : Continuous (Function.uncurry j)) (hm' : Continuous (Function.uncurry j'))
    (hw : ∀ t ∈ Icc (-ε) ε, ∀ x, HasDerivAt (fun u => w u x) (w' t x) t)
    (hj : ∀ t ∈ Icc (-ε) ε, ∀ x a b, HasDerivAt (fun u => j u x a b) (j' t x a b) t)
    (hi : ∀ x, j 0 x * g x = 1) (hk : κ ≠ 0)
    (hdet : ∀ x, w' 0 x = -(w 0 x)/2*(g x*j' 0 x).trace)
    (hret : ∀ x, K x = kinetic (g x) (remainder (g x) (j 0 x) (R x) (T x) κ) (p x))
    (ht : Integrable (fun x => pairs (w 0 x) (j' 0 x) (T x)) μ)
    (hB : weak μ (w 0) (j' 0) (ein g (j 0) R) = 0)
    (hJ : weak μ (w 0) (j' 0) T = J) :
    HasDerivAt (fun t => ∫ x, chartCost κ p K w j t x ∂μ) (-J) 0 := by
  let S := tensor g (j 0) R T κ p
  have hS (x : D) : S x = κ⁻¹ • material (g x) (j 0 x) (K x) (p x) := by
    rw [hret]; rfl
  have hr (x : D) : chartRate κ p K w w' j j' 0 x = pairs (w 0 x) (j' 0 x) (S x) := by
    rw [chartRate,hdet,metric,hS]
  have hc : Continuous (fun x => chartRate κ p K w w' j j' 0 x) := by
    have h1 : Continuous (w 0) := hv.comp (continuous_const.prodMk continuous_id)
    have h2 : Continuous (w' 0) := hv'.comp (continuous_const.prodMk continuous_id)
    have h3 : Continuous (j 0) := hm.comp (continuous_const.prodMk continuous_id)
    have h4 : Continuous (j' 0) := hm'.comp (continuous_const.prodMk continuous_id)
    simp only [chartRate,rateX,lag,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply]
    fun_prop
  have hs : Integrable (fun x => pairs (w 0 x) (j' 0 x) (S x)) μ := by
    simp_rw [← hr]
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have ee := weak_equation (R:=R) (p:=p) hi hk (j' 0) ht hs
  rw [hB,hJ] at ee
  have htotal : weak μ (w 0) (j' 0) S = -J := by
    dsimp only [S]
    linarith only [((mul_eq_zero.mp ee.symm).resolve_left hk)]
  have hd := frozen (μ:=μ) (κ:=κ) he hp hK hv hv' hm hm' hw hj
  simp_rw [hr] at hd
  rw [← htotal]
  exact hd

#print axioms cancel
end SixBirdsBH.Singularity.MatchedSource
