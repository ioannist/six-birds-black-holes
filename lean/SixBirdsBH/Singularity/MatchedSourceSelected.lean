import SixBirdsBH.Singularity.MatchedSourceLabels
import SixBirdsBH.Singularity.MatchedSourceCalibration

noncomputable section
namespace SixBirdsBH.Singularity.MatchedSource
open scoped Matrix BigOperators Topology
open MatchedHistory MatchedHistoryCoframeAndStock Filter Set
set_option maxHeartbeats 1300000

open MeasureTheory
variable {D : Type*} [TopologicalSpace D] [CompactSpace D] [MeasurableSpace D]
  [BorelSpace D] {μ : Measure D} [IsFiniteMeasure μ]


namespace Physical
variable {κ ε : ℝ} {g R T : D → Form} {w w' : ℝ → D → ℝ} {j j' : ℝ → D → Form}
  (a : Physical D g (j 0) R T κ)

theorem integrable {ρ : D → ℝ} {δ S : D → Form}
    (hw : Continuous ρ) (hd : Continuous δ) (hs : Continuous S) :
    Integrable (fun x => pairs (ρ x) (δ x) (S x)) μ := by
  have hc : Continuous (fun x => pairs (ρ x) (δ x) (S x)) :=
    (hw.neg.div_const _).mul (hd.matrix_mul hs).matrix_trace
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem equations {ρ : D → ℝ} {δ : D → Form} (hw : Continuous ρ) (hd : Continuous δ) :
    weak μ ρ δ (ein g (j 0) R) = κ * (weak μ ρ δ T +
      weak μ ρ δ (fun x => κ⁻¹ • material (g x) (j 0 x) (a.pull x) (a.P x))) := by
  have hc : Continuous (fun x => κ⁻¹ • material (g x) (j 0 x) (a.pull x) (a.P x)) := by
    have hl := ((a.dual.matrix_mul a.pulled).matrix_trace.div_const 2).sub a.shift
    exact continuous_const.smul (a.pulled.sub (hl.smul a.regular))
  simp_rw [funext a.original] at hc ⊢
  exact weak_equation (p:=a.P) (R:=R) a.inverse a.coupling δ
    (integrable hw hd a.known) (integrable hw hd hc)

/-- The only geometric force data are the Bianchi identity and the
known physical Ward pairing for this same compact test. The potential,
its positive frozen coefficients and their pullback are outputs. -/
theorem selected (id : Shoulder.Contract) (J : ℝ) (he : 0 < ε)
    (hv : Continuous (Function.uncurry w)) (hv' : Continuous (Function.uncurry w'))
    (hm : Continuous (Function.uncurry j)) (hm' : Continuous (Function.uncurry j'))
    (hw : ∀ t ∈ Icc (-ε) ε, ∀ x, HasDerivAt (fun u => w u x) (w' t x) t)
    (hj : ∀ t ∈ Icc (-ε) ε, ∀ x i k, HasDerivAt (fun u => j u x i k) (j' t x i k) t)
    (hdet : ∀ x, w' 0 x = -(w 0 x)/2*(g x*j' 0 x).trace)
    (hB : weak μ (w 0) (j' 0) (ein g (j 0) R) = 0)
    (hJ : weak μ (w 0) (j' 0) T = J) :
    Continuous a.P ∧ Continuous a.coeff ∧
    (∀ x, Positive (a.coeff x) ∧ a.pull x = a.K x ∧
      rev (g x) (j 0 x) (R x) =
        κ • (T x + κ⁻¹ • material (g x) (j 0 x) (a.pull x) (a.P x))) ∧
    HasDerivAt (fun t => ∫ x, chartCost κ a.P a.pull w j t x ∂μ) (-J) 0 := by
  have h1 : Continuous (w 0) := hv.comp (continuous_const.prodMk continuous_id)
  have h2 : Continuous (j' 0) := hm'.comp (continuous_const.prodMk continuous_id)
  exact ⟨a.shift,a.labels_cont,a.returned id,cancel g R T J he a.shift a.pulled hv hv' hm hm'
    hw hj a.inverse a.coupling hdet a.original (integrable h1 h2 a.known) hB hJ⟩

end Physical

#print axioms Physical.integrable
#print axioms Physical.equations
#print axioms Physical.selected
end SixBirdsBH.Singularity.MatchedSource
