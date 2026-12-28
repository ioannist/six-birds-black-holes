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

private local instance pathSpace : MeasurableSpace (Matrix I I ℂ) := borel _
private local instance pathBorel : BorelSpace (Matrix I I ℂ) := ⟨rfl⟩


variable {E : W → I → ℝ} {O : W → Matrix I I ℂ} {π : W → I → ℝ} {Ω : ℝ}

theorem tick (hE : Measurable E) (hO : Measurable O) (g δ : ℝ) (hΩ : 0 < Ω)
    (i j : I) : Measurable (fun w => bohrTickPopulation (E w) (O w) g Ω δ i j) := by
  have hc (k : I) : Measurable (fun w => E w k) := (measurable_pi_apply k).comp hE
  have ht (k : I) : Measurable (fun w => bohrSimpleTransitionRate (E w) (O w) g Ω i k) := by
    have hm := ((hc i).sub (hc k)).max (measurable_const (a := (0 : ℝ)))
    have hb : Measurable (fun w => emissionBath Ω (E w i - E w k)) :=
      hm.div (measurable_const.add hm)
    exact (measurable_const.mul hb).mul
      (Complex.continuous_normSq.measurable.comp ((entry k i).comp hO))
  let r (w : W) := bohrSimpleRate (E w) (O w) g Ω i
  have hr : Measurable r := by
    unfold r
    simp_rw [bohr_simple_rate_eq_transition_sum _ _ hΩ]
    exact Finset.measurable_sum _ fun k _ => ht k
  have he : Measurable (fun w => Real.exp (-δ * r w)) :=
    Real.continuous_exp.measurable.comp (measurable_const.mul hr)
  have hc' : Measurable (fun w => emissionTickFactor δ (r w)) :=
    Measurable.ite (measurableSet_lt measurable_const hr)
      ((measurable_const.sub he).div hr) measurable_const
  refine Measurable.add ?_ (hc'.mul (ht j))
  split <;> first | exact he | exact measurable_const

theorem path (hE : Measurable E) (hO : Measurable O) (g δ : ℝ) (hΩ : 0 < Ω)
    (hπ : Measurable π) {f : W → (Fin n → Option ℝ) → ℝ} (hf : Sections f) :
    Measurable (fun w => bohrPathRecordExpectation (E w) (O w) g Ω δ (π w) n (f w)) := by
  refine Finset.measurable_sum _ fun z _ => Measurable.mul ?_ ?_
  · exact ((measurable_pi_apply (z 0)).comp hπ).mul
      (Finset.measurable_prod _ fun k _ => tick hE hO g δ hΩ (z k.castSucc) (z k.succ))
  · let p (k : Fin n) := decide (z k.succ ≠ z k.castSucc)
    let x (w : W) (k : Fin n) := E w (z k.castSucc) - E w (z k.succ)
    have he (w : W) : bohrPathFreqRecord (E w) z = mask p (x w) := by
      ext k
      by_cases h : z k.succ = z k.castSucc <;> simp [h, bohrPathFreqRecord, p, mask, x]
    simp_rw [he]
    exact hf _ _ (measurable_pi_lambda _ fun i =>
      ((measurable_pi_apply _).comp hE).sub ((measurable_pi_apply _).comp hE))

#print axioms tick
#print axioms path
end SixBirdsBH.Replica.Gravitational.RecordKernel
