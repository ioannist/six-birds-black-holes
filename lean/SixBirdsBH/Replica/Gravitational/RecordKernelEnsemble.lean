import SixBirdsBH.Replica.Gravitational.RecordKernelCut
import SixBirdsBH.Replica.Gravitational.RecordKernelJoint

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.RecordKernel
open Matrix Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Matrix BigOperators Matrix.Norms.L2Operator
set_option maxHeartbeats 320000
open scoped ComplexOrder MatrixOrder
variable {W I : Type*} [MeasurableSpace W] [Fintype I] [DecidableEq I]
variable {n : ℕ}

open SoftClock TwinRecord HardRecord BohrThermalEmissionContinuumReturn BohrBeyRigidity
variable {l a C β lo hi Φ g Ω δ q T F : ℝ} {D : ℕ}

local instance ensembleMeasurable : MeasurableSpace (Coupling D) := borel _
local instance ensembleBorel : BorelSpace (Coupling D) := ⟨rfl⟩

/-- Arbitrary bounded Borel tests on the *joint* initial-energy and
measured-frequency record, including variable clocks on the same
time interval. The integrals are ordinary real integrals. -/
theorem hard_mean (bey : BeyTheorem24) (h : 0 < l) (ha : 0 < a) (hC : 0 < C)
    (g : ℝ) (hΩ : 0 < Ω) (hF : 0 ≤ F) (hβ : 0 ≤ β) {J : Band} (hm : Admitted h C J)
    (R : ∀ d, Reference d) (N : ℕ → ℕ) (tickTime : ℕ → ℝ)
    (hδ : ∀ d, 0 ≤ tickTime d) (ht : ∀ d, N d * tickTime d ≤ T)
    (f : ∀ d, ℝ → (Fin (N d) → Option ℝ) → ℝ)
    (hf : ∀ d e r, |f d e r| ≤ F) (hb : ∀ d, JointBorel (f d)) :
    let E (d) (w : Sample) := energy l a C (readRaw d w)
    let O (d) := physical h ha (R d).r (R d).e (R d).W
    let π (d w) := gibbs β (E d w) J
    let Q (d w) := jointBorn (E d w) (O d w) g Ω (tickTime d) (π d w) (f d)
    let P (d w) := jointPath (E d w) (O d w) g Ω (tickTime d) (π d w) (f d)
    (∀ d, Integrable (Q d) (law h ha d) ∧ Integrable (P d) (law h ha d)) ∧
    Tendsto (fun d => ∫ w, |Q d w - P d w| ∂law h ha d) atTop (𝓝 0) := by
  intro E O π Q P
  have he (d : ℕ) : Measurable (Q d) ∧ Measurable (P d) :=
    measured (hard_meas h a C d) (matrix_meas h ha (R d)) g (tickTime d) hΩ
      (gibbs_meas (hard_meas h a C d) β J) (hb d)
  have hy (d w) : |Q d w| ≤ F ∧ |Q d w - P d w| ≤ 2 * F := by
    rcases d.eq_zero_or_pos with hd | hd
    · subst d
      simp [Q,P,jointBorn,jointPath,hF]
    · have hp := normalized β (E d w) J
      exact joint_bounds (E d w) (O d w) hΩ (hδ d) hF _ hp.1 (hp.2 hd) (hf d)
  constructor
  · intro d
    refine ⟨integrable_of_bound _ (he d).1 (fun w => (hy d w).1),
      integrable_of_bound _ (he d).2 (F := 3 * F) ?_⟩
    intro w
    have hu := abs_sub (Q d w) (Q d w - P d w)
    rw [sub_sub_cancel] at hu
    linarith [(hy d w).1,(hy d w).2]
  · have hm' (d) : Measurable (fun w => |Q d w - P d w|) :=
      ((he d).1.sub (he d).2).abs
    refine mean hm' (fun d w => abs_nonneg _) (fun d w => (hy d w).2) ?_
    intro ε hε
    obtain ⟨z,K,hz,hK,hl⟩ := good_law bey h ha hC hβ hm
    apply Metric.tendsto_nhds.mpr
    intro η hη
    obtain ⟨M,hM,hu⟩ := hard_tail h ha (half_pos hη)
    have hc := price_limit F K z g M T hz
    filter_upwards [hl.eventually_lt_const (half_pos hη),hc.eventually_lt_const hε,
      eventually_ge_atTop (2:ℕ)] with d hs hp hd
    have hk : {w | ε ≤ |Q d w - P d w|} ⊆
        (accepted h ha C β z K J d)ᶜ ∪ {w | M < ‖O d w‖} := by
      intro w hw
      by_cases hw' : w ∈ accepted h ha C β z K J d
      · refine Or.inr ?_
        by_contra hn
        have hN : ‖O d w‖ ≤ M := le_of_not_gt hn
        exact not_le.mpr ((safe_price h ha (g := g) hΩ (hδ d) hF hz hd (ht d) hw' hN
          (hf d)).trans_lt hp) hw
      · exact Or.inl hw'
    rw [Real.dist_eq,sub_zero,abs_of_nonneg measureReal_nonneg]
    exact ((measureReal_mono hk).trans (measureReal_union_le _ _)).trans_lt
      ((add_lt_add_of_lt_of_le hs (hu d (R d) hd)).trans_eq (add_halves η))

#print axioms hard_mean
end SixBirdsBH.Replica.Gravitational.RecordKernel
