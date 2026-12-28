import SixBirdsBH.Replica.Gravitational.TwinRecordSource
import SixBirdsBH.Replica.Gravitational.TwinRecordUniform

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.TwinRecord
open Matrix Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Matrix BigOperators Matrix.Norms.L2Operator
set_option maxHeartbeats 320000
open SoftClock HardRecord BohrSpectralQuantiles BohrBeyEquilibrium BohrThermalEmissionContinuumReturn BohrBeyRigidity
variable {l a C β lo hi Φ M K L q g Ω T F S : ℝ} {D : ℕ}

theorem in_probability (bey : BeyTheorem24) (h : 0 < l) (ha : 0 < a) (hC : 0 < C)
    (hΦ : 0 < Φ) (g : ℝ) (hΩ : 0 < Ω) (hβ : 0 ≤ β)
    (hm : 0 < (bohrEquilibriumEnergyLaw h C : Measure ℝ) (Icc lo hi))
    (t : Tests) (R : ∀ d, Reference d) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun d => (MeasureSpaceOf h ha d).real
      {w | ¬ Paid h C Φ g Ω β lo hi ε t (trial h ha C (R d) w)}) atTop (𝓝 0) := by
  obtain ⟨K,S,hu⟩ := full bey h ha hC hΦ
  apply Metric.tendsto_nhds.mpr
  intro η hη
  obtain ⟨M,hM,hprice⟩ := uniform_tail h ha (half_pos hη)
  have he := uniform_law h hC hΦ g hΩ hβ hm hu hM.le t hε
  unfold Full at hu
  filter_upwards [he,hu.eventually_lt_const (half_pos hη),eventually_ge_atTop (2:ℕ)]
    with d hw hd hd'
  haveI := wall_prob h hd'
  let A := {x : ListOf d × ℝ | ¬ Regular h a C Φ K S x}
  let P := Prod.map (readRaw d) (id : ℝ → ℝ)
  let B := {w : Sample × ℝ |
    M < ‖selectedBohrCoupling (canonicalHeatQ l) (Bp h ha (R d) w.1)‖}
  have hh : {w | ¬ Paid h C Φ g Ω β lo hi ε t (trial h ha C (R d) w)} ⊆ P ⁻¹' A ∪ B := by
    intro w hbad
    by_cases hr : Regular h a C Φ K S (P w)
    · apply Or.inr
      by_contra hb
      have ht : ‖selectedBohrCoupling (canonicalHeatQ l) (Bp h ha (R d) w.1)‖ ≤ M :=
        le_of_not_gt hb
      exact hbad (hw _ (admissible hr ht).1 (admissible hr ht).2)
    · exact Or.inl hr
  have ht := (projection h ha hd').measure_preimage_le A
  rw [Real.dist_eq,sub_zero,abs_of_nonneg measureReal_nonneg]
  exact ((measureReal_mono hh).trans (measureReal_union_le _ _)).trans_lt
    ((add_lt_add_of_lt_of_le ((ENNReal.toReal_mono (measure_ne_top _ _) ht).trans_lt hd)
      (hprice d (R d) hd')).trans_eq (add_halves η))

#print axioms in_probability
end SixBirdsBH.Replica.Gravitational.TwinRecord
