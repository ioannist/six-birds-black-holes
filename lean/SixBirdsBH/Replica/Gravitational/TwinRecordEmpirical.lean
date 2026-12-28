import SixBirdsBH.Replica.Gravitational.TwinRecordFrame

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.TwinRecord
open Matrix Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Matrix BigOperators Matrix.Norms.L2Operator
set_option maxHeartbeats 320000
open SoftClock HardRecord BohrSpectralQuantiles BohrBeyEquilibrium BohrThermalEmissionContinuumReturn BohrBeyRigidity
variable {l a C β lo hi Φ M K L q g Ω T F S : ℝ} {D : ℕ}

theorem weak (h : 0 < l) {x : ∀ d, Frame d}
    (hn : ∀ᶠ d in atTop, Near h C K S (x d))
    (f : ℝ → ℝ) (hf : Continuous f) :
    Tendsto (fun d : ℕ => ((d:ℝ)⁻¹) * ∑ i : Fin d, f ((x d).E i)) atTop
      (𝓝 (∫ t, f t ∂(bohrEquilibriumEnergyLaw h C : Measure ℝ))) := by
  let a := bohrRawRadius l
  let γ (d : ℕ) (i : Fin d) := classicalLocation h i
  let E (t : ℝ) := C * (1-t/a)
  let g (t : ℝ) := E (min a (max (-a) t))
  have hg : Continuous g := by unfold g E; fun_prop
  have he : Continuous E := by unfold E; fun_prop
  have hi : (∫ t, f (E t) ∂(qLaw h : Measure ℝ)) =
      ∫ t, f t ∂(bohrEquilibriumEnergyLaw h C : Measure ℝ) :=
    (integral_map he.measurable.aemeasurable hf.aestronglyMeasurable).symm
  have hbase := q_classical_locations_weak h (fun t => f (E t)) (hf.comp he)
  rw [hi] at hbase
  have hr : Tendsto (fun d : ℕ => S*(d:ℝ)^(-5/8:ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,neg_div,mul_zero] using
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 5/8)).comp
        tendsto_natCast_atTop_atTop).const_mul S
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ,hδ,hu⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous (s := Icc (-a-1) (a+1))
      (hf.comp hg).continuousOn) (ε/2) (half_pos hε)
  filter_upwards [hn,Metric.tendsto_nhds.mp hbase _ (half_pos hε),
    hr.eventually_lt_const (lt_min hδ one_pos),eventually_gt_atTop 0] with d hd h1 h2 h3
  obtain ⟨y,hE,hy⟩ := hd.2
  have htest (i : Fin d) : ‖f ((x d).E i) - f (E (γ d i))‖ ≤ ε/2 := by
    have hc : γ d i ∈ Icc (-a) a := abs_le.mp (raw_locations h i).1
    have ht := (hy i).trans_lt h2
    have hy' : y i ∈ Icc (-a-1) (a+1) := by
      obtain ⟨hl,hr⟩ := abs_lt.mp (ht.trans_le (min_le_right δ 1))
      change -1 < y i - γ d i at hl
      change y i - γ d i < 1 at hr
      exact ⟨by linarith [hc.1],by linarith [hc.2]⟩
    have hc' : γ d i ∈ Icc (-a-1) (a+1) := ⟨by linarith [hc.1],by linarith [hc.2]⟩
    have hh := (hu (y i) hy' (γ d i) hc' (show dist (y i) (γ d i) < δ by
      rw [Real.dist_eq]
      exact ht.trans_le (min_le_left δ 1))).le
    rw [dist_eq_norm] at hh
    rw [hE]
    simpa only [Function.comp_apply,g,hardBohrEnergy,E,max_eq_right hc.1,min_eq_right hc.2] using hh
  have hsum : dist ((d:ℝ)⁻¹ * ∑ i, f ((x d).E i)) ((d:ℝ)⁻¹ * ∑ i, f (E (γ d i))) ≤ ε/2 := by
    have hp : (d:ℝ) ≠ 0 := by positivity
    rw [dist_eq_norm,← mul_sub,← Finset.sum_sub_distrib,norm_mul,Real.norm_of_nonneg
      (by positivity : 0 ≤ (d:ℝ)⁻¹)]
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans ?_
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => htest i)
      (by positivity)).trans_eq ?_
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    field_simp
  exact lt_of_le_of_lt (dist_triangle _ _ _) ((add_lt_add_of_le_of_lt hsum h1).trans_eq
    (add_halves ε))

#print axioms weak
end SixBirdsBH.Replica.Gravitational.TwinRecord
