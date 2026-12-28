import SixBirdsBH.Replica.Gravitational.BohrSoftProbability

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.SoftClock
open Matrix Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Matrix BigOperators Matrix.Norms.L2Operator
set_option maxHeartbeats 1500000

variable {W : Type*} [MeasurableSpace W] {D : ℕ} (μ : Measure W) [IsProbabilityMeasure μ]

abbrev Coupling (D : ℕ) := Matrix (Fin D) (Fin D) ℂ

def Tail (B : W → Coupling D) (M : ℝ) : Prop :=
  μ {w | M * Real.sqrt (D : ℝ) < ‖B w‖} ≤ ENNReal.ofReal (1 / (D : ℝ))

theorem quantile (hD : 0 < D) (B : W → Coupling D) (hm : Measurable fun w => ‖B w‖) :
    ∃ M : ℝ, 0 < M ∧ Tail μ B M := by
  let S (n : ℕ) := {w | (n:ℝ) * Real.sqrt (D:ℝ) < ‖B w‖}
  have hs (n : ℕ) : MeasurableSet (S n) := measurableSet_lt measurable_const hm
  have ha : Antitone S := by
    intro m n hmn w hw
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hmn)
      (Real.sqrt_nonneg _)) hw
  have hD' : (0:ℝ) < D := by exact_mod_cast hD
  have hz : (⋂ n, S n) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro w hw
    obtain ⟨n,hn⟩ := exists_nat_ge (‖B w‖/Real.sqrt D)
    exact (not_lt.mpr ((div_le_iff₀ (by positivity)).mp hn)) (mem_iInter.mp hw n)
  have ht := tendsto_measure_iInter_atTop (μ := μ) (fun n => (hs n).nullMeasurableSet)
    ha ⟨0,measure_ne_top _ _⟩
  rw [hz,measure_empty] at ht
  have hp : (0:ℝ≥0∞) < ENNReal.ofReal (1 / (D:ℝ)) := ENNReal.ofReal_pos.mpr (by positivity)
  obtain ⟨n,hn,he⟩ := ((eventually_gt_atTop (0:ℕ)).and (ht.eventually (gt_mem_nhds hp))).exists
  exact ⟨n,by positivity,le_of_lt he⟩

omit [IsProbabilityMeasure μ] in
theorem markov (hD : 0 < D) (B : W → Coupling D) (hm : Measurable fun w => ‖B w‖)
    {M : ℝ} (hM : 0 < M)
    (hB : (∫⁻ w, ENNReal.ofReal (‖B w‖ ^ 2) ∂μ) ≤ ENNReal.ofReal (M ^ 2)) :
    Tail μ B M := soft_bohr_norm_tail μ hD B hm hM hB

theorem measured_norm (B : W → Coupling D) (hb : ∀ i j, Measurable fun w => B w i j) :
    Measurable fun w => ‖B w‖ := by
  let idLin : (Fin D → Fin D → ℂ) →ₗ[ℂ] Matrix (Fin D) (Fin D) ℂ :=
    { toFun := fun M => M
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hcont : Continuous fun M : Fin D → Fin D → ℂ => ‖idLin M‖ :=
    continuous_norm.comp idLin.continuous_of_finiteDimensional
  have hmeas : Measurable fun w : W => (fun i j => B w i j) :=
    measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j => hb i j
  exact hcont.measurable.comp hmeas

#print axioms quantile
#print axioms markov
#print axioms measured_norm
end SixBirdsBH.Replica.Gravitational.SoftClock
