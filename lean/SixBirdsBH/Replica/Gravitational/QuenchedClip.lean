import SixBirdsBH.Replica.Gravitational.QuenchedSpectral

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.Quenched
open SixBirdsBH.Evaporation Matrix Filter MeasureTheory
open scoped BigOperators Matrix Topology ComplexConjugate Matrix.Norms.L2Operator
open SoftClock TwinRecord HardRecord BohrSpectralQuantiles SourceLimit Fermion BohrThermalEmissionContinuumReturn
set_option maxHeartbeats 560000
variable {n m k d D : ℕ} {l a b c r : ℝ} {h : 0 < l}


variable {X Y Z : Coupling D} {u v : ListOf D}

variable (R : Reference D) {N p : ℕ → ℕ} {F : ∀ i, Fin 2 → Mat (N i)}

theorem clip_cost (hl : 0 < l) (H : Frozen N p (mixed l) F) (i : Fin 2) :
    Tendsto (fun j => squaredHS (rawPair (slot H j) i - clipped l (slot H j) i))
      atTop (𝓝 0) := by
  obtain ⟨B,hb,hh⟩ := growth hl i
  have hr := boundary_pos hl i
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨m,hm⟩ := exists_nat_gt ((boundary l i)^2*B/ε)
  have hmp : (0:ℝ) < m := lt_of_le_of_lt (by positivity) hm
  let L := (m:ℝ) * (boundary l i ^ 2)^m
  have hlt : boundary l i ^ 2 * target (mixed l) (List.replicate (2*m) i) < L*ε := by
    refine (mul_le_mul_of_nonneg_left (hh (2*m)) (sq_nonneg _)).trans_lt ?_
    have h := mul_lt_mul_of_pos_right ((div_lt_iff₀ he).mp hm)
      (by positivity : 0 < (boundary l i ^ 2)^m)
    rw [pow_mul]
    unfold L
    linarith
  filter_upwards [((power_limit H i (2*m)).const_mul (boundary l i ^ 2)).eventually_lt_const
    hlt] with j hj
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (cost_nn _)]
  exact lt_of_mul_lt_mul_left ((diag_error (slot H j) hl i m).trans_lt hj)
    (by positivity)

theorem clip_norm (hl : 0 < l) (i : Fin 2) : ‖clipped l R i‖ ≤ boundary l i := by
  rw [clipped,boundary];split
  · rw [diag,Matrix.l2_opNorm_diagonal,pi_norm_le_iff_of_nonneg (radius_pos hl).le]
    intro j
    rw [Complex.norm_real,Real.norm_eq_abs]
    have hr := radius_pos hl
    exact abs_le.mpr ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩
  exact matter_le _ _ _

#print axioms clip_cost
#print axioms clip_norm
end SixBirdsBH.Replica.Gravitational.Quenched
