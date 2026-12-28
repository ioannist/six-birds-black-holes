import SixBirdsBH.Replica.Gravitational.QuantumGrid

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.MarkedLimit
open Matrix Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Matrix BigOperators Matrix.Norms.L2Operator
set_option maxHeartbeats 480000
open SoftClock TwinRecord HardRecord BohrSpectralQuantiles BohrBeyEquilibrium BohrThermalEmissionContinuumReturn BohrBeyRigidity
variable {l a C β lo hi Φ M K L q g Ω T F S : ℝ} {D : ℕ}
variable {W : Type*} [MeasurableSpace W]

open SourceLimit
variable {n : ℕ → ℕ} {δ ε η r : ℝ} {k m : ℕ}
variable {H : Type*} [MetricSpace H] [CompactSpace H]
namespace Inner
theorem grid_error {f : ℝ → ℝ} (hf : Continuous f) (a : ℕ → ℝ) (hδ : 0 ≤ δ)
    (he : ∀ b < m, ∀ s ∈ Icc ((b:ℝ)*δ) (b*δ+δ), |a b - f s| ≤ ε) :
    |(∑ b ∈ Finset.range m, δ * a b) - ∫ s in 0..(m:ℝ)*δ, f s| ≤ m*δ*ε := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ,add_mul,one_mul,
      ← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable 0 (m*δ))
        (hf.intervalIntegrable (m*δ) (m*δ+δ)), add_sub_add_comm, add_mul]
    refine (abs_add_le _ _).trans (add_le_add (ih (fun b hb => he b (by omega))) ?_)
    have hv : δ * a m = ∫ _s in m*δ..m*δ+δ, a m := by simp
    rw [hv,← intervalIntegral.integral_sub (intervalIntegrable_const)
      (hf.intervalIntegrable _ _),← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ε) ?_).trans_eq ?_
    · intro s hs
      rw [Set.uIoc_of_le (le_add_of_nonneg_right hδ)] at hs
      rw [Real.norm_eq_abs]
      exact he m (by omega) s ⟨hs.1.le,hs.2⟩
    rw [add_sub_cancel_left,abs_of_nonneg hδ,mul_comm]

theorem riemann {d : ℕ → ℝ} {a : ℕ → ℕ → ℝ} {f : ℝ → ℝ}
    (hd : ∀ j, 0 ≤ d j) (hl : Tendsto d atTop (𝓝 0))
    (ht : Tendsto (fun j => (n j : ℝ) * d j) atTop (𝓝 T))
    (hc : Continuous f)
    (ha : ∀ (u r : ℕ → ℕ) (s : ℝ), Tendsto u atTop atTop →
      Tendsto (fun i => (r i : ℝ) * d (u i)) atTop (𝓝 s) →
      Tendsto (fun i => a (u i) (r i)) atTop (𝓝 (f s))) :
    Tendsto (fun j => ∑ b ∈ Finset.range (n j), d j * a j b)
      atTop (𝓝 (∫ s in 0..T, f s)) := by
  have he : Continuous (fun t : ℝ => ∫ s in 0..t, f s) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun (_ : ℝ) s => f s) (hc.comp continuous_snd) continuous_id
  have hb := (he.tendsto T).comp ht
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨η,hη,hp⟩ := shrink (T+1) (half_pos hε)
  filter_upwards [grid_uniform hd hl ht hc ha hη,ht.eventually_lt_const
    (show T < T+1 by linarith),Metric.tendsto_nhds.mp hb _ (half_pos hε)] with j hj ht' hc'
  refine lt_of_le_of_lt (dist_triangle _ _ _) ((add_lt_add_of_le_of_lt ?_ hc').trans_eq
    (add_halves ε))
  rw [Real.dist_eq]
  exact (grid_error hc (a j) (hd j) hj).trans
    ((mul_le_mul_of_nonneg_right ht'.le hη.le).trans hp)
end Inner

#print axioms Inner.grid_error
#print axioms Inner.riemann
end SixBirdsBH.Replica.Gravitational.MarkedLimit
