import SixBirdsBH.Replica.Gravitational.MarkedProcess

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
variable {u v s t : ℝ}

theorem survival_le (ht : 0 ≤ t) (hu : 0 ≤ u) : Real.exp (-t*u) ≤ 1 :=
  Real.exp_le_one_iff.mpr (by rw [neg_mul]; exact neg_nonpos.mpr (mul_nonneg ht hu))

theorem survival (ht : 0 ≤ t) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    |Real.exp (-t*u) - Real.exp (-t*v)| ≤ t * |u-v| := by
  have he (x y : ℝ) (hx : 0 ≤ x) : Real.exp (-t*x) - Real.exp (-t*y) ≤ t * |x-y| := by
    calc
      _ = Real.exp (-t*x) * (1 - Real.exp (t*(x-y))) := by
        rw [mul_sub,mul_one,← Real.exp_add]
        ring_nf
      _ ≤ Real.exp (-t*x) * (t * |x-y|) := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        have hle := mul_le_mul_of_nonneg_left (neg_le_abs (x-y)) ht
        nlinarith only [hle,Real.add_one_le_exp (t*(x-y))]
      _ ≤ _ := mul_le_of_le_one_left (by positivity) (survival_le ht hx)
  exact abs_sub_le_iff.mpr ⟨he _ _ hu,by rw [abs_sub_comm u v]; exact he _ _ hv⟩

theorem survival_change (ht : 0 ≤ t) (ht' : t ≤ T) (hu : 0 ≤ u) (hv : 0 ≤ v)
    {x y : ℝ} (hy : |y| ≤ M) :
    |Real.exp (-t*u)*x - Real.exp (-t*v)*y| ≤ |x-y| + (T*M)*|u-v| := by
  have hm := (abs_nonneg _).trans hy
  rw [show Real.exp (-t*u)*x - Real.exp (-t*v)*y =
    Real.exp (-t*u)*(x-y) + (Real.exp (-t*u) - Real.exp (-t*v))*y by ring]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul,abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_left (abs_nonneg _) (survival_le ht hu)
  · rw [abs_mul,mul_right_comm T]
    exact mul_le_mul ((survival ht hu hv).trans (mul_le_mul_of_nonneg_right ht' (abs_nonneg _)))
      hy (abs_nonneg _) (mul_nonneg (ht.trans ht') (abs_nonneg _))

theorem flow_change (ht : 0 ≤ t) (ht' : t ≤ T) (hu : 0 ≤ u) (hv : 0 ≤ v)
    {f b : ℝ → ℝ} (hf : Continuous f) (hb : Continuous b)
    (hM : ∀ s ∈ Icc 0 T, |b s| ≤ M) (hL : ∀ s ∈ Icc 0 T, |f s-b s| ≤ L) :
    |(∫ s in 0..t, Real.exp (-(t-s)*u)*f s) -
      ∫ s in 0..t, Real.exp (-(t-s)*v)*b s| ≤ T * (L + (T*M)*|u-v|) := by
  rw [← intervalIntegral.integral_sub
    ((show Continuous (fun s => Real.exp (-(t-s)*u)*f s) by fun_prop).intervalIntegrable _ _)
    ((show Continuous (fun s => Real.exp (-(t-s)*v)*b s) by fun_prop).intervalIntegrable _ _),
    ← Real.norm_eq_abs]
  have h0 : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,ht.trans ht'⟩
  have h1 := (abs_nonneg _).trans (hM _ h0)
  have h2 := (abs_nonneg _).trans (hL _ h0)
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := L+(T*M)*|u-v|) ?_).trans ?_
  · intro s hs
    rw [Set.uIoc_of_le ht] at hs
    have he : s ∈ Icc 0 T := ⟨hs.1.le,hs.2.trans ht'⟩
    rw [Real.norm_eq_abs]
    exact (survival_change (sub_nonneg.mpr hs.2) ((sub_le_self _ he.1).trans ht')
      hu hv (hM _ he)).trans (add_le_add (hL _ he) le_rfl)
  · rw [sub_zero,abs_of_nonneg ht,mul_comm]
    have := ht.trans ht'
    exact mul_le_mul_of_nonneg_right ht' (by positivity)

variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]

theorem score_bound (V : Score H Y) (T : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc 0 T, ∀ p x, |V ((t,p),x)| ≤ M := by
  have hc : IsCompact ((Icc 0 T ×ˢ (univ : Set H)) ×ˢ (univ : Set Y)) :=
    (isCompact_Icc.prod isCompact_univ).prod isCompact_univ
  obtain ⟨M,hM⟩ := hc.exists_bound_of_continuousOn V.continuous.continuousOn
  exact ⟨max M 0,le_max_right _ _,fun _ ht p x =>
    (hM ((_,p),x) ⟨⟨ht,mem_univ _⟩,mem_univ _⟩).trans (le_max_left _ _)⟩

#print axioms survival
#print axioms survival_change
#print axioms flow_change
#print axioms score_bound
end SixBirdsBH.Replica.Gravitational.MarkedLimit
