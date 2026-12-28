import SixBirdsBH.Replica.Gravitational.MarkedReturn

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
variable {d : ℕ → ℝ} {a : ℕ → ℕ → ℝ} {f : ℝ → ℝ}

/-- Convergence at every moving grid point controls the whole interval
containing the point, even when the horizon moves. -/
theorem grid_uniform (hd : ∀ j, 0 ≤ d j) (hl : Tendsto d atTop (𝓝 0))
    (ht : Tendsto (fun j => (n j : ℝ) * d j) atTop (𝓝 T))
    (hc : Continuous f)
    (ha : ∀ (u r : ℕ → ℕ) (s : ℝ), Tendsto u atTop atTop →
      Tendsto (fun i => (r i : ℝ) * d (u i)) atTop (𝓝 s) →
      Tendsto (fun i => a (u i) (r i)) atTop (𝓝 (f s)))
    (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ b < n j, ∀ s ∈ Icc ((b:ℝ)*d j) (b*d j+d j),
      |a j b - f s| ≤ ε := by
  by_contra hb
  rw [eventually_atTop] at hb
  push Not at hb
  choose u hu r hr x hx hx' using hb
  have hU : Tendsto u atTop atTop := tendsto_atTop_mono hu tendsto_id
  have he : ∀ᶠ i in atTop, x i ∈ Icc 0 (T+1) := by
    filter_upwards [(ht.comp hU).eventually_lt_const (show T < T+1 by linarith)] with i hi
    have hu' : ((r i:ℝ)+1) ≤ n (u i) := by exact_mod_cast hr i
    refine ⟨le_trans (mul_nonneg (Nat.cast_nonneg _) (hd _)) (hx i).1, (hx i).2.trans ?_⟩
    simpa only [add_mul,one_mul] using
      (mul_le_mul_of_nonneg_right hu' (hd (u i))).trans hi.le
  obtain ⟨s,_,v,hv,hs⟩ := isCompact_Icc.tendsto_subseq' he.frequently
  have hv' := hv.tendsto_atTop
  have hg : Tendsto (fun i => (r (v i) : ℝ) * d (u (v i))) atTop (𝓝 s) := by
    have hm := hs.sub (hl.comp (hU.comp hv'))
    rw [sub_zero] at hm
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hm hs
      (fun i => sub_le_iff_le_add.mpr (hx (v i)).2) (fun i => (hx (v i)).1)
  have he' := (ha (u ∘ v) (r ∘ v) s (hU.comp hv') hg).sub
    ((hc.tendsto s).comp hs)
  rw [sub_self] at he'
  have ha' := he'.abs
  rw [abs_zero] at ha'
  obtain ⟨j,hj⟩ := (ha'.eventually_lt_const hε).exists
  exact (not_lt.mpr hj.le) (hx' (v j))
end Inner

#print axioms Inner.grid_uniform
end SixBirdsBH.Replica.Gravitational.MarkedLimit
