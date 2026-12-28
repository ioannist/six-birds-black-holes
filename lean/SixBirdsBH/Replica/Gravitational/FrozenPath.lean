import SixBirdsBH.Replica.Gravitational.FrozenAlignment

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.SourceLimit
open Matrix Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Matrix BigOperators Matrix.Norms.L2Operator
set_option maxHeartbeats 480000
open SoftClock TwinRecord HardRecord BohrSpectralQuantiles BohrBeyEquilibrium BohrThermalEmissionContinuumReturn BohrBeyRigidity
variable {l a C β lo hi Φ M K L q g Ω T F S : ℝ} {D : ℕ}
variable {W : Type*} [MeasurableSpace W]

variable {n : ℕ → ℕ} (h : 0 < l)

/-- Apply a whole-sequence uniform-continuity result at just the physical
sizes. Fill unused sizes with the comparison grid itself. -/
theorem restrict_grid (hn : Tendsto n atTop atTop) (s : ∀ d, ListOf d)
    (hs : OrderedLaw h n s) (F : ∀ d, ListOf d → ℝ)
    (hf : ∀ x : (∀ d, ListOf d), (∀ d, UnitBand l (x d)) →
      Tendsto (fun d => ‖x d - quant h d‖) atTop (𝓝 0) →
      Tendsto (fun d => F d (x d)) atTop (𝓝 0)) :
    Tendsto (fun j => F (n j) (s (n j))) atTop (𝓝 0) := by
  classical
  let x (d : ℕ) := if d ∈ range n then s d else quant h d
  have he (j) : x (n j) = s (n j) := if_pos (mem_range_self j)
  have hx (d) : UnitBand l (x d) := by
    by_cases hd : d ∈ range n
    · obtain ⟨j,rfl⟩ := hd
      rw [he]; exact hs.band j
    · simp only [x,if_neg hd]; exact quant_band h _
  have ht := aligned hs (quant_ordered h hn)
  have hlim : Tendsto (fun d => ‖x d - quant h d‖) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    obtain ⟨k,hk⟩ := eventually_atTop.1 (Metric.tendsto_nhds.mp ht ε hε)
    filter_upwards [eventually_gt_atTop ((Finset.range k).sup n)] with d hd
    by_cases hv : d ∈ range n
    · obtain ⟨j,rfl⟩ := hv
      rw [he]
      exact hk j (le_of_not_gt fun hj =>
        hd.not_ge (Finset.le_sup (f := n) (Finset.mem_range.mpr hj)))
    · rw [show x d = quant h d from if_neg hv]; simpa using hε
  simpa only [Function.comp_def,he] using (hf x hx hlim).comp hn

def oldGrid (l : ℝ) (R : ∀ d, Reference d) (d : ℕ) := oldLevel l (R d).r
def bare (l : ℝ) (R : Reference D) := matter l R.e R.W
def removed (l : ℝ) (R : Reference D) := off l R.e R.W

theorem quantile_off (R : ∀ d, Reference d) (hn : Tendsto n atTop atTop)
    (hs : OrderedLaw h n (oldGrid l R)) :
    Tendsto (fun j => ‖Cquant h (R (n j)) - removed l (R (n j))‖) atTop (𝓝 0) := by
  have hu := restrict_grid h hn _ hs
    (fun d x => ∑' k, costOf l (quant h d) x k) (fun x hx ht =>
      price_zero h (quant_band h) hx (by simpa only [norm_sub_rev] using ht))
  have he := (hu.rexp.sub_const 1).mul_const (offPrice l)
  rw [Real.exp_zero,sub_self,zero_mul] at he
  refine squeeze_zero (fun _ => norm_nonneg _) (fun j => ?_) he
  exact (error_from_ratio h (quant_band h _) (hs.band j) (removed l (R (n j)))).trans
    (mul_le_mul_of_nonneg_left (off_le _ _ _) (sub_nonneg.mpr (Real.one_le_exp_iff.mpr
      (tsum_nonneg (cost_nn h _ _)))))

#print axioms restrict_grid
#print axioms quantile_off
end SixBirdsBH.Replica.Gravitational.SourceLimit
