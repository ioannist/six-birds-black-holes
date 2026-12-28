import SixBirdsBH.Replica.Gravitational.FrozenReturn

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
variable {μ : ℕ → Measure W} [∀ d, IsProbabilityMeasure (μ d)]

/-- A property holds on this filter if its exceptional outer probability
vanishes on the selected physical sizes. Intersect only finitely many
fixed tests before passing to the limit. -/
def draws (μ : ℕ → Measure W) [∀ d, IsProbabilityMeasure (μ d)]
    (n : ℕ → ℕ) : Filter (ℕ × W) where
  sets := {s | Tendsto (fun j => (μ (n j)).real {w | (n j,w) ∉ s}) atTop (𝓝 0)}
  univ_sets := by simp
  sets_of_superset := by
    intro x y hx hy
    refine squeeze_zero (fun _ => measureReal_nonneg) (fun j => measureReal_mono ?_) hx
    exact fun w hw he => hw (hy he)
  inter_sets := by
    intro x y hx hy
    have hu := Tendsto.add hx hy
    rw [add_zero] at hu
    refine squeeze_zero (fun _ => measureReal_nonneg) (fun j => ?_) hu
    exact (measureReal_mono (show {w | (n j,w) ∉ x ∩ y} ⊆
      {w | (n j,w) ∉ x} ∪ {w | (n j,w) ∉ y} by
        intro w hw
        by_cases he : (n j,w) ∈ x
        · exact Or.inr fun ht => hw ⟨he,ht⟩
        · exact Or.inl he)).trans (measureReal_union_le _ _)

theorem sizes (μ : ℕ → Measure W) [∀ d, IsProbabilityMeasure (μ d)]
    (hn : Tendsto n atTop atTop) : Tendsto Prod.fst (draws μ n) atTop := by
  refine tendsto_atTop.2 fun k => ?_
  change Tendsto (fun j => (μ (n j)).real {w | ¬k ≤ n j}) atTop (𝓝 0)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hn.eventually (eventually_ge_atTop k)] with j hj
  simp [hj]

theorem of_mean (hn : Tendsto n atTop atTop) {f : ℕ → W → ℝ}
    (hi : ∀ d, 2 ≤ d → Integrable (f d) (μ d)) (hp : ∀ d w, 0 ≤ f d w)
    (ht : Tendsto (fun j => ∫ w, f (n j) w ∂μ (n j)) atTop (𝓝 0)) :
    Tendsto (fun p => f p.1 p.2) (draws μ n) (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  change Tendsto (fun j => (μ (n j)).real {w | ¬dist (f (n j) w) 0 < ε}) atTop (𝓝 0)
  simp_rw [Real.dist_eq,sub_zero,abs_of_nonneg (hp _ _),not_lt]
  have hu := ht.div_const ε
  rw [zero_div] at hu
  refine squeeze_zero' (.of_forall fun _ => measureReal_nonneg) ?_ hu
  filter_upwards [hn.eventually (eventually_ge_atTop 2)] with j hj
  exact (le_div_iff₀' hε).mpr
    (mul_meas_ge_le_integral_of_nonneg (.of_forall (hp _)) (hi _ hj) ε)

theorem of_small (hn : Tendsto n atTop atTop) {f : ℕ → W → ℝ} (hf : Small μ f) :
    Tendsto (fun p => f p.1 p.2) (draws μ n) (𝓝 0) := by
  refine of_mean hn (fun d hd => by simpa using hf.int d hd 1) hf.nn ?_
  simpa only [Function.comp_def,pow_one] using (hf.lim 1 (by decide)).comp hn

theorem to_mean {f : ℕ → W → ℝ} (hf : ∀ d, Measurable (f d)) (hb : ∀ d w, |f d w| ≤ F)
    (ht : Tendsto (fun p => f p.1 p.2) (draws μ n) (𝓝 L)) :
    Tendsto (fun j => ∫ w, |f (n j) w - L| ∂μ (n j)) atTop (𝓝 0) := by
  refine RecordKernel.mean (μ := fun j => μ (n j)) (F := F + |L|)
    (f := fun j w => |f (n j) w - L|) (fun _ => ((hf _).sub measurable_const).abs)
    (fun _ _ => abs_nonneg _) (fun _ w =>
      (abs_sub _ _).trans (add_le_add (hb _ w) le_rfl)) (fun ε hε => ?_)
  have hu := Metric.tendsto_nhds.mp ht ε hε
  change Tendsto (fun j => (μ (n j)).real {w | ¬dist (f (n j) w) L < ε}) atTop (𝓝 0) at hu
  simpa only [Real.dist_eq,not_lt] using hu

#print axioms sizes
#print axioms of_mean
#print axioms of_small
#print axioms to_mean
end SixBirdsBH.Replica.Gravitational.MarkedLimit
