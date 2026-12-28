import SixBirdsBH.Replica.Gravitational.SourceLimitSeries
import SixBirdsBH.Replica.Gravitational.SourceLimitNoise

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.SourceLimit
open Matrix Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Matrix BigOperators Matrix.Norms.L2Operator
set_option maxHeartbeats 480000
open SoftClock TwinRecord HardRecord BohrSpectralQuantiles BohrBeyEquilibrium BohrThermalEmissionContinuumReturn BohrBeyRigidity
variable {l a C β lo hi Φ M K L q g Ω T F S : ℝ} {D : ℕ}
variable {W : Type*} [MeasurableSpace W]

def quant (h : 0 < l) (d : ℕ) : ListOf d := classicalLocation h
def level (l a : ℝ) (d : ℕ) (w : Sample) := oldZ l a (readRaw d w)

theorem quant_band (h : 0 < l) (d : ℕ) : UnitBand l (quant h d) := by
  intro i
  rw [abs_div,abs_of_pos (radius_pos h),div_le_one (radius_pos h)]
  exact (raw_locations h i).1

theorem level_meas (h : 0 < l) (a : ℝ) (d : ℕ) : Measurable (level l a d) :=
  (clipped_meas h (wallLaw l d) id measurable_id).comp (read_meas d)

theorem level_band (h : 0 < l) (a : ℝ) (d : ℕ) (w : Sample) :
    UnitBand l (level l a d w) := fun i => clip_unit h (latent l a (readRaw d w) i)

theorem clamp {r x y : ℝ} (hy : |y| ≤ r) :
    |bohrScalarModeClip r x - y| ≤ |x-y| := by
  obtain ⟨hl,hu⟩ := abs_le.mp hy
  unfold bohrScalarModeClip
  rcases le_total x (-r) with hx | hx
  · rw [max_eq_left ((min_le_right _ _).trans hx),abs_of_nonpos (by linarith),
      abs_of_nonpos (by linarith)]; linarith
  rcases le_total x r with he | he
  · rw [min_eq_right he,max_eq_right hx]
  · rw [min_eq_left he,max_eq_right (by linarith),abs_of_nonneg (by linarith),
      abs_of_nonneg (by linarith)]; linarith

theorem grid_event (bey : BeyTheorem24) (h : 0 < l) (ha : 0 < a) :
    ∃ r : ℕ → ℝ, (∀ d, 0 ≤ r d) ∧ Tendsto r atTop (𝓝 0) ∧
      Tendsto (fun d => (law h ha d).real
        {w | r d < ‖level l a d w - quant h d‖}) atTop (𝓝 0) := by
  obtain ⟨_,S,hS,hshift⟩ := ward_latent_ordered_wall h ha dim two grow
  let r (d : ℕ) := (S+1)*(d:ℝ)^(-5/8:ℝ)
  have hr : Tendsto r atTop (𝓝 0) := by
    simpa only [r,Function.comp_def,neg_div,mul_zero] using
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 5/8)).comp
        tendsto_natCast_atTop_atTop).const_mul (S+1)
  have hnon (d : ℕ) : 0 ≤ r d := by unfold r; positivity
  refine ⟨r,hnon,hr,squeeze_zero_norm' ?_ (ward_uniform_rank_rigidity bey h dim two grow)⟩
  filter_upwards [hshift,eventually_ge_atTop (2:ℕ)] with d hs hd
  rw [Real.norm_of_nonneg measureReal_nonneg]
  have hu : ∀ᵐ t ∂wallLaw l (dim d),
      ∀ i, |latent l a t i - t i| ≤ S * (dim d : ℝ)^(-7/8:ℝ) :=
    hs.mono fun _ hy => hy.2.2
  rw [show dim d = d from max_eq_right hd] at hu ⊢
  let bad : Set (ListOf d) :=
    {x | ∃ i, (d : ℝ)^(-5/8:ℝ) < |x i - classicalLocation h i|}
  have hf := raw_law h ha hd
  haveI := wall_prob h hd
  apply ENNReal.toReal_mono (measure_ne_top (wallLaw l d) bad)
  refine le_trans ?_ (hf.measure_preimage_le bad)
  apply measure_mono_ae
  filter_upwards [hf.quasiMeasurePreserving.ae hu] with w hw
  intro hn
  by_contra hb
  have he := near_locations h a hd hS (readRaw d w) hw
    (fun i => le_of_not_gt fun h' => hb ⟨i,h'⟩)
  apply not_lt.mpr _ hn
  refine (pi_norm_le_iff_of_nonneg (hnon d)).mpr fun i => ?_
  rw [Real.norm_eq_abs]
  exact (clamp (x := latent l a (readRaw d w) i) (raw_locations h i).1).trans (he i)

theorem grid_small (bey : BeyTheorem24) (h : 0 < l) (ha : 0 < a)
    (F : ∀ d, ListOf d → ℝ)
    (hm : ∀ d, Measurable (fun w => F d (level l a d w)))
    (hn : ∀ d x, UnitBand l x → 0 ≤ F d x)
    (hb : ∀ d x, UnitBand l x → F d x ≤ M)
    (hl : ∀ x : (∀ d, ListOf d), (∀ d, UnitBand l (x d)) →
      Tendsto (fun d => ‖x d - quant h d‖) atTop (𝓝 0) →
      Tendsto (fun d => F d (x d)) atTop (𝓝 0)) :
    Small (law h ha) (fun d w => F d (level l a d w)) := by
  obtain ⟨r,hp,ht,he⟩ := grid_event bey h ha
  have hh (d w) : 0 ≤ F d (level l a d w) := hn d _ (level_band h a d w)
  have hu (d w) (p : ℕ) : F d (level l a d w)^p ≤ M^p :=
    pow_le_pow_left₀ (hh d w) (hb d _ (level_band h a d w)) p
  refine ⟨hm,hh,fun d _ p => under ((hm d).pow_const _) (fun w => pow_nonneg (hh d w) p)
    (fun w => hu d w p) (integrable_const _),?_⟩
  intro p hpos
  refine RecordKernel.mean (fun d => (hm d).pow_const p)
    (fun d w => pow_nonneg (hh d w) p) (fun d w => hu d w p) ?_
  intro ε hε
  have hs : ∀ᶠ d in atTop, ∀ x : ListOf d, UnitBand l x → ‖x - quant h d‖ ≤ r d →
      F d x ^ p < ε := by
    refine all_choices (fun _ x => UnitBand l x)
      (fun d x => ‖x - quant h d‖ ≤ r d) (fun d x => F d x ^ p < ε)
      (fun d => ⟨_,quant_band h d⟩)
      (.of_forall fun d => ⟨_,quant_band h d,by simpa using hp d⟩) ?_
    intro x hx hr
    have hc := (hl x hx (squeeze_zero' (.of_forall fun _ => norm_nonneg _) hr ht)).pow p
    rw [zero_pow hpos.ne'] at hc
    exact hc.eventually_lt_const hε
  refine squeeze_zero_norm' ?_ he
  filter_upwards [hs] with d hd
  rw [Real.norm_of_nonneg measureReal_nonneg]
  exact measureReal_mono (fun w hw => lt_of_not_ge fun hn' =>
    not_le.mpr (hd _ (level_band h a d w) hn') hw)

#print axioms grid_small
#print axioms quant_band
#print axioms level_meas
#print axioms level_band
#print axioms grid_event
end SixBirdsBH.Replica.Gravitational.SourceLimit
