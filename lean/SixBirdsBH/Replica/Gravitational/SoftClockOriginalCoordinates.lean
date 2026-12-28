import SixBirdsBH.Replica.Gravitational.SoftClockAssembly

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.SoftClock
open Matrix Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Matrix BigOperators Matrix.Norms.L2Operator
set_option maxHeartbeats 1500000

open Metric Polynomial Polynomial.Chebyshev

-- The corresponding lemmas in BohrNativeCouplingMoment are private.
-- Here measurability is required before sampling the field evaluations.
theorem series_meas {Ω E ι : Type*} [MeasurableSpace Ω] [Countable ι]
    [NormedAddCommGroup E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E]
    (f : ι → Ω → E) (hf : ∀ i, Measurable (f i)) :
    Measurable (fun x => ∑' i, f i x) := by
  classical
  letI : Encodable ι := Encodable.ofCountable ι
  have hS : MeasurableSet {x : Ω | Summable (fun i => f i x)} := by
    have hEq : {x : Ω | Summable (fun i => f i x)} =
        ⋂ k : ℕ, ⋃ s : Finset ι, ⋂ t : Finset ι, ⋂ (_ : Disjoint t s),
          {x : Ω | ‖∑ i ∈ t, f i x‖ < ((k : ℝ) + 1)⁻¹} := by
      ext x
      simp only [Set.mem_setOf_eq, Set.mem_iInter, Set.mem_iUnion, summable_iff_vanishing_norm]
      constructor
      · intro h k
        exact h ((k : ℝ) + 1)⁻¹ (by positivity)
      · intro h ε hε
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
        obtain ⟨s, hs⟩ := h k
        exact ⟨s, fun t ht => (hs t ht).trans (by simpa only [one_div] using hk)⟩
    rw [hEq]
    refine MeasurableSet.iInter fun k => MeasurableSet.iUnion fun s =>
      MeasurableSet.iInter fun t => MeasurableSet.iInter fun _ => ?_
    exact measurableSet_Iio.preimage ((Finset.measurable_sum t fun i _ => hf i).norm)
  let seq (n : ℕ) : Finset ι :=
    (Finset.range n).biUnion fun k => (Encodable.decode (α := ι) k).toFinset
  have hseq : Tendsto seq atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    refine ⟨(b.image Encodable.encode).sup id + 1, fun n hn i hi => ?_⟩
    simp only [seq, Finset.mem_biUnion, Finset.mem_range, Option.mem_toFinset]
    refine ⟨Encodable.encode i, ?_, Encodable.encodek i⟩
    have hle : Encodable.encode i ≤ (b.image Encodable.encode).sup id :=
      Finset.le_sup (f := id) (Finset.mem_image_of_mem _ hi)
    omega
  let g (n : ℕ) (x : Ω) : E := if Summable (fun i => f i x) then ∑ i ∈ seq n, f i x else 0
  have hg (n : ℕ) : Measurable (g n) :=
    Measurable.ite hS (Finset.measurable_sum _ fun i _ => hf i) measurable_const
  refine measurable_of_tendsto_metrizable hg (tendsto_pi_nhds.mpr fun x => ?_)
  by_cases hx : Summable (fun i => f i x)
  · simp only [g, if_pos hx]
    exact hx.hasSum.comp hseq
  · simp only [g, if_neg hx, tsum_eq_zero_of_not_summable hx]
    exact tendsto_const_nhds


theorem clipped_meas {W : Type*} [MeasurableSpace W]
    {D : ℕ} {lam b₀ : ℝ} (h : 0 < lam) (μ : Measure W) (raw : W → Fin D → ℝ)
    (hraw : Measurable raw) :
    Measurable (bohrNativeClippedSpectrum μ raw lam b₀) := by
  let a := bohrRawRadius lam
  have ha : 0 < a := div_pos (by norm_num)
    (Real.sqrt_pos.mpr (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr h))))
  have hrawi (j : Fin D) : Measurable fun w => raw w j := (measurable_pi_apply j).comp hraw
  have htrace (m : ℕ) : Measurable fun w =>
      ∑ j : Fin D, (T ℝ ((m : ℤ) + 1)).eval (raw w j / a) :=
    Finset.measurable_sum _ fun j _ =>
      (Polynomial.continuous _).measurable.comp ((hrawi j).div_const a)
  have hward (m : ℕ) : Measurable (bohrWardMode lam m) := by
    unfold bohrWardMode
    exact measurable_const.mul
      (((Polynomial.continuous _).measurable.comp (measurable_id.div_const _)).mul
        ((bohr_raw_q_profile_smooth h).continuous.measurable.inv))
  refine measurable_pi_lambda _ fun i => ?_
  unfold bohrNativeClippedSpectrum bohrScalarModeClip hardBohrLatentSpectrum bohrLatentCorrection
  refine measurable_const.max (measurable_const.min ((hrawi i).add ?_))
  refine series_meas (fun m w =>
      bohrAnnularModeAmplitude lam b₀ m *
        bohrScalarModeClip ((D : ℝ) ^ (1 / 8 : ℝ) * (m + 1 : ℝ) ^ 2 * bohrWardModeClipPrice lam m)
          ((∑ j : Fin D, (T ℝ ((m : ℤ) + 1)).eval (raw w j / a)) -
            ∫ t, ∑ j : Fin D, (T ℝ ((m : ℤ) + 1)).eval (raw t j / a) ∂μ) / (D : ℝ) *
        bohrWardMode lam m (raw w i)) fun m => ?_
  have hclip : Measurable fun w =>
      bohrScalarModeClip ((D : ℝ) ^ (1 / 8 : ℝ) * (m + 1 : ℝ) ^ 2 * bohrWardModeClipPrice lam m)
        ((∑ j : Fin D, (T ℝ ((m : ℤ) + 1)).eval (raw w j / a)) -
          ∫ t, ∑ j : Fin D, (T ℝ ((m : ℤ) + 1)).eval (raw t j / a) ∂μ) :=
    measurable_const.max (measurable_const.min ((htrace m).sub_const _))
  exact ((measurable_const.mul hclip).div_const _).mul ((hward m).comp (hrawi i))



variable {D : ℕ}

theorem centered_modes (l : ℝ) (μ : Measure Sample)
    (hl : μ.map (readRaw D) = wallLaw l D) (w : Sample) :
    bohrNativeAnnularModes μ (readRaw D) l w =
    bohrNativeAnnularModes (wallLaw l D) id l (readRaw D w) := by
  funext n
  let m (x : ListOf D) := ∑ i, bohrWardTraceMode l n (x i)
  have hc : Continuous m := continuous_finset_sum _ (fun i _ =>
    (Polynomial.continuous _).comp ((continuous_apply i).div_const _))
  have he : (∫ t, m (readRaw D t) ∂μ) = ∫ y, m y ∂wallLaw l D := by
    rw [← hl]
    exact (integral_map (read_meas D).aemeasurable hc.aestronglyMeasurable).symm
  exact congrArg (fun c => m (readRaw D w)-c) he

def oldZ (l a : ℝ) (t : ListOf D) := bohrNativeClippedSpectrum (wallLaw l D) id l a t

theorem frozen_original (l a : ℝ) (μ : Measure Sample)
    (hl : μ.map (readRaw D) = wallLaw l D) (w : Sample) :
    frozen μ l a D w = oldZ l a (readRaw D w) := by
  funext i
  have he := centered_modes l μ hl w
  exact congrArg (fun X => clipAt l (readRaw D w i + bohrLatentCorrection D
      (bohrAnnularModeAmplitude l a) (bohrWardModeClipPrice l) X
      (bohrWardMode l) (readRaw D w i))) he

#print axioms series_meas
#print axioms clipped_meas
#print axioms centered_modes
#print axioms frozen_original
end SixBirdsBH.Replica.Gravitational.SoftClock
