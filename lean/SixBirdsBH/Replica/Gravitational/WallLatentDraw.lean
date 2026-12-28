import SixBirdsBH.Replica.Gravitational.WallLatentModes

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.WallInverse
open Filter MeasureTheory MeasureTheory.Measure Set Real
open scoped ENNReal Topology Interval
set_option maxHeartbeats 650000

open BohrThermalEmissionContinuumReturn BohrBeyEquilibrium
variable {lam : ℝ} {f g : ℝ → ℝ}

open BohrSpectralQuantiles
variable {D : ℕ} {a b C K : ℝ} (hl : 0 < lam) (hd : 0 < D)

variable {X : Fin D → ℝ}

variable {V v : ℝ → ℝ}

open BohrBeyRigidity

variable (bey : BeyTheorem24)


variable {b₀ : ℝ} (hb₀ : 0 < b₀) (m : ℕ)


/-- Public local form of the measurable series argument in BohrNativeCouplingMoment.
It includes points outside the sampling wall where a series need not converge. -/
theorem countable_measurable_sum {Ω E ι : Type*} [MeasurableSpace Ω] [Countable ι]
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


include hl in
theorem mode_measurable : Measurable (bohrWardMode lam m) := by
  unfold bohrWardMode
  exact measurable_const.mul
    (((Polynomial.continuous _).measurable.comp (measurable_id.div_const _)).mul
      ((bohr_raw_q_profile_smooth hl).continuous.measurable.inv))

include hl in
theorem shift_measurable (b₀ : ℝ) {y : (Fin D → ℝ) → ℝ} (hy : Measurable y) :
    Measurable (fun X => shiftField lam b₀ X (y X)) := by
  simp_rw [field_eq]
  refine measurable_const.mul
    (countable_measurable_sum (fun m X => modeValue lam b₀ (y X) m X) fun m => ?_)
  exact (measurable_const.mul ((mode_measurable hl m).comp hy)).mul
    (clip_cont m lam D).measurable

def displaced (lam b₀ : ℝ) (v : ℕ → ℝ → ℝ) (D : ℕ) (X : Fin D → ℝ) (i : Fin D) :=
  X i + shiftField lam b₀ X (X i) + ((D:ℝ)⁻¹)^2 * v D (X i)

theorem displaced_eq (lam b₀ : ℝ) (v : ℕ → ℝ → ℝ) (X : Fin D → ℝ) (i : Fin D) :
    displaced lam b₀ v D X i =
      hardBohrLatentSpectrum (law lam D) id (bohrRawRadius lam) (bohrAnnularModeAmplitude lam b₀)
        (bohrWardModeClipPrice lam) (bohrWardMode lam) X i + ((D:ℝ)⁻¹)^2 * v D (X i) := rfl

include hl in
theorem displaced_measurable (b₀ : ℝ) {v : ℕ → ℝ → ℝ} (hv : Measurable (v D)) :
    Measurable (displaced lam b₀ v D) :=
  measurable_pi_lambda _ fun i =>
    ((measurable_pi_apply i).add (shift_measurable hl b₀ (measurable_pi_apply i))).add
      (measurable_const.mul (hv.comp (measurable_pi_apply i)))

#print axioms countable_measurable_sum
#print axioms mode_measurable
#print axioms shift_measurable
#print axioms displaced
#print axioms displaced_eq
#print axioms displaced_measurable
end SixBirdsBH.Replica.Gravitational.WallInverse
