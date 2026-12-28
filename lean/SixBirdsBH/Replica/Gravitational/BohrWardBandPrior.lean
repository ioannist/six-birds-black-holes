import SixBirdsBH.Replica.Gravitational.BohrWardEmpiricalEnergy
import SixBirdsBH.Replica.Gravitational.BohrSourcePriors

/-! A positive-mass band has a population and a Gibbs denominator of order
the dimension on the actual Ward-corrected energy sample. -/

noncomputable section
open Filter MeasureTheory Set Finset
open scoped Topology ENNReal

namespace SixBirdsBH.Replica.Gravitational
open BohrThermalEmissionContinuumReturn

private theorem continuous_band_minorant (ν : ProbabilityMeasure ℝ) {a b : ℝ}
    (ha : (ν : Measure ℝ) {a} = 0) (hb : (ν : Measure ℝ) {b} = 0)
    (hm : 0 < (ν : Measure ℝ) (Icc a b)) :
    ∃ f : ℝ → ℝ, Continuous f ∧ (∀ x, 0 ≤ f x) ∧
      (∀ x, f x ≤ (Icc a b).indicator (1 : ℝ → ℝ) x) ∧
      0 < ∫ x, f x ∂(ν : Measure ℝ) := by
  let f (x : ℝ) := max 0 (min 1 (min (x-a) (b-x)))
  have hf : Continuous f := by unfold f; fun_prop
  have hnonneg (x : ℝ) : 0 ≤ f x := le_max_left _ _
  have hle (x : ℝ) : f x ≤ 1 := max_le zero_le_one (min_le_left _ _)
  have hs : Function.support f = Ioo a b := by
    ext x
    change (f x ≠ 0) ↔ a < x ∧ x < b
    rw [ne_comm, ← (hnonneg x).lt_iff_ne]
    simp [f]
  have hbdry : (ν : Measure ℝ) ({a,b} : Set ℝ) = 0 := by
    rw [← Set.singleton_union]
    exact measure_union_null ha hb
  have hi : 0 < (ν : Measure ℝ) (Ioo a b) := by
    apply hm.trans_le
    have hsub : Icc a b ⊆ Ioo a b ∪ {a,b} := by
      intro x hx
      rcases lt_or_eq_of_le hx.1 with hax | hax
      · rcases lt_or_eq_of_le hx.2 with hxb | hxb
        · exact Or.inl ⟨hax,hxb⟩
        · exact Or.inr (by simp [hxb])
      · exact Or.inr (by simp [← hax])
    exact (measure_mono hsub).trans (by simpa [hbdry] using
      (measure_union_le (Ioo a b) ({a,b} : Set ℝ) (μ := (ν : Measure ℝ))))
  refine ⟨f,hf,hnonneg,?_,?_⟩
  · intro x
    by_cases hx : x ∈ Icc a b
    · simpa [hx] using hle x
    · have hnot : x ∉ Function.support f := by
        rw [hs]
        exact fun h => hx (Ioo_subset_Icc_self h)
      simp [Function.notMem_support.mp hnot,hx]
  · have hfn : Integrable f (ν : Measure ℝ) :=
      Integrable.of_bound hf.aestronglyMeasurable 1 (ae_of_all _ fun x => by
        simpa [Real.norm_eq_abs,abs_of_nonneg (hnonneg x)] using hle x)
    rw [integral_pos_iff_support_of_nonneg hnonneg hfn,hs]
    exact hi

private theorem hard_bohr_energy_cap {d : ℕ} {a C : ℝ} (ha : 0 < a) (hC : 0 ≤ C)
    (y : Fin d → ℝ) (i : Fin d) : hardBohrEnergy a C y i ≤ 2*C := by
  have hclip : -a ≤ min a (max (-a) (y i)) := le_min (by linarith) (le_max_left _ _)
  have hbound : -1 ≤ min a (max (-a) (y i))/a := by
    exact (le_div_iff₀ ha).mpr (by simpa using hclip)
  unfold hardBohrEnergy
  simpa only [mul_comm C 2] using mul_le_mul_of_nonneg_left (show 1 -
    min a (max (-a) (y i))/a ≤ 2 by linarith) hC

private theorem ward_band_prior_of_test {d : ℕ} (hd : 0 < d) {a C β lo hi p : ℝ}
    (ha : 0 < a) (hC : 0 ≤ C) (hβ : 0 ≤ β) (hp : 0 < p)
    (y : Fin d → ℝ) (f : ℝ → ℝ)
    (hf : ∀ x, f x ≤ (Icc lo hi).indicator (1 : ℝ → ℝ) x)
    (ht : p ≤ wardEmpiricalEnergyTest a C f y) :
    let E := hardBohrEnergy a C y
    let S := univ.filter (fun i => E i ∈ Icc lo hi)
    let w := fun i => Real.exp (-(β * E i))
    let z := Real.exp (-(β * (2*C)))
    (d : ℝ)*p ≤ S.card ∧
    (d : ℝ)*p*z ≤ ∑ j ∈ S, w j ∧
    (∑ i, BohrSourcePriors.population w S i) = 1 ∧
    ∀ i, 0 ≤ BohrSourcePriors.population w S i ∧
      BohrSourcePriors.population w S i ≤ 1/((d : ℝ)*p*z) := by
  intro E S w z
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hcard : (d : ℝ)*p ≤ S.card := by
    have hsum : ∑ i, f (E i) ≤ (S.card : ℝ) := by
      simpa [S, Set.indicator, Finset.sum_boole] using
        (Finset.sum_le_sum (s := (univ : Finset (Fin d))) fun i _ => hf (E i))
    rw [wardEmpiricalEnergyTest, ← div_eq_inv_mul] at ht
    exact (by simpa [mul_comm] using (le_div_iff₀ hd').mp ht : (d : ℝ)*p ≤ ∑ i, f (E i)).trans hsum
  have hw (i : Fin d) : z ≤ w i ∧ w i ≤ 1 := by
    exact ⟨Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left
      (hard_bohr_energy_cap ha hC y i) hβ)),Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (mul_nonneg hβ (hard_bohr_energy_nonneg ha hC y i)))⟩
  have hz : 0 < z := Real.exp_pos _
  have hsum : (S.card : ℝ)*z ≤ ∑ i ∈ S, w i := by
    simpa [nsmul_eq_mul] using (Finset.sum_le_sum (s := S) fun i _ => (hw i).1)
  have hlower := (mul_le_mul_of_nonneg_right hcard hz.le).trans hsum
  exact ⟨hcard,hlower,BohrSourcePriors.normalized_selection w S
    (fun i => ⟨(Real.exp_pos _).le,(hw i).2⟩) (mul_pos (mul_pos hd' hp) hz) hlower⟩

/-- Along the selected native wall draws, a positive-mass energy band
has a deterministic population fraction and Gibbs denominator floor
with probability tending to one. -/
theorem ward_band_prior_on_native_wall (bey : BohrBeyRigidity.BeyTheorem24)
    {lam b₀ C β lo hi : ℝ} (hlam : 0 < lam) (hb₀ : 0 < b₀) (hC : 0 < C) (hβ : 0 ≤ β)
    (hm : 0 < (bohrEquilibriumEnergyLaw hlam C : Measure ℝ) (Icc lo hi))
    (D : ℕ → ℕ) (hD : ∀ n, 2 ≤ D n) (hDlim : Tendsto D atTop atTop) :
    let q := canonicalHeatQ lam
    let b := bohrRawWallScale q * bohrRawWallFactor q
    let a := bohrRawRadius lam
    let μ (n : ℕ) := bohrRawSpectrumLaw (D n) (bohrRawPotential q) (-b) b
    let y (n : ℕ) := hardBohrLatentSpectrum (μ n) id a
      (bohrAnnularModeAmplitude lam b₀) (bohrWardModeClipPrice lam) (bohrWardMode lam)
    ∃ p : ℝ, 0 < p ∧
      Tendsto (fun n => (μ n).real {s |
        let E := hardBohrEnergy a C (y n s)
        let S := univ.filter (fun i => E i ∈ Icc lo hi)
        let w := fun i => Real.exp (-(β * E i))
        let z := Real.exp (-(β * (2*C)))
        ¬ ((D n : ℝ)*p ≤ S.card ∧
          (D n : ℝ)*p*z ≤ ∑ j ∈ S, w j ∧
          (∑ i, BohrSourcePriors.population w S i) = 1 ∧
          ∀ i, 0 ≤ BohrSourcePriors.population w S i ∧
            BohrSourcePriors.population w S i ≤ 1/((D n : ℝ)*p*z))}) atTop (𝓝 0) := by
  intro q b a μ y
  let ν := bohrEquilibriumEnergyLaw hlam C
  obtain ⟨f,hf,_,hminor,hint⟩ := continuous_band_minorant ν
    (bohr_equilibrium_energy_atomless hlam hC lo) (bohr_equilibrium_energy_atomless hlam hC hi) hm
  let p := (∫ x, f x ∂(ν : Measure ℝ))/2
  have hp : 0 < p := half_pos hint
  refine ⟨p,hp,squeeze_zero_norm' ?_
    (ward_empirical_energy_weak_in_probability bey (C := C) hlam hb₀ D hD hDlim f hf hp)⟩
  filter_upwards with n
  rw [Real.norm_of_nonneg measureReal_nonneg]
  haveI : IsProbabilityMeasure (μ n) :=
    (bohr_soft_actual_raw_spacing_normalized (hD n) (Real.exp_pos _)
      (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hlam))).1
  apply ENNReal.toReal_mono (measure_ne_top (μ n) _)
  apply measure_mono
  intro s hs
  by_contra hb
  change ¬ p < |wardEmpiricalEnergyTest a C f (y n s) - ∫ x, f x ∂(ν : Measure ℝ)| at hb
  have ht := (abs_le.mp (le_of_not_gt hb)).1
  have hP : p ≤ wardEmpiricalEnergyTest a C f (y n s) := by dsimp [p] at ht ⊢; linarith
  exact hs (ward_band_prior_of_test (Nat.zero_lt_two.trans_le (hD n))
    (bohr_raw_radius_lt_wall hlam).1 hC.le hβ hp (y n s) f hminor hP)

#print axioms ward_band_prior_on_native_wall

end SixBirdsBH.Replica.Gravitational
