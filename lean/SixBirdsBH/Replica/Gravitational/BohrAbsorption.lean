import SixBirdsBH.Replica.Gravitational.BohrClippingComparison

/-! Fixed positive ticks for a simple spectrum: coherent initial states
retain their full quantum evolution, while their excited population has
the exact same one-step ground hazard as the scalar rows. -/
noncomputable section
open Matrix Finset SixBirdsQGGR SixBirdsBH.Recovery SixBirdsBH.Evaporation
open scoped Matrix BigOperators ComplexOrder

namespace SixBirdsBH.Replica.Gravitational

variable {I : Type*} [Fintype I] [DecidableEq I]

private theorem bohr_channel_diagonal_entry (E : I → ℝ) (O : Matrix I I ℂ)
    (g Ω δ : ℝ) (hs : Function.Injective E) (A : Matrix I I ℂ) (j : I) :
    krausMap (finiteEmissionOperations E O g Ω δ) A j j =
      krausMap (finiteEmissionOperations E O g Ω δ) (diagonal fun i => A i i) j j := by
  simp only [krausMap, Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro k _
  let K := finiteEmissionOperations E O g Ω δ k
  change ((K * A) * Kᴴ) j j = ((K * diagonal fun i => A i i) * Kᴴ) j j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : i = l
  · subst l; simp
  · rw [Matrix.diagonal_apply_ne _ h, mul_zero, zero_mul]
    by_cases hK : K j i = 0
    · rw [hK, zero_mul, zero_mul]
    · have hL : K j l = 0 := by
        by_contra hn
        have he := finite_emission_entry_energy E O g Ω δ k hK
        have hl := finite_emission_entry_energy E O g Ω δ k hn
        exact h (hs (he.trans hl.symm))
      rw [hL, star_zero, mul_zero]

/-- Population update for an arbitrary density, including coherent data.
On a simple spectrum no cross-energy matrix entry can contribute to one
fixed destination at one fixed frequency. -/
theorem bohr_coherent_population_update (E : I → ℝ) (O : Matrix I I ℂ) {g Ω δ : ℝ}
    (hΩ : 0 < Ω) (hδ : 0 ≤ δ) (hs : Function.Injective E) (ρ : Density I) (j : I) :
    (((finiteBohrEmissionInstrument E O g Ω hδ).apply ρ).matrix j j).re =
      ∑ i, (ρ.matrix i i).re * bohrTickPopulation E O g Ω δ i j := by
  change (krausMap (finiteEmissionOperations E O g Ω δ) ρ.matrix j j).re = _
  rw [bohr_channel_diagonal_entry E O g Ω δ hs]
  have hr (i : I) : ((ρ.matrix i i).re : ℂ) = ρ.matrix i i :=
    Complex.conj_eq_iff_re.mp (ρ.positive.isHermitian.apply i i)
  rw [show (diagonal fun i => ρ.matrix i i) = diagonal (fun i => ((ρ.matrix i i).re : ℂ)) from
    congrArg diagonal (funext fun i => (hr i).symm)]
  exact finite_emission_simple_population_update E O hΩ hδ _ (fun _ _ _ he => hs he) j

def bohrTickDensity (E : I → ℝ) (O : Matrix I I ℂ) (g Ω : ℝ) {δ : ℝ}
    (hδ : 0 ≤ δ) (ρ : Density I) : ℕ → Density I
  | 0 => ρ
  | n + 1 => (finiteBohrEmissionInstrument E O g Ω hδ).apply (bohrTickDensity E O g Ω hδ ρ n)

def bohrExcitedPopulation (ground : I) (ρ : Density I) : ℝ := 1 - (ρ.matrix ground ground).re

private theorem bohr_excited_population_eq_sum (ground : I) (ρ : Density I) :
    bohrExcitedPopulation ground ρ = ∑ i ∈ univ.erase ground, (ρ.matrix i i).re := by
  have h := Finset.sum_erase_add (s := (univ : Finset I))
    (fun i => (ρ.matrix i i).re) (Finset.mem_univ ground)
  simp only [← Complex.re_sum] at h
  change _ = (Matrix.trace ρ.matrix).re at h
  rw [ρ.trace_one, Complex.one_re] at h
  unfold bohrExcitedPopulation
  rw [← Complex.re_sum]
  exact (eq_sub_of_add_eq h).symm

private theorem bohr_minimal_energy_absorbing (E : I → ℝ) (O : Matrix I I ℂ) (g Ω δ : ℝ)
    (ground : I) (hg : ∀ i, E ground ≤ E i) :
    bohrTickPopulation E O g Ω δ ground ground = 1 := by
  have hz (i : I) : bohrSimpleTransitionRate E O g Ω ground i = 0 := by
    simp [bohrSimpleTransitionRate, emissionBath, max_eq_right (sub_nonpos.mpr (hg i))]
  have hL (ω : EmissionFrequency E) (i : I) : bohrEmissionOperator E O g Ω ω i ground = 0 := by
    have hω := (mem_emission_frequencies.mp ω.property).1
    have hne : E ground - E i ≠ ω.val := by linarith [hg i]
    simp [bohrEmissionOperator, hne]
  simp [bohrTickPopulation, bohrSimpleRate, hz, hL]

/-- A fixed positive direct-ground hazard for the actual tick gives a
geometric excited-population bound uniformly over all initial densities. -/
theorem bohr_excited_population_decay (E : I → ℝ) (O : Matrix I I ℂ) {g Ω δ : ℝ}
    (hΩ : 0 < Ω) (hδ : 0 ≤ δ) (hs : Function.Injective E)
    (ground : I) (hg : ∀ i, E ground ≤ E i) {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    (hHazard : ∀ i ≠ ground, θ ≤ bohrTickPopulation E O g Ω δ i ground)
    (ρ : Density I) (n : ℕ) :
    bohrExcitedPopulation ground (bohrTickDensity E O g Ω hδ ρ n) ≤ (1 - θ) ^ n := by
  have hdiag (ρ : Density I) (i : I) : 0 ≤ (ρ.matrix i i).re :=
    (ρ.positive.diag_nonneg).1
  have h1 (σ : Density I) :
      bohrExcitedPopulation ground ((finiteBohrEmissionInstrument E O g Ω hδ).apply σ) ≤
        (1 - θ) * bohrExcitedPopulation ground σ := by
    unfold bohrExcitedPopulation at *
    rw [bohr_coherent_population_update E O hΩ hδ hs σ ground]
    have h := Finset.sum_erase_add (s := (univ : Finset I))
      (fun i => (σ.matrix i i).re * bohrTickPopulation E O g Ω δ i ground) (mem_univ ground)
    dsimp only at h
    rw [bohr_minimal_energy_absorbing E O g Ω δ ground hg, mul_one] at h
    rw [← h]
    have hb : (∑ i ∈ univ.erase ground, (σ.matrix i i).re * θ) ≤
        ∑ i ∈ univ.erase ground, (σ.matrix i i).re * bohrTickPopulation E O g Ω δ i ground :=
      Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hHazard i (mem_erase.mp hi).1)
        (hdiag σ i)
    rw [← Finset.sum_mul, ← bohr_excited_population_eq_sum, bohrExcitedPopulation] at hb
    nlinarith only [hb]
  induction n with
  | zero =>
      simp only [bohrTickDensity, pow_zero, bohrExcitedPopulation]
      linarith [hdiag ρ ground]
  | succ n ih =>
      rw [bohrTickDensity, pow_succ, mul_comm ((1 - θ) ^ n)]
      exact (h1 _).trans (mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hθ₁))

def bohrBodyMarginal {R : Type*} [Fintype R] [DecidableEq R] (ρ : Density (R × I)) : Density I :=
  (ρ.reindex (Equiv.prodComm R I)).marginalRight

private theorem bohr_channel_body_marginal {R K : Type*} [Fintype R] [DecidableEq R] [Fintype K]
    (M : KrausFamily I I K) (ρ : Density (R × I)) :
    bohrBodyMarginal ((M.withReference R).apply ρ) = M.apply (bohrBodyMarginal ρ) := by
  apply density_ext
  ext i j
  change (∑ r : R, ((M.withReference R).apply ρ).matrix (r, i) (r, j)) =
    krausMap M.op (fun a b => ∑ r : R, ρ.matrix (r, a) (r, b)) i j
  simp_rw [M.withReference_entry]
  simp only [krausMap, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  exact Finset.sum_comm (s := (univ : Finset R)) (t := (univ : Finset I))

def bohrTickWithReference {R : Type*} [Fintype R] [DecidableEq R] (E : I → ℝ)
    (O : Matrix I I ℂ) (g Ω : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (ρ : Density (R × I)) : ℕ → Density (R × I)
  | 0 => ρ
  | n + 1 => ((finiteBohrEmissionInstrument E O g Ω hδ).withReference R).apply
      (bohrTickWithReference E O g Ω hδ ρ n)

theorem bohr_tick_reference_marginal {R : Type*} [Fintype R] [DecidableEq R]
    (E : I → ℝ) (O : Matrix I I ℂ) (g Ω : ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    (ρ : Density (R × I)) (n : ℕ) :
    bohrBodyMarginal (bohrTickWithReference E O g Ω hδ ρ n) =
      bohrTickDensity E O g Ω hδ (bohrBodyMarginal ρ) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [bohrTickWithReference, bohr_channel_body_marginal, ih, bohrTickDensity]

theorem bohr_fixed_tick_ground_hazard (E : I → ℝ) (O : Matrix I I ℂ) (g Ω : ℝ)
    {δ κ R : ℝ} (hδ : 0 ≤ δ) (hκ : 0 ≤ κ) (i j : I) (hij : i ≠ j)
    (hR : bohrSimpleRate E O g Ω i ≤ R) (hk : κ ≤ bohrSimpleTransitionRate E O g Ω i j) :
    κ * (δ / (1 + δ * R)) ≤ bohrTickPopulation E O g Ω δ i j := by
  have hr : 0 ≤ bohrSimpleRate E O g Ω i :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  have hR₀ := hr.trans hR
  have hfactor := (bohr_tick_factor_bounds hδ hr).1
  have hlow : δ / (1 + δ * R) ≤ δ / (1 + δ * bohrSimpleRate E O g Ω i) :=
    div_le_div_of_nonneg_left hδ (by positivity)
      (add_le_add_right (mul_le_mul_of_nonneg_left hR hδ) 1)
  rw [bohrTickPopulation, if_neg hij.symm, zero_add, mul_comm κ]
  have hnonneg : 0 ≤ emissionTickFactor δ (bohrSimpleRate E O g Ω i) :=
    (div_nonneg hδ (by positivity)).trans hfactor
  exact (mul_le_mul_of_nonneg_right (hlow.trans hfactor) hκ).trans
    (mul_le_mul_of_nonneg_left hk hnonneg)

#print axioms bohr_coherent_population_update
#print axioms bohr_excited_population_decay
#print axioms bohr_tick_reference_marginal
#print axioms bohr_fixed_tick_ground_hazard

end SixBirdsBH.Replica.Gravitational
