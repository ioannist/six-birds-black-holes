import SixBirdsBH.Replica.Gravitational.BohrRetainedHistory
import SixBirdsBH.Access.MonogamyMarginals

/-! Radiation-only recovery of a two-level zero-energy code in the actual
retained instrument. -/
noncomputable section
open Matrix Finset SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
open scoped Matrix BigOperators Kronecker

namespace SixBirdsBH.Replica.Gravitational

variable {I : Type*} [Fintype I] [DecidableEq I]

abbrev BohrRadiation (E : I → ℝ) (n : ℕ) := Fin n → Option (EmissionFrequency E)

def bohrRadiationChart (E : I → ℝ) : (n : ℕ) → (BohrRadiation E n × I) ≃ EmissionRetention E n
  | 0 =>
      { toFun := Prod.snd
        invFun := fun i => (Fin.elim0, i)
        left_inv := fun ⟨f, i⟩ => Prod.ext (Subsingleton.elim _ _) rfl
        right_inv := fun _ => rfl }
  | n + 1 =>
      let prior := bohrRadiationChart E n
      { toFun := fun ⟨f, i⟩ => (f 0, prior (Fin.tail f, i))
        invFun := fun ⟨k, p⟩ => (Fin.cons k (prior.symm p).1, (prior.symm p).2)
        left_inv := by
          rintro ⟨f, i⟩
          simp [Fin.cons_self_tail]
        right_inv := by
          rintro ⟨k, p⟩
          simp }

def bohrVacuumLabel (E : I → ℝ) (n : ℕ) : BohrRadiation E n := fun _ => none

private theorem bohr_radiation_chart_vacuum (E : I → ℝ) (n : ℕ) (i : I) :
    bohrRadiationChart E n (bohrVacuumLabel E n, i) = emissionVacuumHistory E n i := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change (none, bohrRadiationChart E n (bohrVacuumLabel E n, i)) =
        (none, emissionVacuumHistory E n i)
      rw [ih]

def bohrVacuumDensity (E : I → ℝ) (n : ℕ) : Density (BohrRadiation E n) :=
  Density.pure (fun a => if a = bohrVacuumLabel E n then 1 else 0) (by
    simp [ite_mul, mul_ite, apply_ite (star : ℂ → ℂ)])

/-- Matrix entries of the actual reference/radiation marginal of the
Bell diary: the two retained amplitudes are paired at the same final
source coordinate and summed over that coordinate. -/
def bohrDarkRadiationMatrix (E : I → ℝ) (O : Matrix I I ℂ) (g Ω δ : ℝ)
    (code : Qubit ↪ I) (n : ℕ) :
    Matrix (Qubit × BohrRadiation E n) (Qubit × BohrRadiation E n) ℂ :=
  fun r s => (1 / 2 : ℂ) * ∑ i : I,
    retainedEmissionSequence E O g Ω δ n (bohrRadiationChart E n (r.2, i)) (code r.1) *
      star (retainedEmissionSequence E O g Ω δ n (bohrRadiationChart E n (s.2, i)) (code s.1))

theorem bohr_dark_radiation_product (E : I → ℝ) (O : Matrix I I ℂ) (g Ω δ : ℝ)
    (hE : ∀ i, 0 ≤ E i) (code : Qubit ↪ I) (hcode : ∀ r, E (code r) = 0) (n : ℕ) :
    bohrDarkRadiationMatrix E O g Ω δ code n =
      ((maximallyMixed Qubit).tensor (bohrVacuumDensity E n)).matrix := by
  have hentry (r : Qubit) (a : BohrRadiation E n) (i : I) :
      retainedEmissionSequence E O g Ω δ n (bohrRadiationChart E n (a, i)) (code r) =
        if a = bohrVacuumLabel E n ∧ i = code r then 1 else 0 := by
    rw [retained_emission_sequence_vacuum_column E O g Ω δ hE (hcode r)]
    have he : bohrRadiationChart E n (a, i) = emissionVacuumHistory E n (code r) ↔
        a = bohrVacuumLabel E n ∧ i = code r := by
      rw [← bohr_radiation_chart_vacuum, Equiv.apply_eq_iff_eq, Prod.mk.injEq]
    by_cases h : a = bohrVacuumLabel E n ∧ i = code r
    · rw [if_pos (he.mpr h), if_pos h]
    · rw [if_neg (fun heq => h (he.mp heq)), if_neg h]
  ext ⟨r, a⟩ ⟨s, b⟩
  simp only [bohrDarkRadiationMatrix, hentry, Density.tensor, Matrix.kronecker_apply,
    maximallyMixed, Matrix.diagonal_apply, bohrVacuumDensity, Density.pure,
    Matrix.vecMulVec_apply, Pi.star_apply]
  by_cases ha : a = bohrVacuumLabel E n
  · by_cases hb : b = bohrVacuumLabel E n
    · by_cases hrs : r = s
      · subst s
        simp [ha, hb, mul_ite, apply_ite (star : ℂ → ℂ), Qubit]
      · have hne : code r ≠ code s := fun h => hrs (code.injective h)
        simp [ha, hb, hrs, Ne.symm hrs, ite_mul, mul_ite, apply_ite (star : ℂ → ℂ), hne]
    · simp [ha, hb, apply_ite (star : ℂ → ℂ)]
  · simp [ha]

def bohrDarkRadiationDensity (E : I → ℝ) (O : Matrix I I ℂ) (g Ω δ : ℝ)
    (hE : ∀ i, 0 ≤ E i) (code : Qubit ↪ I) (hcode : ∀ r, E (code r) = 0) (n : ℕ) :
    Density (Qubit × BohrRadiation E n) where
  matrix := bohrDarkRadiationMatrix E O g Ω δ code n
  positive := by rw [bohr_dark_radiation_product E O g Ω δ hE code hcode n]; exact Density.positive _
  trace_one := by rw [bohr_dark_radiation_product E O g Ω δ hE code hcode n]; exact Density.trace_one _

/-- Every trace-preserving radiation-only decoder has Bell overlap
exactly one quarter on the fixed zero-energy qubit, at every tick length. -/
theorem bohr_dark_radiation_decoder_fidelity (E : I → ℝ) (O : Matrix I I ℂ) (g Ω δ : ℝ)
    (hE : ∀ i, 0 ≤ E i) (code : Qubit ↪ I) (hcode : ∀ r, E (code r) = 0) (n : ℕ)
    {K : Type*} [Fintype K] (decoder : KrausFamily (BohrRadiation E n) Qubit K) :
    Access.bellOverlap ((decoder.withReference Qubit).apply
      (bohrDarkRadiationDensity E O g Ω δ hE code hcode n)) = 1 / 4 := by
  let σ := decoder.apply (bohrVacuumDensity E n)
  let ρ := bohrDarkRadiationDensity E O g Ω δ hE code hcode n
  have hρ : ρ = (maximallyMixed Qubit).tensor (bohrVacuumDensity E n) := by
    apply density_ext
    exact bohr_dark_radiation_product E O g Ω δ hE code hcode n
  have hdec : (decoder.withReference Qubit).apply ρ =
      (maximallyMixed Qubit).tensor σ := by
    rw [hρ]
    apply density_ext
    ext ⟨r, a⟩ ⟨s, b⟩
    rw [decoder.withReference_entry]
    simp only [Density.tensor, Matrix.kronecker_apply, σ, KrausFamily.apply, krausMap,
      Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  change Access.bellOverlap ((decoder.withReference Qubit).apply ρ) = _
  rw [hdec, Access.bellOverlap]
  have h (r a : Qubit) :
      ((bellDensity Qubit).matrix * ((maximallyMixed Qubit).tensor σ).matrix)
        (r, a) (r, a) = if r = a then σ.matrix r r / 4 else 0 := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [bell_density_entry, Density.tensor, Matrix.kronecker_apply, maximallyMixed,
      Matrix.diagonal_apply]
    by_cases hra : r = a
    · subst a
      simp only [true_and, ite_true, ite_mul, mul_ite, mul_zero, zero_mul,
        Finset.sum_ite_irrel, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      norm_num [Qubit, div_eq_mul_inv]
      ring
    · simp [hra]
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, h,
    Finset.sum_ite_eq, Finset.mem_univ, if_true, ← Finset.sum_div]
  change (Matrix.trace σ.matrix / 4).re = _
  rw [σ.trace_one]
  norm_num [Complex.div_re, Complex.normSq_apply]

def darkBohrEnergy {D : ℕ} (E : Fin D → ℝ) (i : Fin D) : ℝ :=
  if i.val < 2 then 0 else E i

def darkBohrCoupling {D : ℕ} (O : Matrix (Fin D) (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ :=
  fun j i => if j.val < 2 ∨ i.val < 2 then 0 else O j i

/-- The declared DARK modification sets the two fixed source slots
and their coupling rows and columns to zero before the input is chosen. -/
theorem dark_bohr_fixed_code_fidelity {D : ℕ} (hD : 2 ≤ D) (E : Fin D → ℝ)
    (O : Matrix (Fin D) (Fin D) ℂ) (g Ω δ : ℝ) (hE : ∀ i, 0 ≤ E i) (n : ℕ)
    {K : Type*} [Fintype K]
    (decoder : KrausFamily (BohrRadiation (darkBohrEnergy E) n) Qubit K) :
    let code : Qubit ↪ Fin D := Fin.castLEEmb hD
    let hnonneg : ∀ i, 0 ≤ darkBohrEnergy E i := fun i => by
      unfold darkBohrEnergy
      split
      · exact le_rfl
      · exact hE i
    let hzero : ∀ r, darkBohrEnergy E (code r) = 0 := fun r => by
      exact if_pos r.isLt
    Access.bellOverlap ((decoder.withReference Qubit).apply
      (bohrDarkRadiationDensity (darkBohrEnergy E) (darkBohrCoupling O) g Ω δ hnonneg code hzero n)) =
        1 / 4 := by
  dsimp only
  exact bohr_dark_radiation_decoder_fidelity _ _ g Ω δ _ _ _ n decoder

#print axioms bohr_dark_radiation_product
#print axioms bohr_dark_radiation_decoder_fidelity
#print axioms dark_bohr_fixed_code_fidelity

end SixBirdsBH.Replica.Gravitational
