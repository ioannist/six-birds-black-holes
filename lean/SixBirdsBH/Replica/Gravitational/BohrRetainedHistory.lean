import SixBirdsBH.Replica.Gravitational.BohrEmissionInstrument

/-! Repeated uses of the same selected instrument. Previously emitted
coordinates act as spectators at every tick and are included in the output. -/
noncomputable section
open Matrix SixBirdsQGGR
open scoped Matrix BigOperators ComplexOrder Kronecker

namespace SixBirdsBH.Replica.Gravitational

variable {I : Type*} [Fintype I] [DecidableEq I]

abbrev EmissionRetention (E : I → ℝ) : ℕ → Type _
  | 0 => I
  | n + 1 => Option (EmissionFrequency E) × EmissionRetention E n

instance instFintypeEmissionRetention (E : I → ℝ) : (n : ℕ) → Fintype (EmissionRetention E n)
  | 0 => inferInstanceAs (Fintype I)
  | n + 1 => letI := instFintypeEmissionRetention E n
             inferInstanceAs (Fintype (Option (EmissionFrequency E) × EmissionRetention E n))

instance instDecidableEqEmissionRetention (E : I → ℝ) : (n : ℕ) → DecidableEq (EmissionRetention E n)
  | 0 => inferInstanceAs (DecidableEq I)
  | n + 1 => letI := instDecidableEqEmissionRetention E n
             inferInstanceAs (DecidableEq (Option (EmissionFrequency E) × EmissionRetention E n))

def emissionRetainedEnergy (E : I → ℝ) : (n : ℕ) → EmissionRetention E n → ℝ
  | 0, i => E i
  | n + 1, p => emissionRadiationEnergy E p.1 + emissionRetainedEnergy E n p.2

def retainedEmissionStep (E : I → ℝ) (O : Matrix I I ℂ) (g Ω δ : ℝ) :
    (n : ℕ) → Matrix (EmissionRetention E (n + 1)) (EmissionRetention E n) ℂ
  | 0 => finiteEmissionIsometry E O g Ω δ
  | n + 1 => (1 : Matrix (Option (EmissionFrequency E)) (Option (EmissionFrequency E)) ℂ) ⊗ₖ
      retainedEmissionStep E O g Ω δ n

theorem retained_emission_step_isometry (E : I → ℝ) (O : Matrix I I ℂ) (g Ω : ℝ)
    {δ : ℝ} (hδ : 0 ≤ δ) (n : ℕ) :
    IsEncoding (retainedEmissionStep E O g Ω δ n) := by
  induction n with
  | zero => exact finite_emission_is_isometry E O g Ω hδ
  | succ n ih => exact local_product_isometry _ _ (by simp [IsEncoding]) ih

theorem retained_emission_step_energy (E : I → ℝ) (O : Matrix I I ℂ) (g Ω δ : ℝ) (n : ℕ) :
    retainedEmissionStep E O g Ω δ n * emissionHamiltonian (emissionRetainedEnergy E n) =
      emissionHamiltonian (emissionRetainedEnergy E (n + 1)) * retainedEmissionStep E O g Ω δ n := by
  induction n with
  | zero =>
    have h := finite_emission_total_energy E O g Ω δ
    change _ = _ at h ⊢
    simpa [retainedEmissionStep, emissionRetainedEnergy, emissionHamiltonian, add_comm] using h
  | succ n ih =>
    apply Matrix.ext
    intro p q
    rcases p with ⟨k, p⟩
    rcases q with ⟨l, q⟩
    simp only [emissionHamiltonian, Matrix.mul_diagonal, Matrix.diagonal_mul]
    have h := congrArg (fun A : Matrix (EmissionRetention E (n + 1)) (EmissionRetention E n) ℂ =>
      A p q) ih
    simp only [emissionHamiltonian, Matrix.mul_diagonal, Matrix.diagonal_mul] at h
    simp only [retainedEmissionStep, Matrix.kronecker_apply, Matrix.one_apply,
      emissionRetainedEnergy, Complex.ofReal_add]
    by_cases hkl : k = l
    · subst l
      simp only [if_true, one_mul]
      simp only [emissionRetainedEnergy, Complex.ofReal_add] at h
      linear_combination h
    · simp [hkl]

def retainedEmissionSequence (E : I → ℝ) (O : Matrix I I ℂ) (g Ω δ : ℝ) :
    (n : ℕ) → Matrix (EmissionRetention E n) I ℂ
  | 0 => (1 : Matrix I I ℂ)
  | n + 1 => retainedEmissionStep E O g Ω δ n * retainedEmissionSequence E O g Ω δ n

theorem retained_emission_sequence_isometry (E : I → ℝ) (O : Matrix I I ℂ) (g Ω : ℝ)
    {δ : ℝ} (hδ : 0 ≤ δ) (n : ℕ) :
    IsEncoding (retainedEmissionSequence E O g Ω δ n) := by
  induction n with
  | zero => simp [retainedEmissionSequence, IsEncoding]
  | succ n ih =>
    have hs := retained_emission_step_isometry E O g Ω hδ n
    let V := retainedEmissionStep E O g Ω δ n
    let S := retainedEmissionSequence E O g Ω δ n
    change (V * S)ᴴ * (V * S) = 1
    rw [Matrix.conjTranspose_mul]
    calc
      _ = Sᴴ * (Vᴴ * V) * S := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [show Vᴴ * V = 1 from hs, Matrix.mul_one]; exact ih

theorem retained_emission_sequence_energy (E : I → ℝ) (O : Matrix I I ℂ) (g Ω δ : ℝ) (n : ℕ) :
    retainedEmissionSequence E O g Ω δ n * emissionHamiltonian E =
      emissionHamiltonian (emissionRetainedEnergy E n) * retainedEmissionSequence E O g Ω δ n := by
  induction n with
  | zero => simp [retainedEmissionSequence, emissionRetainedEnergy]
  | succ n ih =>
    let V := retainedEmissionStep E O g Ω δ n
    let S := retainedEmissionSequence E O g Ω δ n
    let H := emissionHamiltonian E
    let Hn := emissionHamiltonian (emissionRetainedEnergy E n)
    let H' := emissionHamiltonian (emissionRetainedEnergy E (n + 1))
    have hi : S * H = Hn * S := ih
    have hs : V * Hn = H' * V := retained_emission_step_energy E O g Ω δ n
    change (V * S) * H = H' * (V * S)
    rw [Matrix.mul_assoc, hi, ← Matrix.mul_assoc, hs, Matrix.mul_assoc]

/-- Every pre-existing coordinate, including an entangled reference, is
preserved jointly when the new retained history is traced out. -/
theorem retained_emission_original_spectators {S : Type*} [Fintype S] [DecidableEq S]
    (E : I → ℝ) (O : Matrix I I ℂ) (g Ω : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (n : ℕ)
    (A : Matrix (S × I) (S × I) ℂ) :
    let V := (1 : Matrix S S ℂ) ⊗ₖ retainedEmissionSequence E O g Ω δ n
    partialTraceRight (V * A * Vᴴ) = partialTraceRight A := by
  dsimp only
  rw [partialTraceRight_local_isometry _ _ (retained_emission_sequence_isometry E O g Ω hδ n),
    Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one]

def emissionVacuumHistory (E : I → ℝ) : (n : ℕ) → I → EmissionRetention E n
  | 0, i => i
  | n + 1, i => (none, emissionVacuumHistory E n i)

private theorem retained_emission_step_vacuum_column (E : I → ℝ) (O : Matrix I I ℂ)
    (g Ω δ : ℝ) (hE : ∀ j, 0 ≤ E j) {i : I} (hi : E i = 0) (n : ℕ)
    (p : EmissionRetention E (n + 1)) :
    retainedEmissionStep E O g Ω δ n p (emissionVacuumHistory E n i) =
      if p = emissionVacuumHistory E (n + 1) i then 1 else 0 := by
  induction n with
  | zero =>
      rcases p with ⟨k, j⟩
      change finiteEmissionOperations E O g Ω δ k j i =
        if (k, j) = (none, i) then 1 else 0
      rw [finite_emission_zero_energy_column E O g Ω δ hE hi]
      by_cases hp : (k, j) = (none, i)
      · rw [if_pos hp, if_pos (Prod.mk.inj hp)]
      · rw [if_neg hp, if_neg fun h => hp (Prod.ext h.1 h.2)]
  | succ n ih =>
      rcases p with ⟨k, p⟩
      simp only [retainedEmissionStep, emissionVacuumHistory, Matrix.kronecker_apply,
        Matrix.one_apply, Prod.mk.injEq]
      have h := ih p
      simp only [emissionVacuumHistory] at h
      rw [h]
      by_cases hp : (k, p) = (none, (none, emissionVacuumHistory E n i))
      · obtain ⟨hk, htail⟩ := Prod.mk.inj hp
        rw [if_pos hp, if_pos hk, if_pos htail, mul_one]
      · rw [if_neg hp]
        by_cases hk : k = none
        · have htail : p ≠ (none, emissionVacuumHistory E n i) :=
            fun htail => hp (Prod.ext hk htail)
          rw [if_pos hk, if_neg htail, mul_zero]
        · rw [if_neg hk, zero_mul]

/-- Every state supported on the zero-energy source block keeps every
emitted register in its vacuum. The columns give the same conclusion
for superpositions in that block and after adjoining any reference. -/
theorem retained_emission_sequence_vacuum_column (E : I → ℝ) (O : Matrix I I ℂ)
    (g Ω δ : ℝ) (hE : ∀ j, 0 ≤ E j) {i : I} (hi : E i = 0) (n : ℕ)
    (p : EmissionRetention E n) :
    retainedEmissionSequence E O g Ω δ n p i =
      if p = emissionVacuumHistory E n i then 1 else 0 := by
  induction n with
  | zero => simp [retainedEmissionSequence, emissionVacuumHistory, Matrix.one_apply]
  | succ n ih =>
      rw [retainedEmissionSequence, Matrix.mul_apply]
      simp_rw [ih]
      rw [Finset.sum_eq_single (emissionVacuumHistory E n i)]
      · simpa only [if_true, mul_one] using
          retained_emission_step_vacuum_column E O g Ω δ hE hi n p
      · intro j _ hj
        rw [if_neg hj, mul_zero]
      · simp

#print axioms retained_emission_step_isometry
#print axioms retained_emission_step_energy
#print axioms retained_emission_sequence_isometry
#print axioms retained_emission_sequence_energy
#print axioms retained_emission_original_spectators
#print axioms retained_emission_sequence_vacuum_column

end SixBirdsBH.Replica.Gravitational
