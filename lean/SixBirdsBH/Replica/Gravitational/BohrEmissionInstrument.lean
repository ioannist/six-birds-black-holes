import SixBirdsBH.Replica.Gravitational.HawkingDropKernel
import SixBirdsBH.Recovery.QuantumChannel
import SixBirdsQGGR.Foundation.PartialTraceTransport
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.Matrix.Order

/-! Collective Bohr frequencies for the finite selected radiation instrument.
One label retains every transition with that frequency, including coincident
gaps and full degenerate blocks. -/
noncomputable section
open Matrix Finset
open scoped Matrix BigOperators ComplexOrder Kronecker
open SixBirdsQGGR

namespace SixBirdsBH.Replica.Gravitational

variable {I : Type*} [Fintype I] [DecidableEq I]

def emissionFrequencies (E : I → ℝ) : Finset ℝ :=
  (Finset.univ : Finset (I × I)).image (fun p => E p.1 - E p.2) |>.filter (0 < ·)

abbrev EmissionFrequency (E : I → ℝ) := {ω : ℝ // ω ∈ emissionFrequencies E}

omit [DecidableEq I] in
theorem mem_emission_frequencies {E : I → ℝ} {ω : ℝ} :
    ω ∈ emissionFrequencies E ↔ 0 < ω ∧ ∃ i j, E i - E j = ω := by
  simp [emissionFrequencies, and_comm]

def emissionHamiltonian (E : I → ℝ) : Matrix I I ℂ :=
  diagonal (fun i => (E i : ℂ))

def bohrEmissionOperator (E : I → ℝ) (O : Matrix I I ℂ) (g Ω : ℝ)
    (ω : EmissionFrequency E) : Matrix I I ℂ :=
  fun j i => if E i - E j = ω.val then
    (g * Real.sqrt (emissionBath Ω ω.val) : ℝ) * O j i else 0

def bohrEmissionRate (E : I → ℝ) (O : Matrix I I ℂ) (g Ω : ℝ) : Matrix I I ℂ :=
  ∑ ω : EmissionFrequency E,
    (bohrEmissionOperator E O g Ω ω)ᴴ * bohrEmissionOperator E O g Ω ω

/-- Every column of each collective operator lowers the energy by the
frequency carried by that radiation label. -/
theorem bohr_emission_energy_shift (E : I → ℝ) (O : Matrix I I ℂ) (g Ω : ℝ)
    (ω : EmissionFrequency E) :
    bohrEmissionOperator E O g Ω ω * emissionHamiltonian E =
      emissionHamiltonian E * bohrEmissionOperator E O g Ω ω +
        (ω.val : ℂ) • bohrEmissionOperator E O g Ω ω := by
  ext j i
  rw [emissionHamiltonian, Matrix.mul_diagonal, Matrix.add_apply, Matrix.diagonal_mul,
    Matrix.smul_apply, smul_eq_mul]
  by_cases h : E i - E j = ω.val
  · have hc : (E i : ℂ) = E j + (ω.val : ℂ) := by
      have hr : E i = E j + ω.val := by linarith
      exact_mod_cast hr
    rw [hc]
    ring
  · simp [bohrEmissionOperator, h]

omit [DecidableEq I] in
theorem bohr_emission_rate_positive (E : I → ℝ) (O : Matrix I I ℂ) (g Ω : ℝ) :
    (bohrEmissionRate E O g Ω).PosSemidef := by
  apply Matrix.posSemidef_sum
  intro ω _
  exact Matrix.posSemidef_conjTranspose_mul_self _

omit [DecidableEq I] in
theorem bohr_emission_rate_same_energy (E : I → ℝ) (O : Matrix I I ℂ) (g Ω : ℝ)
    {i j : I} (h : E i ≠ E j) :
    bohrEmissionRate E O g Ω i j = 0 := by
  unfold bohrEmissionRate
  rw [Matrix.sum_apply]
  apply Finset.sum_eq_zero
  intro ω _
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  rw [Matrix.conjTranspose_apply]
  by_cases hi : E i - E k = ω.val
  · have hj : E j - E k ≠ ω.val := fun hj => h (by linarith)
    simp [bohrEmissionOperator, hj]
  · simp [bohrEmissionOperator, hi]

theorem bohr_emission_rate_commutes (E : I → ℝ) (O : Matrix I I ℂ) (g Ω : ℝ) :
    Commute (bohrEmissionRate E O g Ω) (emissionHamiltonian E) := by
  show _ * _ = _ * _
  ext i j
  rw [emissionHamiltonian, Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases h : E i = E j
  · rw [h, mul_comm]
  · rw [bohr_emission_rate_same_energy E O g Ω h, zero_mul, mul_zero]

def emissionSurvivalWeight (δ r : ℝ) : ℝ := Real.exp (-δ * r / 2)

def emissionKickWeight (δ r : ℝ) : ℝ :=
  if 0 < r then Real.sqrt ((1 - Real.exp (-δ * r)) / r) else Real.sqrt δ

theorem emission_tick_weight_identity {δ r : ℝ} (hδ : 0 ≤ δ) (hr : 0 ≤ r) :
    emissionSurvivalWeight δ r ^ 2 + emissionKickWeight δ r * r * emissionKickWeight δ r = 1 := by
  have hv : emissionSurvivalWeight δ r ^ 2 = Real.exp (-δ * r) := by
    rw [emissionSurvivalWeight, pow_two, ← Real.exp_add]
    congr 1
    ring
  rcases hr.eq_or_lt with h | h
  · simp [← h, emissionSurvivalWeight]
  · have hb : 0 ≤ (1 - Real.exp (-δ * r)) / r := by
      apply div_nonneg _ h.le
      exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr hδ) hr))
    rw [hv, emissionKickWeight, if_pos h,
      show Real.sqrt ((1 - Real.exp (-δ * r)) / r) * r *
          Real.sqrt ((1 - Real.exp (-δ * r)) / r) =
        (Real.sqrt ((1 - Real.exp (-δ * r)) / r)) ^ 2 * r by ring,
      Real.sq_sqrt hb, div_mul_cancel₀ _ h.ne']
    ring

def emissionFreePhase (E : I → ℝ) (δ : ℝ) : Matrix I I ℂ :=
  diagonal (fun i => Complex.exp ((-(δ * E i) : ℝ) * Complex.I))

theorem emission_free_phase_unitary (E : I → ℝ) (δ : ℝ) :
    (emissionFreePhase E δ)ᴴ * emissionFreePhase E δ = 1 := by
  unfold emissionFreePhase
  rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  change star (Complex.exp ((-(δ * E i) : ℝ) * Complex.I)) *
    Complex.exp ((-(δ * E i) : ℝ) * Complex.I) = 1
  rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
    Complex.normSq_eq_norm_sq, Complex.norm_exp]
  simp

def finiteEmissionOperations (E : I → ℝ) (O : Matrix I I ℂ) (g Ω δ : ℝ) :
    Option (EmissionFrequency E) → Matrix I I ℂ
  | none => emissionFreePhase E δ * cfc (emissionSurvivalWeight δ) (bohrEmissionRate E O g Ω)
  | some ω => emissionFreePhase E δ * bohrEmissionOperator E O g Ω ω *
      cfc (emissionKickWeight δ) (bohrEmissionRate E O g Ω)

theorem finite_emission_complete (E : I → ℝ) (O : Matrix I I ℂ) (g Ω : ℝ)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    ∑ k, (finiteEmissionOperations E O g Ω δ k)ᴴ * finiteEmissionOperations E O g Ω δ k = 1 := by
  let R := bohrEmissionRate E O g Ω
  let W := cfc (emissionSurvivalWeight δ) R
  let F := cfc (emissionKickWeight δ) R
  let U := emissionFreePhase E δ
  have hU : Uᴴ * U = 1 := emission_free_phase_unitary E δ
  have hR : R.PosSemidef := bohr_emission_rate_positive E O g Ω
  have hW : Wᴴ = W := (cfc_star (emissionSurvivalWeight δ) R).symm
  have hF : Fᴴ = F := (cfc_star (emissionKickWeight δ) R).symm
  have hnone : (U * W)ᴴ * (U * W) = W * W := by
    rw [Matrix.conjTranspose_mul, hW]
    calc
      _ = W * (Uᴴ * U) * W := by noncomm_ring
      _ = _ := by rw [hU, mul_one]
  have hsome (ω : EmissionFrequency E) : let L := bohrEmissionOperator E O g Ω ω
      (U * L * F)ᴴ * (U * L * F) = F * (Lᴴ * L) * F := by
    dsimp only
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hF]
    calc
      _ = F * (bohrEmissionOperator E O g Ω ω)ᴴ * (Uᴴ * U) *
          bohrEmissionOperator E O g Ω ω * F := by noncomm_ring
      _ = _ := by rw [hU, mul_one]; noncomm_ring
  rw [Fintype.sum_option]
  change (U * W)ᴴ * (U * W) + ∑ ω : EmissionFrequency E,
    (U * bohrEmissionOperator E O g Ω ω * F)ᴴ *
      (U * bohrEmissionOperator E O g Ω ω * F) = 1
  simp_rw [hnone, hsome]
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  change W * W + F * R * F = 1
  let hA := hR.isHermitian
  let A := Unitary.conjStarAlgAut ℂ _ hA.eigenvectorUnitary
  have hWd : W = A (diagonal (fun i => (emissionSurvivalWeight δ (hA.eigenvalues i) : ℂ))) :=
    hA.cfc_eq _
  have hFd : F = A (diagonal (fun i => (emissionKickWeight δ (hA.eigenvalues i) : ℂ))) :=
    hA.cfc_eq _
  have hRd : R = A (diagonal (fun i => (hA.eigenvalues i : ℂ))) := hA.spectral_theorem
  have hrw := congrArg (fun M => W * W + F * M * F) hRd
  dsimp only at hrw
  rw [hrw, hWd, hFd, ← map_mul, ← map_mul, ← map_mul, ← map_add, ← map_one A]
  apply congrArg A
  simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_add, ← Matrix.diagonal_one]
  congr 1
  funext i
  push_cast [← Complex.ofReal_mul, ← Complex.ofReal_add]
  have hi := emission_tick_weight_identity hδ (hR.eigenvalues_nonneg i)
  exact_mod_cast (by simpa only [pow_two] using hi :
    emissionSurvivalWeight δ (hA.eigenvalues i) * emissionSurvivalWeight δ (hA.eigenvalues i) +
      emissionKickWeight δ (hA.eigenvalues i) * hA.eigenvalues i *
        emissionKickWeight δ (hA.eigenvalues i) = 1)

def finiteBohrEmissionInstrument (E : I → ℝ) (O : Matrix I I ℂ) (g Ω : ℝ)
    {δ : ℝ} (hδ : 0 ≤ δ) : Recovery.KrausFamily I I (Option (EmissionFrequency E)) where
  op := finiteEmissionOperations E O g Ω δ
  complete := finite_emission_complete E O g Ω hδ

def emissionRadiationEnergy (E : I → ℝ) : Option (EmissionFrequency E) → ℝ
  | none => 0
  | some ω => ω.val

theorem finite_emission_operation_energy (E : I → ℝ) (O : Matrix I I ℂ) (g Ω δ : ℝ)
    (k : Option (EmissionFrequency E)) :
    finiteEmissionOperations E O g Ω δ k * emissionHamiltonian E =
      emissionHamiltonian E * finiteEmissionOperations E O g Ω δ k +
        (emissionRadiationEnergy E k : ℂ) • finiteEmissionOperations E O g Ω δ k := by
  let H := emissionHamiltonian E
  let R := bohrEmissionRate E O g Ω
  let U := emissionFreePhase E δ
  have hU : U * H = H * U := by
    unfold U H emissionFreePhase emissionHamiltonian
    simp only [Matrix.diagonal_mul_diagonal, mul_comm]
  have hR : Commute R H := bohr_emission_rate_commutes E O g Ω
  cases k with
  | none =>
    let W := cfc (emissionSurvivalWeight δ) R
    have hW : W * H = H * W := (hR.cfc_real _).eq
    change (U * W) * H = H * (U * W) + ((0 : ℝ) : ℂ) • (U * W)
    rw [Complex.ofReal_zero, zero_smul, add_zero, mul_assoc, hW, ← mul_assoc, hU, mul_assoc]
  | some ω =>
    let F := cfc (emissionKickWeight δ) R
    let L := bohrEmissionOperator E O g Ω ω
    have hF : F * H = H * F := (hR.cfc_real _).eq
    have hL : L * H = H * L + (ω.val : ℂ) • L := bohr_emission_energy_shift E O g Ω ω
    change (U * L * F) * H = H * (U * L * F) + (ω.val : ℂ) • (U * L * F)
    calc
      _ = U * (L * H) * F := by rw [mul_assoc (U * L), hF]; noncomm_ring
      _ = U * H * L * F + (ω.val : ℂ) • (U * L * F) := by
        rw [hL, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul]
        congr 1
        noncomm_ring
      _ = _ := by rw [hU]; congr 1; noncomm_ring

/-- The coherent output has one fresh radiation coordinate per tick.
It contains no hidden record of which transition contributed to a label. -/
def finiteEmissionIsometry (E : I → ℝ) (O : Matrix I I ℂ) (g Ω δ : ℝ) :
    Matrix (Option (EmissionFrequency E) × I) I ℂ :=
  fun j i => finiteEmissionOperations E O g Ω δ j.1 j.2 i

theorem finite_emission_is_isometry (E : I → ℝ) (O : Matrix I I ℂ) (g Ω : ℝ)
    {δ : ℝ} (hδ : 0 ≤ δ) : IsEncoding (finiteEmissionIsometry E O g Ω δ) := by
  apply Matrix.ext
  intro i j
  have h := congrArg (fun A : Matrix I I ℂ => A i j) (finite_emission_complete E O g Ω hδ)
  simpa only [finiteEmissionIsometry, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fintype.sum_prod_type, Matrix.sum_apply] using h

theorem finite_emission_total_energy (E : I → ℝ) (O : Matrix I I ℂ) (g Ω δ : ℝ) :
    finiteEmissionIsometry E O g Ω δ * emissionHamiltonian E =
      diagonal (fun p : Option (EmissionFrequency E) × I =>
        ((E p.2 + emissionRadiationEnergy E p.1 : ℝ) : ℂ)) * finiteEmissionIsometry E O g Ω δ := by
  ext ⟨k, j⟩ i
  have h := congrArg (fun A : Matrix I I ℂ => A j i)
    (finite_emission_operation_energy E O g Ω δ k)
  simp only [emissionHamiltonian, Matrix.mul_diagonal, Matrix.diagonal_mul, finiteEmissionIsometry,
    Complex.ofReal_add, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at h ⊢
  linear_combination h

theorem finite_emission_spectators {S : Type*} [Fintype S] [DecidableEq S]
    (E : I → ℝ) (O : Matrix I I ℂ) (g Ω : ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    (A : Matrix (S × I) (S × I) ℂ) :
    let V := (1 : Matrix S S ℂ) ⊗ₖ finiteEmissionIsometry E O g Ω δ
    partialTraceRight (V * A * Vᴴ) = partialTraceRight A := by
  dsimp only
  rw [partialTraceRight_local_isometry _ _ (finite_emission_is_isometry E O g Ω hδ),
    Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one]

private theorem cfc_apply_isolated_column {R : Matrix I I ℂ} (hR : R.IsHermitian) (f : ℝ → ℝ)
    {i : I} {r : ℝ} (hi : ∀ j, R j i = if j = i then (r : ℂ) else 0) (j : I) :
    cfc f R j i = if j = i then (f r : ℂ) else 0 := by
  let U := (hR.eigenvectorUnitary : Matrix I I ℂ)
  let d (k : I) : ℂ := hR.eigenvalues k
  let dF (k : I) : ℂ := f (hR.eigenvalues k)
  have hU₁ : Uᴴ * U = 1 := Unitary.star_mul_self_of_mem (Subtype.prop hR.eigenvectorUnitary)
  have hU₂ : U * Uᴴ = 1 := Unitary.mul_star_self_of_mem (Subtype.prop hR.eigenvectorUnitary)
  have heig : R = U * diagonal d * Uᴴ := hR.spectral_theorem
  have hfun : cfc f R = U * diagonal dF * Uᴴ := hR.cfc_eq f
  have hleft : Uᴴ * R = diagonal d * Uᴴ := by
    rw [heig]
    calc
      _ = (Uᴴ * U) * diagonal d * Uᴴ := by noncomm_ring
      _ = _ := by rw [hU₁, one_mul]
  have hvec (k : I) : Uᴴ k i * (r : ℂ) = d k * Uᴴ k i := by
    have h := congrArg (fun M : Matrix I I ℂ => M k i) hleft
    change (Uᴴ * R) k i = (diagonal d * Uᴴ) k i at h
    rw [Matrix.mul_apply, Matrix.diagonal_mul] at h
    rw [← h, Finset.sum_eq_single i]
    · rw [hi, if_pos rfl]
    · intro l _ hl
      rw [hi, if_neg hl, mul_zero]
    · simp
  have hscalar (k : I) : dF k * Uᴴ k i = (f r : ℂ) * Uᴴ k i := by
    by_cases hz : Uᴴ k i = 0
    · rw [hz, mul_zero, mul_zero]
    · have hreal : hR.eigenvalues k = r := by
        have h := (mul_right_cancel₀ hz ((hvec k).symm.trans (mul_comm _ _)))
        change (hR.eigenvalues k : ℂ) = (r : ℂ) at h
        exact_mod_cast h
      simp [dF, hreal]
  rw [hfun, mul_assoc, Matrix.mul_apply]
  simp_rw [Matrix.diagonal_mul, hscalar]
  have hsum : ∑ k, U j k * ((f r : ℂ) * Uᴴ k i) =
      (f r : ℂ) * (U * Uᴴ) j i := by
    rw [Matrix.mul_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [hsum, hU₂, Matrix.one_apply]
  split <;> simp

def bohrSimpleRate (E : I → ℝ) (O : Matrix I I ℂ) (g Ω : ℝ) (i : I) : ℝ :=
  ∑ ω : EmissionFrequency E, ∑ j : I, Complex.normSq (bohrEmissionOperator E O g Ω ω j i)

theorem bohr_simple_rate_column (E : I → ℝ) (O : Matrix I I ℂ) (g Ω : ℝ) {i : I}
    (hsimple : ∀ j, E j = E i → j = i) (j : I) :
    bohrEmissionRate E O g Ω j i = if j = i then (bohrSimpleRate E O g Ω i : ℂ) else 0 := by
  split_ifs with h
  · subst j
    simp only [bohrEmissionRate, bohrSimpleRate, Matrix.sum_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Complex.ofReal_sum, Complex.star_def, Complex.normSq_eq_conj_mul_self]
  · exact bohr_emission_rate_same_energy E O g Ω (fun hE => h (hsimple j hE))

/-- The quantum operation acts on a simple occupied level by the same
collective-frequency column, with the exact source-dependent tick factor.
The surrounding energy spectrum can contain degenerate levels. -/
theorem finite_emission_simple_columns (E : I → ℝ) (O : Matrix I I ℂ) (g Ω δ : ℝ)
    {i : I} (hsimple : ∀ j, E j = E i → j = i) (j : I) :
    finiteEmissionOperations E O g Ω δ none j i =
      (if j = i then Complex.exp ((-(δ * E i) : ℝ) * Complex.I) *
        (emissionSurvivalWeight δ (bohrSimpleRate E O g Ω i) : ℂ) else 0) ∧
    ∀ ω : EmissionFrequency E, finiteEmissionOperations E O g Ω δ (some ω) j i =
      Complex.exp ((-(δ * E j) : ℝ) * Complex.I) * bohrEmissionOperator E O g Ω ω j i *
        (emissionKickWeight δ (bohrSimpleRate E O g Ω i) : ℂ) := by
  have hR := (bohr_emission_rate_positive E O g Ω).isHermitian
  have hc := bohr_simple_rate_column E O g Ω hsimple
  constructor
  · rw [finiteEmissionOperations, emissionFreePhase, Matrix.diagonal_mul,
      cfc_apply_isolated_column hR _ hc]
    split_ifs with hij
    · rw [hij]
    · simp
  · intro ω
    rw [finiteEmissionOperations, Matrix.mul_apply, Finset.sum_eq_single i]
    · rw [emissionFreePhase, Matrix.diagonal_mul, cfc_apply_isolated_column hR _ hc, if_pos rfl]
    · intro k _ hki
      rw [cfc_apply_isolated_column hR _ hc, if_neg hki, mul_zero]
    · simp

def bohrSimpleTransitionRate (E : I → ℝ) (O : Matrix I I ℂ) (g Ω : ℝ) (i j : I) : ℝ :=
  g ^ 2 * emissionBath Ω (E i - E j) * Complex.normSq (O j i)

omit [DecidableEq I] in
private theorem bohr_frequency_amplitude_normSq (E : I → ℝ) (O : Matrix I I ℂ)
    {g Ω : ℝ} (hΩ : 0 < Ω) (ω : EmissionFrequency E) (i j : I) :
    Complex.normSq (bohrEmissionOperator E O g Ω ω j i) =
      if E i - E j = ω.val then bohrSimpleTransitionRate E O g Ω i j else 0 := by
  by_cases h : E i - E j = ω.val
  · have hb : 0 ≤ emissionBath Ω ω.val := by unfold emissionBath; positivity
    rw [bohrEmissionOperator, if_pos h, if_pos h, Complex.normSq_mul, Complex.normSq_ofReal,
      bohrSimpleTransitionRate, h]
    have hr : Real.sqrt (emissionBath Ω ω.val) ^ 2 = emissionBath Ω ω.val := Real.sq_sqrt hb
    rw [show g * Real.sqrt (emissionBath Ω ω.val) * (g * Real.sqrt (emissionBath Ω ω.val)) =
      g ^ 2 * Real.sqrt (emissionBath Ω ω.val) ^ 2 by ring, hr]
  · simp [bohrEmissionOperator, h]

private theorem summed_bohr_transition_normSq (E : I → ℝ) (O : Matrix I I ℂ)
    {g Ω : ℝ} (hΩ : 0 < Ω) (i j : I) :
    ∑ ω : EmissionFrequency E, Complex.normSq (bohrEmissionOperator E O g Ω ω j i) =
      bohrSimpleTransitionRate E O g Ω i j := by
  simp_rw [bohr_frequency_amplitude_normSq E O hΩ]
  by_cases h : 0 < E i - E j
  · let ω : EmissionFrequency E := ⟨E i - E j, mem_emission_frequencies.mpr ⟨h, i, j, rfl⟩⟩
    rw [Finset.sum_eq_single ω, if_pos rfl]
    · intro k _ hne
      rw [if_neg]
      intro hc
      exact hne (Subtype.ext hc.symm)
    · simp
  · have hr : bohrSimpleTransitionRate E O g Ω i j = 0 := by
      simp [bohrSimpleTransitionRate, emissionBath, max_eq_right (not_lt.mp h)]
    rw [hr]
    simp

theorem bohr_simple_rate_eq_transition_sum (E : I → ℝ) (O : Matrix I I ℂ)
    {g Ω : ℝ} (hΩ : 0 < Ω) (i : I) :
    bohrSimpleRate E O g Ω i = ∑ j : I, bohrSimpleTransitionRate E O g Ω i j := by
  rw [bohrSimpleRate, Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => summed_bohr_transition_normSq E O hΩ i j

def emissionTickFactor (δ r : ℝ) : ℝ :=
  if 0 < r then (1 - Real.exp (-δ * r)) / r else δ

private theorem emission_tick_factor_eq_sq {δ r : ℝ} (hδ : 0 ≤ δ) :
    emissionKickWeight δ r ^ 2 = emissionTickFactor δ r := by
  by_cases hr : 0 < r
  · rw [emissionKickWeight, emissionTickFactor, if_pos hr, if_pos hr, Real.sq_sqrt]
    exact div_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hδ) hr.le))) hr.le
  · rw [emissionKickWeight, emissionTickFactor, if_neg hr, if_neg hr, Real.sq_sqrt hδ]

/-- Reading only the destination population after one quantum tick at a
simple input level gives the stated exponential survival and rate weights. -/
theorem finite_emission_simple_born_row (E : I → ℝ) (O : Matrix I I ℂ) {g Ω δ : ℝ}
    (hΩ : 0 < Ω) (hδ : 0 ≤ δ) {i : I} (hsimple : ∀ j, E j = E i → j = i) (j : I) :
    ∑ k, Complex.normSq (finiteEmissionOperations E O g Ω δ k j i) =
      (if j = i then Real.exp (-δ * bohrSimpleRate E O g Ω i) else 0) +
        emissionTickFactor δ (bohrSimpleRate E O g Ω i) * bohrSimpleTransitionRate E O g Ω i j := by
  let r := bohrSimpleRate E O g Ω i
  obtain ⟨hn, hj⟩ := finite_emission_simple_columns E O g Ω δ hsimple j
  have hphase (x : ℝ) : Complex.normSq (Complex.exp ((-(δ * x) : ℝ) * Complex.I)) = 1 := by
    rw [Complex.normSq_eq_norm_sq, Complex.norm_exp]
    simp
  have hsurvival : emissionSurvivalWeight δ r ^ 2 = Real.exp (-δ * r) := by
    rw [emissionSurvivalWeight, pow_two, ← Real.exp_add]
    congr 1
    ring
  have hstay : Complex.normSq (finiteEmissionOperations E O g Ω δ none j i) =
      if j = i then Real.exp (-δ * r) else 0 := by
    rw [hn]
    by_cases h : j = i
    · simp only [if_pos h, Complex.normSq_mul, hphase, one_mul, Complex.normSq_ofReal, ← pow_two]
      exact hsurvival
    · simp [h]
  have hfire (ω : EmissionFrequency E) :
      Complex.normSq (finiteEmissionOperations E O g Ω δ (some ω) j i) =
        emissionTickFactor δ r * Complex.normSq (bohrEmissionOperator E O g Ω ω j i) := by
    rw [hj ω, Complex.normSq_mul, Complex.normSq_mul, hphase, one_mul,
      Complex.normSq_ofReal, ← pow_two, emission_tick_factor_eq_sq hδ, mul_comm]
  rw [Fintype.sum_option, hstay]
  simp_rw [hfire]
  rw [← Finset.mul_sum, summed_bohr_transition_normSq E O hΩ]

/-- The derivative is taken with the finite source held fixed, before any
dimension or ultraviolet limit. -/
theorem finite_emission_simple_tick_derivative (E : I → ℝ) (O : Matrix I I ℂ)
    (g Ω : ℝ) (i j : I) :
    let r := bohrSimpleRate E O g Ω i
    let q := bohrSimpleTransitionRate E O g Ω i j
    HasDerivAt (fun δ => (if j = i then Real.exp (-δ * r) else 0) +
      emissionTickFactor δ r * q) (q - if j = i then r else 0) 0 := by
  let r := bohrSimpleRate E O g Ω i
  let q := bohrSimpleTransitionRate E O g Ω i j
  have hr : 0 ≤ r := Finset.sum_nonneg fun ω _ => Finset.sum_nonneg fun k _ => Complex.normSq_nonneg _
  have hExp : HasDerivAt (fun δ : ℝ => Real.exp (-δ * r)) (-r) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).neg.mul_const r).exp)
  have hk : HasDerivAt (fun δ => emissionTickFactor δ r) 1 0 := by
    rcases hr.eq_or_lt with he | hp
    · simpa [emissionTickFactor, ← he, id] using hasDerivAt_id (0 : ℝ)
    · have h := (hExp.const_sub 1).div_const r
      simpa only [emissionTickFactor, if_pos hp, neg_neg, div_self hp.ne'] using h
  by_cases h : j = i
  · simp only [if_pos h]
    convert hExp.add (hk.mul_const q) using 1
    ring
  · simp only [if_neg h, zero_add, sub_zero]
    simpa using hk.mul_const q

theorem finite_emission_entry_energy (E : I → ℝ) (O : Matrix I I ℂ) (g Ω δ : ℝ)
    (k : Option (EmissionFrequency E)) {j i : I}
    (h : finiteEmissionOperations E O g Ω δ k j i ≠ 0) :
    E i = E j + emissionRadiationEnergy E k := by
  have he := congrArg (fun A : Matrix I I ℂ => A j i)
    (finite_emission_operation_energy E O g Ω δ k)
  simp only [emissionHamiltonian, Matrix.mul_diagonal, Matrix.diagonal_mul,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at he
  have hfactor : finiteEmissionOperations E O g Ω δ k j i *
      ((E i : ℂ) - (E j + emissionRadiationEnergy E k : ℝ)) = 0 := by
    push_cast
    linear_combination he
  have hc := sub_eq_zero.mp ((mul_eq_zero.mp hfactor).resolve_left h)
  exact_mod_cast hc

/-- Every column at zero energy is carried to the same source column with
vacuum radiation, even when the ground eigenspace is degenerate. -/
theorem finite_emission_zero_energy_column (E : I → ℝ) (O : Matrix I I ℂ)
    (g Ω δ : ℝ) (hE : ∀ j, 0 ≤ E j) {i : I} (hi : E i = 0)
    (k : Option (EmissionFrequency E)) (j : I) :
    finiteEmissionOperations E O g Ω δ k j i =
      if k = none ∧ j = i then 1 else 0 := by
  have hL (ω : EmissionFrequency E) (j : I) : bohrEmissionOperator E O g Ω ω j i = 0 := by
    have hω := (mem_emission_frequencies.mp ω.property).1
    have hd : E i - E j ≠ ω.val := by linarith [hE j]
    simp [bohrEmissionOperator, hd]
  have hR (j : I) : bohrEmissionRate E O g Ω j i = if j = i then ((0 : ℝ) : ℂ) else 0 := by
    simp [bohrEmissionRate, Matrix.sum_apply, Matrix.mul_apply, hL]
  cases k with
  | none =>
      rw [finiteEmissionOperations, emissionFreePhase, Matrix.diagonal_mul,
        cfc_apply_isolated_column (bohr_emission_rate_positive E O g Ω).isHermitian _ hR]
      by_cases hj : j = i
      · subst j
        simp [hi, emissionSurvivalWeight]
      · simp [hj]
  | some ω =>
      have hω := (mem_emission_frequencies.mp ω.property).1
      have hz : finiteEmissionOperations E O g Ω δ (some ω) j i = 0 := by
        by_contra hn
        have h := finite_emission_entry_energy E O g Ω δ (some ω) hn
        change E i = E j + ω.val at h
        linarith [hE j]
      simpa using hz

/-- In a frequency branch of a diagonal preparation, two distinct simple
destination energies cannot acquire a coherence. -/
theorem finite_emission_simple_output_diagonal (E : I → ℝ) (O : Matrix I I ℂ)
    (g Ω δ : ℝ) (k : Option (EmissionFrequency E)) (p : I → ℝ) {j l : I} (h : E j ≠ E l) :
    let K := finiteEmissionOperations E O g Ω δ k
    ((K * diagonal fun i => (p i : ℂ)) * Kᴴ) j l = 0 := by
  dsimp only
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro i _
  rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
  by_cases hj : finiteEmissionOperations E O g Ω δ k j i = 0
  · rw [hj, zero_mul, zero_mul]
  · have hl : finiteEmissionOperations E O g Ω δ k l i = 0 := by
      by_contra hl
      have h₁ := finite_emission_entry_energy E O g Ω δ k hj
      have h₂ := finite_emission_entry_energy E O g Ω δ k hl
      exact h (by linarith)
    rw [hl, star_zero, mul_zero]

/-- Exact population update of the actual channel from a diagonal input
supported on simple source levels. -/
theorem finite_emission_simple_population_update (E : I → ℝ) (O : Matrix I I ℂ)
    {g Ω δ : ℝ} (hΩ : 0 < Ω) (hδ : 0 ≤ δ) (p : I → ℝ)
    (hsupport : ∀ i, p i ≠ 0 → ∀ j, E j = E i → j = i) (j : I) :
    (krausMap (finiteEmissionOperations E O g Ω δ) (diagonal fun i => (p i : ℂ)) j j).re =
      ∑ i : I, p i * ((if j = i then Real.exp (-δ * bohrSimpleRate E O g Ω i) else 0) +
        emissionTickFactor δ (bohrSimpleRate E O g Ω i) * bohrSimpleTransitionRate E O g Ω i j) := by
  let K := finiteEmissionOperations E O g Ω δ
  have hsingle (k : Option (EmissionFrequency E)) (i : I) :
      (K k j i * (p i : ℂ) * star (K k j i)).re = p i * Complex.normSq (K k j i) := by
    rw [show K k j i * (p i : ℂ) * star (K k j i) =
        (p i : ℂ) * (K k j i * (starRingEnd ℂ) (K k j i)) by rw [Complex.star_def]; ring,
      Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [krausMap, Matrix.sum_apply]
  change (∑ k, ((K k * diagonal fun i => (p i : ℂ)) * (K k)ᴴ) j j).re = _
  have hentry (k : Option (EmissionFrequency E)) :
      ((K k * diagonal fun i => (p i : ℂ)) * (K k)ᴴ) j j =
        ∑ i, K k j i * (p i : ℂ) * star (K k j i) := by
    rw [Matrix.mul_apply]
    simp_rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
  simp_rw [hentry, Complex.re_sum, hsingle]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.mul_sum]
  by_cases hi : p i = 0
  · simp [hi]
  · rw [finite_emission_simple_born_row E O hΩ hδ (hsupport i hi)]

#print axioms mem_emission_frequencies
#print axioms bohr_emission_energy_shift
#print axioms bohr_emission_rate_positive
#print axioms bohr_emission_rate_same_energy
#print axioms bohr_emission_rate_commutes
#print axioms emission_tick_weight_identity
#print axioms emission_free_phase_unitary
#print axioms finite_emission_complete
#print axioms finite_emission_operation_energy
#print axioms finite_emission_is_isometry
#print axioms finite_emission_total_energy
#print axioms finite_emission_spectators
#print axioms bohr_simple_rate_column
#print axioms finite_emission_simple_columns
#print axioms bohr_simple_rate_eq_transition_sum
#print axioms finite_emission_simple_born_row
#print axioms finite_emission_simple_tick_derivative
#print axioms finite_emission_entry_energy
#print axioms finite_emission_zero_energy_column
#print axioms finite_emission_simple_output_diagonal
#print axioms finite_emission_simple_population_update

end SixBirdsBH.Replica.Gravitational
