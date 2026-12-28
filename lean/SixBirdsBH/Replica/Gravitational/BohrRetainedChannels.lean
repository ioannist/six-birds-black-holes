import SixBirdsBH.Replica.Gravitational.BohrPlusAbsorption
import SixBirdsBH.Replica.Gravitational.BohrPolarDecoder
import SixBirdsBH.Recovery.ChannelOperator

/-! The two marginals of the same retaining isometry. The exact ground
Gram is compared with the absorption estimate on that same record. -/
noncomputable section
open Matrix Finset SixBirdsQGGR SixBirdsBH.Recovery SixBirdsBH.Evaporation
open scoped Matrix BigOperators ComplexOrder MatrixOrder

namespace SixBirdsBH.Replica.Gravitational

variable {I : Type*} [Fintype I] [DecidableEq I]

def bohrRetainedFrame (E : I → ℝ) (O : Matrix I I ℂ) (g Ω δ : ℝ) (n : ℕ) :
    Matrix (BohrRadiation E n × I) I ℂ :=
  (retainedEmissionSequence E O g Ω δ n).submatrix (bohrRadiationChart E n) id

theorem bohr_retained_frame_encoding (E : I → ℝ) (O : Matrix I I ℂ) (g Ω : ℝ)
    {δ : ℝ} (hδ : 0 ≤ δ) (n : ℕ) : IsEncoding (bohrRetainedFrame E O g Ω δ n) := by
  let V := retainedEmissionSequence E O g Ω δ n
  have h : Vᴴ * V = 1 := retained_emission_sequence_isometry E O g Ω hδ n
  ext i j
  have hv := congrArg (fun A : Matrix I I ℂ => A i j) h
  change (Vᴴ * V) i j = _ at hv
  rw [Matrix.mul_apply] at hv
  change ((bohrRetainedFrame E O g Ω δ n)ᴴ * bohrRetainedFrame E O g Ω δ n) i j = _
  rw [Matrix.mul_apply]
  exact ((bohrRadiationChart E n).sum_comp (fun k => Vᴴ i k * V k j)).trans hv

def bohrRetainedRadiationChannel (E : I → ℝ) (O : Matrix I I ℂ) (g Ω : ℝ)
    {δ : ℝ} (hδ : 0 ≤ δ) (n : ℕ) : KrausFamily I (BohrRadiation E n) I where
  op := bohrRadiationBranch (bohrRetainedFrame E O g Ω δ n)
  complete := (bohr_radiation_branch_completeness _).trans
    (bohr_retained_frame_encoding E O g Ω hδ n)

def bohrRetainedHoleOp (E : I → ℝ) (O : Matrix I I ℂ) (g Ω δ : ℝ)
    (n : ℕ) (r : BohrRadiation E n) : Matrix I I ℂ :=
  fun j i => bohrRetainedFrame E O g Ω δ n (r, j) i

theorem bohr_hole_op_cons (E : I → ℝ) (O : Matrix I I ℂ) (g Ω δ : ℝ)
    (n : ℕ) (k : Option (EmissionFrequency E)) (r : BohrRadiation E n) :
    bohrRetainedHoleOp E O g Ω δ (n + 1) (Fin.cons k r) =
      bohrRetainedHoleOp E O g Ω δ n r * finiteEmissionOperations E O g Ω δ k := by
  ext j i
  have h := retained_bohr_record_prefix E O g Ω δ n k (bohrRadiationChart E n (r, j)) i
  rw [Matrix.mul_apply]
  simpa [bohrRetainedHoleOp, bohrRetainedFrame, bohrRadiationChart] using h

private theorem bohr_tick_density_first (E : I → ℝ) (O : Matrix I I ℂ) (g Ω : ℝ)
    {δ : ℝ} (hδ : 0 ≤ δ) (ρ : Density I) (n : ℕ) :
    bohrTickDensity E O g Ω hδ ((finiteBohrEmissionInstrument E O g Ω hδ).apply ρ) n =
      bohrTickDensity E O g Ω hδ ρ (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change (finiteBohrEmissionInstrument E O g Ω hδ).apply
          (bohrTickDensity E O g Ω hδ ((finiteBohrEmissionInstrument E O g Ω hδ).apply ρ) n) =
        (finiteBohrEmissionInstrument E O g Ω hδ).apply (bohrTickDensity E O g Ω hδ ρ (n + 1))
      rw [ih]

/-- Tracing the retained radiation out of the actual coherent history
gives exactly the iterated one-tick population carrier. -/
theorem bohr_retained_hole_channel (E : I → ℝ) (O : Matrix I I ℂ) (g Ω : ℝ)
    {δ : ℝ} (hδ : 0 ≤ δ) (ρ : Density I) (n : ℕ) :
    krausMap (bohrRetainedHoleOp E O g Ω δ n) ρ.matrix =
      (bohrTickDensity E O g Ω hδ ρ n).matrix := by
  induction n generalizing ρ with
  | zero =>
      have hop (r : BohrRadiation E 0) : bohrRetainedHoleOp E O g Ω δ 0 r = 1 := by
        ext i j
        rfl
      simp [krausMap, hop, bohrTickDensity]
  | succ n ih =>
      let e := Fin.consEquiv (fun _ : Fin (n + 1) => Option (EmissionFrequency E))
      let K := finiteBohrEmissionInstrument E O g Ω hδ
      let C := bohrRetainedHoleOp E O g Ω δ n
      have h : krausMap (bohrRetainedHoleOp E O g Ω δ (n + 1)) ρ.matrix =
          krausMap C (K.apply ρ).matrix := by
        unfold krausMap
        rw [← e.sum_comp, Fintype.sum_prod_type]
        simp only [e, Fin.consEquiv, Equiv.coe_fn_mk, bohr_hole_op_cons,
          KrausFamily.apply, Matrix.conjTranspose_mul,
          Matrix.mul_assoc, Matrix.mul_sum, Matrix.sum_mul, krausMap]
        exact Finset.sum_comm
      rw [h, ih, bohr_tick_density_first]

private theorem bohr_retained_frame_entry_energy (E : I → ℝ) (O : Matrix I I ℂ) (g Ω δ : ℝ)
    (n : ℕ) (p : BohrRadiation E n × I) {i : I} (hn : bohrRetainedFrame E O g Ω δ n p i ≠ 0) :
    E i = emissionRetainedEnergy E n (bohrRadiationChart E n p) := by
  let j := bohrRadiationChart E n p
  let V := retainedEmissionSequence E O g Ω δ n
  have h := congrArg (fun A : Matrix (EmissionRetention E n) I ℂ => A j i)
    (retained_emission_sequence_energy E O g Ω δ n)
  change (V * emissionHamiltonian E) j i =
    (emissionHamiltonian (emissionRetainedEnergy E n) * V) j i at h
  simp only [emissionHamiltonian, Matrix.mul_diagonal, Matrix.diagonal_mul] at h
  have he : V j i * ((E i : ℂ) - (emissionRetainedEnergy E n j : ℂ)) = 0 := by
    linear_combination h
  have hc := sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hn)
  exact_mod_cast hc

/-- For the original retained radiation, a uniform excited-population
allowance gives the exact ground Gram lower bound. Energy separation makes
this Gram diagonal in the original simple source eigenbasis. -/
theorem bohr_retained_ground_gram (E : I → ℝ) (O : Matrix I I ℂ) (g Ω : ℝ)
    {δ η : ℝ} (hδ : 0 ≤ δ) (hs : Function.Injective E) (ground : I) (n : ℕ)
    (hPop : ∀ i, bohrExcitedPopulation ground (bohrTickDensity E O g Ω hδ (basisState i) n) ≤ η) :
    let A := bohrRadiationBranch (bohrRetainedFrame E O g Ω δ n) ground
    (1 - η) • (1 : Matrix I I ℂ) ≤ Aᴴ * A ∧ Aᴴ * A ≤ 1 := by
  let V := bohrRetainedFrame E O g Ω δ n
  let A := bohrRadiationBranch V ground
  have hdiag (i : I) : (Aᴴ * A) i i =
      ((bohrTickDensity E O g Ω hδ (basisState i) n).matrix ground ground).re := by
    have h := congrArg (fun M : Matrix I I ℂ => M ground ground)
      (bohr_retained_hole_channel E O g Ω hδ (basisState i) n)
    change (krausMap (bohrRetainedHoleOp E O g Ω δ n) (basisState i).matrix) ground ground = _ at h
    have left : (Aᴴ * A) i i =
        (krausMap (bohrRetainedHoleOp E O g Ω δ n) (basisState i).matrix) ground ground := by
      simp only [krausMap, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        basisState, Density.pure, Matrix.vecMulVec_apply, Pi.star_apply, apply_ite (star : ℂ → ℂ),
        star_one, star_zero, ite_mul, mul_ite, mul_zero, Finset.sum_ite_irrel,
        Finset.sum_ite_eq', Finset.mem_univ, if_true, mul_one, bohrRetainedHoleOp, V]
      apply Finset.sum_congr rfl
      intro r _
      simp [A, bohrRadiationBranch, V, mul_comm]
    rw [left, h]
    exact (Complex.conj_eq_iff_re.mp
      ((bohrTickDensity E O g Ω hδ (basisState i) n).positive.isHermitian.apply ground ground)).symm
  have hoff (i j : I) (hij : i ≠ j) : (Aᴴ * A) i j = 0 := by
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro r _
    rw [Matrix.conjTranspose_apply]
    by_cases h : A r i = 0
    · rw [h, star_zero, zero_mul]
    · have h' : A r j = 0 := by
        by_contra hn
        have he := bohr_retained_frame_entry_energy E O g Ω δ n (r, ground) h
        have hj := bohr_retained_frame_entry_energy E O g Ω δ n (r, ground) hn
        exact hij (hs (he.trans hj.symm))
      rw [h', mul_zero]
  have heq : Aᴴ * A = diagonal
      (fun i => (((bohrTickDensity E O g Ω hδ (basisState i) n).matrix ground ground).re : ℂ)) := by
    ext i j
    by_cases hij : i = j
    · subst j; simpa using hdiag i
    · rw [hoff i j hij, Matrix.diagonal_apply_ne _ hij]
  change (1 - η) • (1 : Matrix I I ℂ) ≤ Aᴴ * A ∧ Aᴴ * A ≤ 1
  constructor
  · apply Matrix.le_iff.mpr
    rw [heq, ← Matrix.diagonal_one, ← Matrix.diagonal_smul, Matrix.diagonal_sub]
    apply Matrix.PosSemidef.diagonal
    intro i
    have h := hPop i
    unfold bohrExcitedPopulation at h
    change 0 ≤ ((bohrTickDensity E O g Ω hδ (basisState i) n).matrix ground ground).re -
      (1 - η) • (1 : ℂ)
    rw [Complex.real_smul, mul_one, ← Complex.ofReal_sub]
    exact_mod_cast (show 0 ≤ ((bohrTickDensity E O g Ω hδ (basisState i) n).matrix ground ground).re -
      (1 - η) by linarith)
  · have h := (bohr_radiation_branch_completeness V).trans
        (bohr_retained_frame_encoding E O g Ω hδ n)
    have hsum := Finset.sum_erase_add (s := (univ : Finset I))
      (fun i => (bohrRadiationBranch V i)ᴴ * bohrRadiationBranch V i) (mem_univ ground)
    apply Matrix.le_iff.mpr
    rw [← h, ← hsum, add_sub_cancel_right]
    exact Matrix.posSemidef_sum _ fun _ _ => Matrix.posSemidef_conjTranspose_mul_self _

#print axioms bohr_retained_frame_encoding
#print axioms bohr_retained_hole_channel
#print axioms bohr_retained_ground_gram

end SixBirdsBH.Replica.Gravitational
