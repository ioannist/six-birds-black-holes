import SixBirdsBH.Evaporation.StabilizerExpansion
import SixBirdsBH.Evaporation.OrthogonalPurity

noncomputable section
open scoped BigOperators Matrix Kronecker

namespace SixBirdsBH.Evaporation
open SixBirdsQGGR

theorem partialTrace_kronecker {I J : Type*} [Fintype J]
    (A : CMatrix I I) (B : CMatrix J J) :
    partialTraceRight (A ⊗ₖ B) = Matrix.trace B • A := by
  ext i j
  change (∑ b,A i j * B b b) = (∑ b,B b b) * A i j
  rw [← Finset.mul_sum,mul_comm]

theorem partialTrace_smul {I J : Type*} [Fintype J] (c : ℂ)
    (A : CMatrix (I × J) (I × J)) : partialTraceRight (c • A) = c • partialTraceRight A := by
  ext i j
  simp [partialTraceRight,Finset.mul_sum]

theorem partialTrace_sum {I J G : Type*} [Fintype J] (s : Finset G)
    (A : G → CMatrix (I × J) (I × J)) :
    partialTraceRight (∑ g ∈ s,A g) = ∑ g ∈ s,partialTraceRight (A g) := by
  ext i j
  simp only [partialTraceRight,Matrix.sum_apply]
  exact Finset.sum_comm

theorem relocate_sum {I J G : Type*} (e : I ≃ J) (s : Finset G) (A : G → CMatrix I I) :
    relocate e (∑ g ∈ s,A g) = ∑ g ∈ s,relocate e (A g) := by
  ext i j
  simp [relocate,Matrix.sum_apply]

theorem relocate_smul {I J : Type*} (e : I ≃ J) (c : ℂ) (A : CMatrix I I) :
    relocate e (c • A) = c • relocate e A := rfl

variable {R B : Type*} [Fintype R] [DecidableEq R] [Fintype B] [DecidableEq B]

theorem rightPauli_identity (p : Pauli (R ⊕ B)) (h : p.rightPart.TrivialBits) :
    p.rightPart.matrix = 1 := by
  rw [Pauli.matrix_of_trivial _ h]
  simp [Pauli.rightPart,phase]

theorem pauli_cut_trace (p : Pauli (R ⊕ B)) :
    partialTraceRight (relocate (sumBasisEquiv R B) p.matrix) =
      if p.rightPart.TrivialBits then
        (Fintype.card (Basis B) : ℂ) • p.leftPart.matrix else 0 := by
  rw [Pauli.split_matrix,partialTrace_kronecker,Pauli.trace]
  by_cases h : p.rightPart.TrivialBits <;> simp [h,Pauli.rightPart,phase]

def supportedZ (word : List (CliffordGate (R ⊕ B))) : Finset ((R ⊕ B) → Bool) :=
  Finset.univ.filter (fun z => (stabilizerFamily word z).rightPart.TrivialBits)

def stabilizerRadiation (word : List (CliffordGate (R ⊕ B))) : Density (Basis R) :=
  ((circuitZeroDensity word).reindex (sumBasisEquiv R B)).marginalRight

theorem basis_sum_card : Fintype.card (Basis (R ⊕ B)) =
    Fintype.card (Basis R) * Fintype.card (Basis B) :=
  (Fintype.card_congr (sumBasisEquiv R B)).trans (Fintype.card_prod _ _)

theorem stabilizerRadiation_expansion (word : List (CliffordGate (R ⊕ B))) :
    (stabilizerRadiation word).matrix =
      (Fintype.card (Basis R) : ℂ)⁻¹ •
        ∑ z ∈ supportedZ word,(stabilizerFamily word z).leftPart.matrix := by
  change partialTraceRight (relocate (sumBasisEquiv R B) (circuitZeroDensity word).matrix) = _
  rw [circuitZeroDensity_expansion,relocate_smul,relocate_sum,partialTrace_smul,partialTrace_sum]
  simp only [pauli_cut_trace]
  have hterm (z : (R ⊕ B) → Bool) :
      (if (stabilizerFamily word z).rightPart.TrivialBits then
        (Fintype.card (Basis B) : ℂ) • (stabilizerFamily word z).leftPart.matrix else 0) =
      (Fintype.card (Basis B) : ℂ) •
        (if (stabilizerFamily word z).rightPart.TrivialBits then
          (stabilizerFamily word z).leftPart.matrix else 0) := by split_ifs <;> simp
  simp_rw [hterm]
  rw [← Finset.smul_sum,smul_smul]
  have hd : (Fintype.card (Basis B) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hc : (Fintype.card (Basis (R ⊕ B)) : ℂ)⁻¹ * Fintype.card (Basis B) =
      (Fintype.card (Basis R) : ℂ)⁻¹ := by
    rw [basis_sum_card,Nat.cast_mul,mul_inv_rev]
    field_simp
  rw [hc]
  simp [supportedZ,Finset.sum_filter]

theorem supported_radiation_orthogonal (word : List (CliffordGate (R ⊕ B)))
    (z : (R ⊕ B) → Bool) (hz : z ∈ supportedZ word)
    (z' : (R ⊕ B) → Bool) (hz' : z' ∈ supportedZ word) :
    Matrix.trace ((stabilizerFamily word z).leftPart.matrixᴴ *
      (stabilizerFamily word z').leftPart.matrix) =
      if z=z' then (Fintype.card (Basis R) : ℂ) else 0 := by
  have hb : (stabilizerFamily word z).rightPart.matrix = 1 :=
    rightPauli_identity _ (Finset.mem_filter.mp hz).2
  have hb' : (stabilizerFamily word z').rightPart.matrix = 1 :=
    rightPauli_identity _ (Finset.mem_filter.mp hz').2
  have he := relocate_trace (sumBasisEquiv R B)
    ((stabilizerFamily word z).matrixᴴ * (stabilizerFamily word z').matrix)
  rw [relocate_mul,relocate_adjoint,Pauli.split_matrix,Pauli.split_matrix,hb,hb',
    Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,
    Matrix.conjTranspose_one,Matrix.one_mul,Matrix.trace_kronecker,
    stabilizerFamily_orthogonal] at he
  have hd : (Fintype.card (Basis B) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  apply mul_right_cancel₀ hd
  by_cases h : z=z'
  · simpa only [if_pos h,Matrix.trace_one,basis_sum_card,Nat.cast_mul] using he
  · simpa only [if_neg h,Matrix.trace_one,zero_mul] using he

/-- Actual cut purity is the supported signed-group count divided by the
radiation Hilbert dimension. No rank, integrality or spectrum is assumed. -/
theorem stabilizerRadiation_purity (word : List (CliffordGate (R ⊕ B))) :
    purity (stabilizerRadiation word) =
      ((supportedZ word).card : ℝ) / Fintype.card (Basis R) :=
  purity_of_orthogonal_sum _ _ _ (stabilizerRadiation_expansion word)
    (supported_radiation_orthogonal word)

theorem stabilizerRadiation_entropy (word : List (CliffordGate (R ⊕ B))) :
    renyiTwoBits (stabilizerRadiation word) = (Fintype.card R : ℝ) -
      Real.log ((supportedZ word).card) / Real.log 2 := by
  have hp := purity_pos (stabilizerRadiation word)
  rw [stabilizerRadiation_purity] at hp
  have hk : (0 : ℝ) < (supportedZ word).card := by
    by_contra! h
    have hz : ((supportedZ word).card : ℝ) = 0 := le_antisymm h (by positivity)
    rw [hz,zero_div] at hp
    exact (lt_irrefl 0) hp
  have hd : (0 : ℝ) < Fintype.card (Basis R) := by positivity
  rw [renyiTwoBits_eq_purity]
  change -Real.log (purity (stabilizerRadiation word)) / Real.log 2 = _
  rw [stabilizerRadiation_purity,Real.log_div hk.ne' hd.ne']
  have hdim : Real.log (Fintype.card (Basis R)) / Real.log 2 = Fintype.card R :=
    (maximallyMixed_entropy (Basis R)).symm.trans (maximallyMixed_qubits_entropy R)
  calc
    _ = Real.log (Fintype.card (Basis R)) / Real.log 2 -
        Real.log ((supportedZ word).card) / Real.log 2 := by ring
    _ = _ := by rw [hdim]

end SixBirdsBH.Evaporation
