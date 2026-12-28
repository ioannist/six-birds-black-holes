import SixBirdsBH.Evaporation.PauliTrace
import SixBirdsBH.Evaporation.PureStates

noncomputable section
open scoped BigOperators Matrix Kronecker

namespace SixBirdsBH.Evaporation
open SixBirdsQGGR
variable {W : Type*} [Fintype W] [DecidableEq W]

/-- A complete signed Pauli expansion transported by the actual Clifford
word. Choice supplies a matrix-normalizer witness, not a target entropy. -/
def stabilizerFamily (word : List (CliffordGate W)) (z : W → Bool) : Pauli W :=
  Classical.choose ((cliffordCircuit_isClifford word).2 (zPauli z))

theorem stabilizerFamily_conjugation (word : List (CliffordGate W)) (z : W → Bool) :
    cliffordCircuitMatrix word * (zPauli z).matrix * (cliffordCircuitMatrix word)ᴴ =
      (stabilizerFamily word z).matrix :=
  Classical.choose_spec ((cliffordCircuit_isClifford word).2 (zPauli z))

def circuitZeroDensity (word : List (CliffordGate W)) : Density (Basis W) :=
  (basisState (zeroWord W)).encode (cliffordCircuitMatrix word) (cliffordCircuit_isClifford word).1

theorem circuitZeroDensity_pure (word : List (CliffordGate W)) :
    HasPureKet (circuitZeroDensity word) := (basisState_hasPureKet _).encode _ _

/-- Full state interpretation: the actual output density is the normalized
sum of all transported signed Z words. No projector/entropy equality is an input. -/
theorem circuitZeroDensity_expansion (word : List (CliffordGate W)) :
    (circuitZeroDensity word).matrix =
      (Fintype.card (Basis W) : ℂ)⁻¹ • ∑ z : W → Bool, (stabilizerFamily word z).matrix := by
  have hd : (Fintype.card (Basis W) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hz : (basisState (zeroWord W)).matrix =
      (Fintype.card (Basis W) : ℂ)⁻¹ • ∑ z : W → Bool, (zPauli z).matrix := by
    rw [zero_density_z_expansion,smul_smul,inv_mul_cancel₀ hd,one_smul]
  change cliffordCircuitMatrix word * (basisState (zeroWord W)).matrix *
    (cliffordCircuitMatrix word)ᴴ = _
  rw [hz,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_sum,Matrix.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro z _
  exact stabilizerFamily_conjugation word z

theorem encoding_hs_trace {I : Type*} [Fintype I] [DecidableEq I]
    (U A B : CMatrix I I) (hU : IsEncoding U) :
    Matrix.trace ((U*A*Uᴴ)ᴴ*(U*B*Uᴴ)) = Matrix.trace (Aᴴ*B) := by
  have hu : Uᴴ*U=1 := hU
  have hm : (U*A*Uᴴ)ᴴ*(U*B*Uᴴ) = U*(Aᴴ*B)*Uᴴ := by
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
    calc
      _ = U*Aᴴ*(Uᴴ*U)*B*Uᴴ := by noncomm_ring
      _ = _ := by rw [hu]; noncomm_ring
  rw [hm,encoding_trace U hU]

theorem stabilizerFamily_orthogonal (word : List (CliffordGate W)) (z z' : W → Bool) :
    Matrix.trace ((stabilizerFamily word z).matrixᴴ * (stabilizerFamily word z').matrix) =
      if z=z' then (Fintype.card (Basis W) : ℂ) else 0 := by
  rw [← stabilizerFamily_conjugation word z,← stabilizerFamily_conjugation word z',
    encoding_hs_trace _ _ _ (cliffordCircuit_isClifford word).1,zPauli_orthogonal]

end SixBirdsBH.Evaporation
