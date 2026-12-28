import SixBirdsBH.Access.PauliTomography
import SixBirdsBH.Decoding.PauliMeasurements
import SixBirdsBH.Examples.InstrumentControls

noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder
namespace SixBirdsBH.Access
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Instruments SixBirdsBH.Decoding

def localTomographyPOVM (a : Fin 4) : FinitePOVM Qubit Qubit :=
  ![zPOVM,xPOVM,rotatePOVM xPOVM OneGate.s.matrix OneGate.s.isometry,zPOVM] a

def localSign (a : Fin 4) (b : Qubit) : ℝ := if a=0 ∨ b=0 then 1 else -1

theorem local_tomography_projective (a : Fin 4) (b : Qubit) :
    (localTomographyPOVM a).effect b*(localTomographyPOVM a).effect b=(localTomographyPOVM a).effect b := by
  fin_cases a
  · exact zPOVM_projective b
  · exact xPOVM_projective b
  · exact rotatePOVM_projective xPOVM xPOVM_projective OneGate.s.matrix OneGate.s.isometry b
  · exact zPOVM_projective b

theorem local_tomography_spectral (a : Fin 4) :
    (∑ b : Qubit,(localSign a b : ℂ) • (localTomographyPOVM a).effect b)=localPauli a := by
  have hs : (starRingEnd ℂ) hadamardCoefficient=hadamardCoefficient := hadamardCoefficient_star
  have hh : hadamardCoefficient*hadamardCoefficient=(1/2 : ℂ) := by
    simpa only [hadamardCoefficient_star] using hadamardCoefficient_norm
  ext i j
  fin_cases a <;> fin_cases i <;> fin_cases j <;>
    norm_num [localTomographyPOVM,localSign,localPauli,yMatrix,xPOVM,rotatePOVM,zPOVM,
      SixBirdsBH.Examples.xPOVM_entry,hUnitary,OneGate.matrix,SingleClifford.matrix,xMatrix,zMatrix,basisState,Density.pure,
      Matrix.vecMulVec,Matrix.vecHead,Matrix.vecTail,Matrix.vecMul,dotProduct,Matrix.mul_apply,Matrix.conjTranspose_apply,Fin.sum_univ_succ,Qubit,hs,hh] <;>
      (try simp only [← mul_assoc,hh]) <;> ring

variable {W : Type*} [Fintype W] [DecidableEq W]

def tomographyPOVM (s : W → Fin 4) : FinitePOVM (Basis W) (Basis W) where
  effect h := FiniteTensor.matrix (fun w => (localTomographyPOVM (s w)).effect (h w))
  positive h := FiniteTensor.matrix_posSemidef _ (fun w => (localTomographyPOVM (s w)).positive (h w))
  complete := by
    rw [tensor_sum]
    have h : (fun w => ∑ b,(localTomographyPOVM (s w)).effect b)=fun _ : W => (1 : CMatrix Qubit Qubit) :=
      funext (fun w => (localTomographyPOVM (s w)).complete)
    rw [h]
    exact FiniteTensor.matrix_one

def pauliSign (s : W → Fin 4) (h : Basis W) : ℝ := ∏ w,localSign (s w) (h w)

theorem tomography_spectral (s : W → Fin 4) :
    (∑ h : Basis W,(pauliSign s h : ℂ) • (tomographyPOVM s).effect h)=pauliTensor s := by
  ext a b
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,pauliSign,Complex.ofReal_prod,
    tomographyPOVM,FiniteTensor.matrix_apply,← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun w h => (localSign (s w) h : ℂ)*(localTomographyPOVM (s w)).effect h (a w) (b w))]
  change (∏ w,∑ h,(localSign (s w) h : ℂ)*(localTomographyPOVM (s w)).effect h (a w) (b w))=_
  have he (w : W) := congrArg (fun P : CMatrix Qubit Qubit => P (a w) (b w)) (local_tomography_spectral (s w))
  simpa only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul] using congrArg (fun f : W → ℂ => ∏ w,f w) (funext he)

theorem pauli_trace_from_probabilities (s : W → Fin 4) (ρ : Density (Basis W)) :
    Matrix.trace (pauliTensor s*ρ.matrix)=
      ((∑ h : Basis W,pauliSign s h*outcomeProbability (tomographyPOVM s) h ρ : ℝ) : ℂ) := by
  rw [← tomography_spectral,Matrix.sum_mul,Matrix.trace_sum]
  simp only [Matrix.smul_mul,Matrix.trace_smul,smul_eq_mul,trace_effect_real,Complex.ofReal_sum,Complex.ofReal_mul]

theorem density_eq_of_tomography_probabilities (ρ σ : Density (Basis W))
    (h : ∀ (s : W → Fin 4) (b : Basis W),
      outcomeProbability (tomographyPOVM s) b ρ=outcomeProbability (tomographyPOVM s) b σ) : ρ=σ := by
  apply density_eq_of_pauli_traces
  intro s
  simp_rw [pauli_trace_from_probabilities,h]

end SixBirdsBH.Access
