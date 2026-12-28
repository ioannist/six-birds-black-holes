import SixBirdsBH.Adequacy.ClassicalTangent
import SixBirdsBH.Adequacy.RecoveryBridge

noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsBH.Adequacy
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsNeedles.XiCore

def noisyBitBranch (b : Fin 4) : KrausFamily Qubit Qubit Unit :=
  if b.val=3 then isometryFamily xMatrix (SingleClifford.x.isometry _ hadamardCoefficient_norm)
  else isometryFamily 1 (by simp [IsEncoding])

def noisyBit : KrausFamily Qubit Qubit (Fin 4 × Unit) := uniformFamily noisyBitBranch

theorem noisyBit_map (P : CMatrix Qubit Qubit) :
    krausMap noisyBit.op P=(3/4 : ℂ) • P+(1/4 : ℂ) • (xMatrix*P*xMatrix) := by
  rw [noisyBit,uniformFamily_map]
  have hx : xMatrixᴴ=xMatrix := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [xMatrix,Matrix.conjTranspose_apply]
  norm_num [noisyBitBranch,Fin.sum_univ_succ,krausMap,isometryFamily,hx]
  ext i j
  simp only [Matrix.smul_apply,Matrix.add_apply,smul_eq_mul]
  ring

theorem noisyBit_map_entry (P : CMatrix Qubit Qubit) (i j : Qubit) :
    krausMap noisyBit.op P i j=(3/4 : ℂ)*P i j+
      (1/4 : ℂ)*P (if i=0 then 1 else 0) (if j=0 then 1 else 0) := by
  rw [noisyBit_map]
  fin_cases i <;> fin_cases j <;>
    norm_num [xMatrix,Matrix.mul_apply,Matrix.smul_apply,Matrix.add_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_succ,Qubit]

theorem noisyBit_map_injective : Function.Injective (krausMap noisyBit.op) := by
  intro P Q he
  have h00 := congrArg (fun A : CMatrix Qubit Qubit => A 0 0) he
  have h01 := congrArg (fun A : CMatrix Qubit Qubit => A 0 1) he
  have h10 := congrArg (fun A : CMatrix Qubit Qubit => A 1 0) he
  have h11 := congrArg (fun A : CMatrix Qubit Qubit => A 1 1) he
  simp only [noisyBit_map_entry] at h00 h01 h10 h11
  norm_num at h00 h01 h10 h11
  ext i j
  fin_cases i <;> fin_cases j
  · change P 0 0=Q 0 0
    linear_combination (3/2 : ℂ)*h00-(1/2 : ℂ)*h11
  · change P 0 1=Q 0 1
    linear_combination (3/2 : ℂ)*h01-(1/2 : ℂ)*h10
  · change P 1 0=Q 1 0
    linear_combination (3/2 : ℂ)*h10-(1/2 : ℂ)*h01
  · change P 1 1=Q 1 1
    linear_combination (3/2 : ℂ)*h11-(1/2 : ℂ)*h00

def noisyBitStates (b : Bool) : Density Qubit := noisyBit.apply (basisState (if b then 1 else 0))

theorem noisyBitStates_entry (b : Bool) (i j : Qubit) :
    (noisyBitStates b).matrix i j=
      if i=j then (if i=(if b then 1 else 0) then (3/4 : ℂ) else 1/4) else 0 := by
  change krausMap noisyBit.op (basisState (if b then 1 else 0)).matrix i j=_
  rw [noisyBit_map_entry]
  cases b <;> fin_cases i <;> fin_cases j <;>
    norm_num [basisState,Density.pure,Matrix.vecMulVec]

/-- Two full-support outputs cannot be distinguished with certainty by any
positive complete measurement. This is outside the primary Clifford contract. -/
theorem noisyBit_no_classical_recovery : ¬OperationalClassicalRecovery noisyBitStates id := by
  rintro ⟨M,hM⟩
  have h0 := hM false false
  have h1 := hM true false
  have ha : 0≤(M.effect (some false) 0 0).re :=
    (Complex.le_def.mp ((M.positive (some false)).diag_nonneg (i:=0))).1
  have hb : 0≤(M.effect (some false) 1 1).re :=
    (Complex.le_def.mp ((M.positive (some false)).diag_nonneg (i:=1))).1
  norm_num [outcomeProbability,Matrix.trace,Matrix.mul_apply,Fin.sum_univ_succ,
    noisyBitStates_entry] at h0 h1
  linarith

def diagonalQubitProbe : DiagonalLogical Qubit →L[ℝ] HS.TracelessSpace Qubit :=
  (diagonalLogicalSubmodule Qubit).subtype.toContinuousLinearMap

def noisyBitDiagonalProbe : DiagonalLogical Qubit →L[ℝ] HS.TracelessSpace Qubit :=
  noisyBit.tracelessMap.toContinuousLinearMap ∘L diagonalQubitProbe

/-- Zero classical linear residual does not imply operational classical
recovery for general CPTP sources, even on the actual diagonal operator family. -/
theorem noisyBit_zero_diagonal_residual : xi diagonalQubitProbe noisyBitDiagonalProbe=0 := by
  have he := exact_adequacy diagonalQubitProbe noisyBitDiagonalProbe
  apply (he.1.trans (he.2.1.trans he.2.2)).mpr
  intro v hv
  have hm : krausMap noisyBit.op (HS.toMatrix v.val.val)=0 :=
    congrArg (fun w : HS.TracelessSpace Qubit => HS.toMatrix w.val) hv
  have hz : krausMap noisyBit.op (0 : CMatrix Qubit Qubit)=0 := by simp [krausMap]
  have hh := noisyBit_map_injective (hm.trans hz.symm)
  apply Subtype.ext
  exact HS.toMatrix_injective hh

end SixBirdsBH.Adequacy
