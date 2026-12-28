import SixBirdsBH.Decoding.LiteralNative.Ordered
import SixBirdsBH.Decoding.Language

noncomputable section
open scoped BigOperators Matrix Kronecker
namespace SixBirdsBH.Certificates.NativeVacuum
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Decoding
open SixBirdsBH.Decoding.ControlledPauli SixBirdsBH.Decoding.PartialCut
open SixBirdsBH.Decoding.LiteralNative
set_option maxHeartbeats 2400000
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The actual H-controlled-P-H circuit, restricted to the prepared vacuum
column. No spectral, Hermitian or source-output premise is used. -/
theorem kickback_zero_column (P : CMatrix I I) (r : Qubit) (i j : I) :
    kickbackMatrix P (r,i) (0,j) =
      (1/2 : ℂ) * ((1 : CMatrix I I) i j + (if r=0 then 1 else -1) * P i j) := by
  have hh : hadamardCoefficient * hadamardCoefficient = (1/2 : ℂ) := by
    simpa only [hadamardCoefficient_star] using hadamardCoefficient_norm
  have hsq : hadamardCoefficient ^ 2 = (1/2 : ℂ) := by simpa only [pow_two] using hh
  fin_cases r <;> by_cases hij : i=j <;>
    simp [kickbackMatrix,controlH,controlOp,controlledMatrix,SingleClifford.matrix,
      Matrix.mul_apply,Fintype.sum_prod_type,Fin.sum_univ_succ,
      Matrix.one_apply,hij]
  all_goals ring_nf; simp only [hsq]; ring

/-- Rightmost controlled-P acts as identity on the actual vacuum input. -/
theorem controlled_right_zero (P : CMatrix I I)
    (M : CMatrix (Qubit × I) (Qubit × I)) (r : Qubit) (i j : I) :
    (M * controlledMatrix P) (r,i) (0,j) = M (r,i) (0,j) := by
  simp [Matrix.mul_apply,Fintype.sum_prod_type,controlledMatrix,Fin.sum_univ_succ,
    Matrix.one_apply]

theorem controlled_left_zero (P : CMatrix I I)
    (M : CMatrix (Qubit × I) (Qubit × I)) (i j : I) :
    (controlledMatrix P * M) (0,i) (0,j) = M (0,i) (0,j) := by
  simp [Matrix.mul_apply,Fintype.sum_prod_type,controlledMatrix,Fin.sum_univ_succ,
    Matrix.one_apply]

theorem controlled_left_one (P : CMatrix I I)
    (M : CMatrix (Qubit × I) (Qubit × I)) (i j : I) :
    (controlledMatrix P * M) (1,i) (0,j) = ∑ k, P i k * M (1,k) (0,j) := by
  simp [Matrix.mul_apply,Fintype.sum_prod_type,controlledMatrix,Fin.sum_univ_succ]

/-- First-column formula for the SAME encoded-SWAP word. The nonzero-control
branch keeps P*Q in chronological order, including every signed phase. -/
theorem swap_zero_column (P Q : CMatrix I I) (r : Qubit) (i j : I) :
    swapMatrix P Q (r,i) (0,j) = (1/2 : ℂ) *
      (if r=0 then (1 : CMatrix I I) i j + Q i j else P i j - (P*Q) i j) := by
  have hs : swapMatrix P Q = controlledMatrix P * kickbackMatrix Q * controlledMatrix P := by
    unfold swapMatrix kickbackMatrix
    noncomm_ring
  rw [hs,controlled_right_zero]
  fin_cases r
  · change (controlledMatrix P * kickbackMatrix Q) (0,i) (0,j) =
      (1/2 : ℂ) * ((1 : CMatrix I I) i j + Q i j)
    rw [controlled_left_zero,kickback_zero_column]
    simp
  · change (controlledMatrix P * kickbackMatrix Q) (1,i) (0,j) =
      (1/2 : ℂ) * (P i j - (P*Q) i j)
    rw [controlled_left_one]
    simp only [kickback_zero_column,show (1 : Qubit)≠0 by decide,if_false,neg_one_mul]
    calc
      (∑ k, P i k * ((1/2 : ℂ) * ((1 : CMatrix I I) k j + -(Q k j)))) =
          ∑ k, (1/2 : ℂ) * (P i k * (1 : CMatrix I I) k j - P i k * Q k j) := by
            apply Finset.sum_congr rfl
            intro k _
            ring
      _ = (1/2 : ℂ) * ((P*1) i j - (P*Q) i j) := by
            simp only [Matrix.mul_apply]
            rw [← Finset.mul_sum,Finset.sum_sub_distrib]
      _ = _ := by rw [Matrix.mul_one]

variable {W : Type} [Fintype W] [DecidableEq W]

/-- Ordinary literal ordered word, not merely an abstract gate with matching
source outputs. This is the input needed by later sparse-matrix certificates. -/
theorem ordered_kickback_vacuum_entry (p : Pauli W) (qs : List W)
    (hn : qs.Nodup) (hall : qs.toFinset=Finset.univ)
    (r : Qubit) (a b : Basis W) :
    (relocate controlChart (cliffordCircuitMatrix (orderedKickback p qs))) (r,a) (0,b) =
      (1/2 : ℂ) * ((1 : CMatrix (Basis W) _) a b +
        (if r=0 then 1 else -1) * p.matrix a b) := by
  rw [orderedKickback_matrix p qs hn hall]
  exact kickback_zero_column _ _ _ _

theorem ordered_swap_vacuum_entry (p q : Pauli W) (qs : List W)
    (hn : qs.Nodup) (hall : qs.toFinset=Finset.univ)
    (r : Qubit) (a b : Basis W) :
    (relocate controlChart (cliffordCircuitMatrix (orderedSwap p q qs))) (r,a) (0,b) =
      (1/2 : ℂ) * (if r=0 then (1 : CMatrix (Basis W) _) a b + q.matrix a b
        else p.matrix a b - (p.matrix*q.matrix) a b) := by
  rw [orderedSwap_matrix p q qs hn hall]
  exact swap_zero_column _ _ _ _ _

#print axioms kickback_zero_column
#print axioms controlled_right_zero
#print axioms controlled_left_zero
#print axioms controlled_left_one
#print axioms swap_zero_column
#print axioms ordered_kickback_vacuum_entry
#print axioms ordered_swap_vacuum_entry
end SixBirdsBH.Certificates.NativeVacuum
