import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Star.BigOperators
import Mathlib.Data.Complex.Basic
import Mathlib.Logic.Equiv.Fin.Rotate

/-! Physical cycle contraction for the reduced state of the vectorized
two-bank thermal amplitude. The left and right labels of the observed
bank follow the same cycle. -/
noncomputable section
open Matrix Finset
open scoped BigOperators Matrix

namespace SixBirdsBH.Replica

variable {I A B : Type*} [Fintype I] [DecidableEq I] [Fintype A] [Fintype B]

private def replicaPathProduct (M : Matrix I I ℂ) {n : ℕ} (x : Fin (n+1) → I) (j : I) : ℂ :=
  ∏ k : Fin (n+1), M (x k) ((@Fin.snoc _ (fun _ => I) x j) k.succ)

private theorem replica_path_cons (M : Matrix I I ℂ) {n : ℕ} (x : Fin (n+1) → I) (i j : I) :
    replicaPathProduct M (Fin.cons i x) j = M i (x 0) * replicaPathProduct M x j := by
  unfold replicaPathProduct
  rw [Fin.prod_univ_succ, ← Fin.cons_snoc_eq_snoc_cons]
  simp only [Fin.cons_zero, Fin.cons_succ]
  rw [← Fin.castSucc_zero, Fin.snoc_castSucc]

private theorem replica_matrix_power_entries (M : Matrix I I ℂ) (n : ℕ) (i j : I) :
    (M^(n+1)) i j = ∑ x : Fin n → I, replicaPathProduct M (Fin.cons i x) j := by
  induction n generalizing i with
  | zero =>
    letI : Unique (Fin 0 → I) := ⟨⟨Fin.elim0⟩, fun x => funext (fun k => Fin.elim0 k)⟩
    simp [replicaPathProduct]
    rw [show (1 : Fin 2) = Fin.last 1 from rfl, Fin.snoc_last]
  | succ n ih =>
    rw [pow_succ', Matrix.mul_apply,
      ← (Fin.consEquiv fun _ : Fin (n+1) => I).sum_comp]
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro u _
    rw [ih, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    rw [show (Fin.consEquiv (fun _ : Fin (n+1) => I)) (u,x) = Fin.cons u x from rfl, replica_path_cons]
    simp

private theorem replica_path_closed (M : Matrix I I ℂ) (n : ℕ) (x : Fin (n+1) → I) :
    replicaPathProduct M x (x 0) = ∏ k : Fin (n+1), M (x k) (x (finRotate (n+1) k)) := by
  unfold replicaPathProduct
  apply Finset.prod_congr rfl
  intro k _
  refine congrArg (M (x k)) ?_
  by_cases hk : (k : ℕ) < n
  · let k' : Fin (n+1) := ⟨(k : ℕ)+1, by omega⟩
    have hs : k.succ = k'.castSucc := Fin.ext rfl
    have hr : finRotate (n+1) k = k' := finRotate_of_lt hk
    rw [hs, Fin.snoc_castSucc, hr]
  · have hkl : k = Fin.last n := Fin.ext (by simp only [Fin.val_last]; have := k.is_lt; omega)
    subst k
    rw [finRotate_last, Fin.succ_last, Fin.snoc_last]

/-- Every power of the matrix uses one forward cycle of basis labels. -/
theorem replica_trace_power_cycle (M : Matrix I I ℂ) (n : ℕ) :
    (M^(n+1)).trace = ∑ x : Fin (n+1) → I,
      ∏ k : Fin (n+1), M (x k) (x (finRotate (n+1) k)) := by
  unfold Matrix.trace
  simp only [Matrix.diag_apply]
  simp_rw [replica_matrix_power_entries]
  rw [← (Fin.consEquiv fun _ : Fin (n+1) => I).sum_comp, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro x _
  exact replica_path_closed M n (Fin.cons u x)

def physicalTFDGram (K : Matrix (A × B) (A × B) ℂ) : Matrix (A × A) (A × A) ℂ :=
  fun u v => ∑ y : B × B, K (u.1,y.1) (u.2,y.2) * star (K (v.1,y.1) (v.2,y.2))

/-- For the physical TFD cut `(1R,1L)`, both observed indices advance
by exactly the same permutation in each contracted cycle. `Z` is the
normalization of the supplied thermal amplitude, retained on every copy. -/
theorem physical_tfd_replica_cycle [DecidableEq A] (K : Matrix (A × B) (A × B) ℂ)
    (Z : ℂ) (n : ℕ) :
    (((Z⁻¹) • physicalTFDGram K)^(n+1)).trace =
      (Z⁻¹)^(n+1) * ∑ x : Fin (n+1) → A × A, ∑ y : Fin (n+1) → B × B,
        ∏ k : Fin (n+1), K ((x k).1,(y k).1) ((x k).2,(y k).2) *
          star (K ((x (finRotate (n+1) k)).1,(y k).1) ((x (finRotate (n+1) k)).2,(y k).2)) := by
  rw [replica_trace_power_cycle]
  simp only [Matrix.smul_apply, smul_eq_mul, physicalTFDGram, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  congr 1
  simpa only [Finset.prod_mul_distrib] using Fintype.prod_sum (fun (k : Fin (n+1)) (b : B × B) =>
    K ((x k).1,b.1) ((x k).2,b.2) *
      star (K ((x (finRotate (n+1) k)).1,b.1) ((x (finRotate (n+1) k)).2,b.2)))

#print axioms replica_trace_power_cycle
#print axioms physical_tfd_replica_cycle

def physicalPartialCycle (A B : Type*) (n : ℕ) : Equiv.Perm (Fin n → A × B) where
  toFun x k := ((x (finRotate n k)).1,(x k).2)
  invFun x k := ((x ((finRotate n).symm k)).1,(x k).2)
  left_inv x := by funext k; simp
  right_inv x := by funext k; simp

def physicalReplicaTensor (n : ℕ) (K : Matrix (A × B) (A × B) ℂ) :
    Matrix (Fin n → A × B) (Fin n → A × B) ℂ := fun u v => ∏ k, K (u k) (v k)

private def physical_cycle_pair_chart (A B : Type*) (n : ℕ) :
    ((Fin n → A × B) × (Fin n → A × B)) ≃ ((Fin n → A × A) × (Fin n → B × B)) where
  toFun p := (fun k => ((p.1 k).1,(p.2 k).1), fun k => ((p.1 k).2,(p.2 k).2))
  invFun p := (fun k => ((p.1 k).1,(p.2 k).1), fun k => ((p.1 k).2,(p.2 k).2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- The higher physical cycle is a folded tensor trace with the same
rotation of row and column labels on bank A. Conjugation of the thermal
amplitude is retained in the second tensor, including at copy numbers
greater than two. -/
theorem physical_tfd_replica_fold [DecidableEq A] (K : Matrix (A × B) (A × B) ℂ)
    (Z : ℂ) (n : ℕ) :
    (((Z⁻¹) • physicalTFDGram K)^(n+1)).trace = (Z⁻¹)^(n+1) *
      (physicalReplicaTensor (n+1) K *
        (physicalReplicaTensor (n+1) K)ᴴ.submatrix
          (physicalPartialCycle A B (n+1)) (physicalPartialCycle A B (n+1))).trace := by
  rw [physical_tfd_replica_cycle]
  congr 1
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.submatrix_apply,
    Matrix.conjTranspose_apply, physicalReplicaTensor, star_prod]
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type',
    ← (physical_cycle_pair_chart A B (n+1)).symm.sum_comp]
  apply Finset.sum_congr rfl
  intro z _
  rw [Finset.prod_mul_distrib]
  rfl

#print axioms physical_tfd_replica_fold

end SixBirdsBH.Replica
