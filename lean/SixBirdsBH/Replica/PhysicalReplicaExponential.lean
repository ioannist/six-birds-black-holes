import SixBirdsBH.Replica.PhysicalReplicaFluctuation
import Mathlib.LinearAlgebra.Matrix.Reindex

/-! The two thermal exponential factors on the original replica basis. -/
noncomputable section
open Matrix Finset NormedSpace SixBirdsQGGR SixBirdsBH.Evaporation
open scoped BigOperators Matrix Matrix.Norms.L2Operator Kronecker

namespace SixBirdsBH.Replica

variable {D : Type*} [Fintype D] [DecidableEq D] {r : ℕ}

private def replicaAt (i : Fin r) (M : Matrix D D ℂ) : Matrix (Fin r → D) (Fin r → D) ℂ :=
  FiniteTensor.matrix (fun j => if j=i then M else 1)

private theorem replica_at_entry (i : Fin r) (M : Matrix D D ℂ) (x y : Fin r → D) :
    replicaAt i M x y =
      (∏ j ∈ Finset.univ.erase i, (1 : Matrix D D ℂ) (x j) (y j)) * M (x i) (y i) := by
  unfold replicaAt
  rw [FiniteTensor.matrix_apply, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i), if_pos rfl]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  rw [if_neg (Finset.mem_erase.mp hj).1]

def physicalReplicaSlot (i : Fin r) :
    Matrix D D ℂ →ₐ[ℂ] Matrix (Fin r → D) (Fin r → D) ℂ where
  toFun := replicaAt i
  map_one' := by
    unfold replicaAt
    simp only [ite_self]
    exact FiniteTensor.matrix_one
  map_mul' M N := by
    unfold replicaAt
    rw [← FiniteTensor.matrix_mul]
    congr 1
    funext j
    by_cases h : j=i <;> simp [h]
  map_zero' := by ext x y; simp [replica_at_entry]
  map_add' M N := by ext x y; simp [replica_at_entry, mul_add]
  commutes' z := by
    ext x y
    have h1 : replicaAt i (1 : Matrix D D ℂ) x y = (1 : Matrix (Fin r → D) (Fin r → D) ℂ) x y := by
      unfold replicaAt
      simpa only [ite_self] using congrFun (congrFun (FiniteTensor.matrix_one (ι := fun _ : Fin r => D)) x) y
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    change replicaAt i (z • (1 : Matrix D D ℂ)) x y = (z • (1 : Matrix (Fin r → D) (Fin r → D) ℂ)) x y
    simp only [Matrix.smul_apply]
    rw [← h1, replica_at_entry, replica_at_entry]
    simp [mul_left_comm]

theorem physical_replica_slot_exp (i : Fin r) (M : Matrix D D ℂ) :
    physicalReplicaSlot i (exp M) = exp (physicalReplicaSlot i M) := by
  letI : NormedAlgebra ℚ (Matrix D D ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  letI : NormedAlgebra ℚ (Matrix (Fin r → D) (Fin r → D) ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  exact NormedSpace.map_exp (physicalReplicaSlot i)
    (physicalReplicaSlot i).toLinearMap.continuous_of_finiteDimensional M

theorem physical_replica_slots_commute (i j : Fin r) (hij : i ≠ j) (M N : Matrix D D ℂ) :
    Commute (physicalReplicaSlot i M) (physicalReplicaSlot j N) := by
  change Commute (replicaAt i M) (replicaAt j N)
  show replicaAt i M * replicaAt j N = replicaAt j N * replicaAt i M
  simp only [replicaAt, ← FiniteTensor.matrix_mul]
  congr 1
  funext l
  by_cases hi : l=i
  · subst l
    simp [hij]
  · by_cases hj : l=j
    · simp only [if_neg hi, if_pos hj, mul_one, one_mul]
    · simp only [if_neg hi, if_neg hj, mul_one]

private theorem replica_exp_support (s : Finset (Fin r)) (M : Matrix D D ℂ) :
    exp (∑ i ∈ s, physicalReplicaSlot i M) =
      FiniteTensor.matrix (fun i => if i ∈ s then exp M else 1) := by
  induction s using Finset.induction_on with
  | empty => simp [FiniteTensor.matrix_one]
  | insert j s hj ih =>
    have hcomm : Commute (physicalReplicaSlot j M) (∑ i ∈ s, physicalReplicaSlot i M) := by
      apply Commute.sum_right
      intro i hi
      exact physical_replica_slots_commute j i (fun h => hj (h.symm ▸ hi)) M M
    rw [Finset.sum_insert hj, Matrix.exp_add_of_commute _ _ hcomm, ih, ← physical_replica_slot_exp]
    change replicaAt j (exp M) * _ = _
    simp only [replicaAt, ← FiniteTensor.matrix_mul]
    congr 1
    funext i
    by_cases hi : i=j
    · subst i; simp [hj]
    · simp [hi]

theorem physical_replica_tensor_exp (r : ℕ) (M : Matrix D D ℂ) :
    exp (∑ i : Fin r, physicalReplicaSlot i M) =
      FiniteTensor.matrix (fun _ : Fin r => exp M) := by
  simpa only [Finset.mem_univ, if_true] using replica_exp_support (Finset.univ : Finset (Fin r)) M

def physicalReplicaFold (A B : Type*) [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] (r : ℕ) :
    Matrix (Fin r → A × B) (Fin r → A × B) ℂ ≃ₐ[ℂ]
      Matrix (Fin r → A × B) (Fin r → A × B) ℂ :=
  Matrix.reindexAlgEquiv ℂ ℂ (physicalPartialCycle A B r).symm

theorem physical_replica_fold_exp {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (M : Matrix (Fin r → A × B) (Fin r → A × B) ℂ) :
    physicalReplicaFold A B r (exp M) = exp (physicalReplicaFold A B r M) := by
  letI : NormedAlgebra ℚ (Matrix (Fin r → A × B) (Fin r → A × B) ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  exact NormedSpace.map_exp (physicalReplicaFold A B r)
    (physicalReplicaFold A B r).toLinearEquiv.toLinearMap.continuous_of_finiteDimensional M

private theorem physical_replica_slot_tensor_pair {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (i : Fin r) (P : Matrix A A ℂ) (Q : Matrix B B ℂ) :
    physicalReplicaSlot i (P ⊗ₖ Q) = physicalColouredPlacement i i P Q := by
  ext x y
  change replicaAt i (P ⊗ₖ Q) x y = _
  simp only [replicaAt, FiniteTensor.matrix_apply, physicalColouredPlacement, physicalBankPlaced,
    ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  by_cases h : j=i
  · simp [h]
  · simp only [if_neg h]
    rw [← Matrix.one_kronecker_one]
    rfl

private theorem physical_syk_slot_placed {n m r : ℕ} (i : Fin r) (w : physicalSYKLabels n m) :
    physicalReplicaSlot i (physicalSYKOperator w) =
      physicalSYKPlacedOperator (n := n) (m := m) (i,i,w) := by
  rcases w with w | w | ⟨s,t⟩ <;> exact physical_replica_slot_tensor_pair i _ _

private theorem physical_syk_fold_placed {n m r : ℕ} (i : Fin r) (w : physicalSYKLabels n m) :
    physicalReplicaFold (Basis (Fin n)) (Basis (Fin m)) r (physicalSYKPlacedOperator (i,i,w)) =
      physicalSYKPlacedOperator (n := n) (m := m) (finRotate r i,i,w) := by
  rcases w with w | w | ⟨s,t⟩ <;> exact physical_colour_fold i i _ _

def physicalSYKReplicaForward {n m : ℕ} (r : ℕ) (J Jhat : ℝ)
    (g : physicalSYKLabels n m → ℝ) :
    Matrix (Fin r → PhysicalSYKBasis n m) (Fin r → PhysicalSYKBasis n m) ℂ :=
  ∑ i : Fin r, (physicalSYKColourField J Jhat g (.inl i) +
    physicalSYKColourField J Jhat g (.inr (.inl i)) +
    physicalSYKColourField J Jhat g (.inr (.inr (i,i))))

def physicalSYKReplicaFolded {n m : ℕ} (r : ℕ) (J Jhat : ℝ)
    (g : physicalSYKLabels n m → ℝ) :
    Matrix (Fin r → PhysicalSYKBasis n m) (Fin r → PhysicalSYKBasis n m) ℂ :=
  ∑ i : Fin r, (physicalSYKColourField J Jhat g (.inl (finRotate r i)) +
    physicalSYKColourField J Jhat g (.inr (.inl i)) +
    physicalSYKColourField J Jhat g (.inr (.inr (finRotate r i,i))))

theorem physical_syk_colour_sum {n m r : ℕ} (a b : Fin r) (J Jhat : ℝ)
    (g : physicalSYKLabels n m → ℝ) :
    (∑ w, physicalSYKCoefficients J Jhat g w • physicalSYKPlacedOperator (n := n) (m := m) (a,b,w)) =
      physicalSYKColourField J Jhat g (.inl a) +
        physicalSYKColourField J Jhat g (.inr (.inl b)) +
        physicalSYKColourField J Jhat g (.inr (.inr (a,b))) := by
  have hl (s : MajoranaSupport n 4) :
      physicalSYKPlacedOperator (n := n) (m := m) (a,b,.inl s) =
        physicalSYKPlacedOperator (n := n) (m := m) (a,a,.inl s) :=
    physical_colour_left_independent_of_complement_slot a b a _
  have hr (t : MajoranaSupport m 4) :
      physicalSYKPlacedOperator (n := n) (m := m) (a,b,.inr (.inl t)) =
        physicalSYKPlacedOperator (n := n) (m := m) (b,b,.inr (.inl t)) :=
    physical_colour_right_independent_of_observed_slot a b b _
  unfold physicalSYKColourField
  simp only [Fintype.sum_sum_type, physicalSYKColourMonomial, physicalSYKColourPlacement,
    Option.elim, smul_zero, Finset.sum_const_zero, add_zero, zero_add, hl, hr, add_assoc]

theorem physical_syk_replica_generators {n m : ℕ} (r : ℕ) (J Jhat : ℝ)
    (g : physicalSYKLabels n m → ℝ) :
    (∑ i : Fin r, physicalReplicaSlot i (physicalSYKHamiltonian J Jhat g)) =
      physicalSYKReplicaForward r J Jhat g ∧
    physicalReplicaFold (Basis (Fin n)) (Basis (Fin m)) r
      (physicalSYKReplicaForward r J Jhat g) = physicalSYKReplicaFolded r J Jhat g := by
  have h (i : Fin r) : physicalReplicaSlot i (physicalSYKHamiltonian J Jhat g) =
      ∑ w, physicalSYKCoefficients J Jhat g w • physicalSYKPlacedOperator (n := n) (m := m) (i,i,w) := by
    simp only [physicalSYKHamiltonian, physicalSYKCoefficients, map_sum, AlgHom.map_smul_of_tower,
      physical_syk_slot_placed]
  constructor
  · unfold physicalSYKReplicaForward
    simp_rw [h, physical_syk_colour_sum]
  · unfold physicalSYKReplicaForward physicalSYKReplicaFolded
    let F := physicalReplicaFold (Basis (Fin n)) (Basis (Fin m)) r
    have hsmul (c : ℝ) (M) : F (c • M) = c • F M := F.toAlgHom.map_smul_of_tower c M
    dsimp only [F] at hsmul
    simp_rw [← physical_syk_colour_sum, map_sum, hsmul, physical_syk_fold_placed]

theorem physical_syk_replica_forward_exp {n m : ℕ} (r : ℕ) (J Jhat : ℝ)
    (g : physicalSYKLabels n m → ℝ) (z : ℂ) :
    physicalReplicaTensor r (exp (z • physicalSYKHamiltonian J Jhat g)) =
      exp (z • physicalSYKReplicaForward r J Jhat g) := by
  change FiniteTensor.matrix (fun _ : Fin r => exp (z • physicalSYKHamiltonian J Jhat g)) =
    exp (z • physicalSYKReplicaForward r J Jhat g)
  rw [← physical_replica_tensor_exp]
  simp_rw [map_smul]
  rw [← Finset.smul_sum, (physical_syk_replica_generators r J Jhat g).1]

theorem physical_syk_replica_folded_exp {n m : ℕ} (r : ℕ) (J Jhat : ℝ)
    (g : physicalSYKLabels n m → ℝ) (z : ℂ) :
    physicalReplicaFold (Basis (Fin n)) (Basis (Fin m)) r
      (physicalReplicaTensor r (exp (z • physicalSYKHamiltonian J Jhat g))) =
        exp (z • physicalSYKReplicaFolded r J Jhat g) := by
  rw [physical_syk_replica_forward_exp, physical_replica_fold_exp, map_smul,
    (physical_syk_replica_generators r J Jhat g).2]

set_option maxHeartbeats 1000000 in
/-- The actual density moment is the normalized trace of the two
coloured exponential factors. The folded factor retains the conjugate
phase and the same original draw and temperature. -/
theorem physical_syk_thermal_density_two_exponentials {n m : ℕ} (J Jhat : ℝ)
    (g : physicalSYKLabels n m → ℝ) (β t : ℝ) (s : ℕ) :
    let z := Complex.ofReal (-β/2) - Complex.I * (t : ℂ)
    let H := physicalSYKHamiltonian J Jhat g
    let Z := (exp ((Complex.ofReal (-β)) • H)).trace
    (((physicalSYKThermalDensity J Jhat g β t).matrix)^(s+1)).trace =
      (Z⁻¹)^(s+1) *
        (exp (z • physicalSYKReplicaForward (s+1) J Jhat g) *
          exp ((star z) • physicalSYKReplicaFolded (s+1) J Jhat g)).trace := by
  let z := Complex.ofReal (-β/2) - Complex.I * (t : ℂ)
  let H := physicalSYKHamiltonian J Jhat g
  have hH : H.IsHermitian := physical_syk_hermitian J Jhat g
  have hstar : (exp (z • H))ᴴ = exp ((star z) • H) := by
    rw [← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, hH.eq]
  dsimp only [physicalSYKThermalDensity]
  rw [physical_thermal_density_fold]
  change _ * (physicalReplicaTensor (s+1) (exp (z • H)) *
    physicalReplicaFold (Basis (Fin n)) (Basis (Fin m)) (s+1)
      ((physicalReplicaTensor (s+1) (exp (z • H)))ᴴ)).trace = _
  have hT : (physicalReplicaTensor (s+1) (exp (z • H)))ᴴ =
      physicalReplicaTensor (s+1) (exp ((star z) • H)) := by
    change (FiniteTensor.matrix (fun _ : Fin (s+1) => exp (z • H)))ᴴ =
      FiniteTensor.matrix (fun _ : Fin (s+1) => exp ((star z) • H))
    rw [← FiniteTensor.matrix_conjTranspose]
    simp only [hstar]
  rw [hT, physical_syk_replica_forward_exp, physical_syk_replica_folded_exp]

theorem physical_syk_replica_gibbs_power {n m : ℕ} (r : ℕ) (J Jhat : ℝ)
    (g : physicalSYKLabels n m → ℝ) (β : ℝ) :
    (exp ((Complex.ofReal (-β)) • physicalSYKReplicaForward r J Jhat g)).trace =
      ((exp ((Complex.ofReal (-β)) • physicalSYKHamiltonian J Jhat g)).trace)^r := by
  rw [← physical_syk_replica_forward_exp]
  change (FiniteTensor.matrix (fun _ : Fin r => exp ((Complex.ofReal (-β)) • physicalSYKHamiltonian J Jhat g))).trace = _
  rw [FiniteTensor.trace_matrix]
  simp

#print axioms physical_replica_slot_exp
#print axioms physical_replica_tensor_exp
#print axioms physical_replica_fold_exp
#print axioms physical_syk_replica_generators
#print axioms physical_syk_thermal_density_two_exponentials
#print axioms physical_syk_replica_gibbs_power

end SixBirdsBH.Replica
