import SixBirdsBH.Limits.Witness.Quantum
import SixBirdsBH.Evaporation.CliffordCircuit

/-! Stronger protocol algebra: I_cells tensor B plus a full finite site matrix.
Sites use the original flattened coordinate 2*cell+s, s:Fin2. The actual
positivity cone tests every finite compression and every finite complex vector.
The limit is spatially singular but retains the pure internal plus state.

`cellFieldEval` is a RAW vector expectation. Unlike the old fieldEval it does
not insert normalization: identity equals the actual norm squared, and zero
vector gives zero. Validity of finite sources requires support and norm one.

The original source-specific internal density/convergence/capacity return is
owned by the companion CellCapacityReturn leaf. This file proves the quantum
algebra, state validity, scalar restriction and fixed protocol controls only.
Source only; root owns compiler checks and routine repairs.
-/
noncomputable section
open scoped BigOperators Matrix ComplexOrder

namespace SixBirdsBH.Limits.WitnessReturn

abbrev CellObservable := Matrix (Fin 2) (Fin 2) ℂ × FiniteMatrix

def cellOne : CellObservable := (1,0)
def cellMatrixUnit (i j : ℕ) : CellObservable := (0,Finsupp.single (i,j) 1)
def cellPauliX : CellObservable := (!![0,1;1,0],0)
def cellPauliY : CellObservable := (!![0,-Complex.I;Complex.I,0],0)
def cellPauliZ : CellObservable := (!![1,0;0,-1],0)

def cellObservableStar (A : CellObservable) : CellObservable := (A.1ᴴ,finiteStar A.2)

def cellBackgroundEval (K : ℕ) (z : ℕ → ℂ) (B : Matrix (Fin 2) (Fin 2) ℂ) : ℂ :=
  ∑ c ∈ Finset.range K, ∑ s : Fin 2, ∑ t : Fin 2,
    star (z (2*c+s.val)) * B s t * z (2*c+t.val)

def cellFieldEval (K : ℕ) (z : ℕ → ℂ) (A : CellObservable) : ℂ :=
  cellBackgroundEval K z A.1 + matrixEval z A.2

def cellLimitEval (A : CellObservable) : ℂ := (∑ s : Fin 2, ∑ t : Fin 2, A.1 s t)/2

/-- All finite compressions of the actual represented operator, not only
diagonal or plus-vector tests. Arbitrary finite support lies in some 2K range. -/
def CellPositive (A : CellObservable) : Prop :=
  ∀ (K : ℕ) (z : ℕ → ℂ), (∀ n, 2*K ≤ n → z n = 0) →
    (cellFieldEval K z A).im = 0 ∧ 0 ≤ (cellFieldEval K z A).re

def ValidCellQuantumState (phi : CellObservable → ℂ) : Prop :=
  (∀ A B, phi (A+B) = phi A + phi B) ∧
  (∀ (c : ℂ) A, phi (c • A) = c * phi A) ∧
  phi cellOne = 1 ∧
  (∀ A, phi (cellObservableStar A) = star (phi A)) ∧
  (∀ A, CellPositive A → (phi A).im = 0 ∧ 0 ≤ (phi A).re)

theorem cellBackgroundEval_add (K : ℕ) (z : ℕ → ℂ)
    (B C : Matrix (Fin 2) (Fin 2) ℂ) :
    cellBackgroundEval K z (B+C) = cellBackgroundEval K z B + cellBackgroundEval K z C := by
  simp only [cellBackgroundEval, Matrix.add_apply, mul_add, add_mul,
    Finset.sum_add_distrib]

theorem cellBackgroundEval_smul (K : ℕ) (z : ℕ → ℂ) (a : ℂ)
    (B : Matrix (Fin 2) (Fin 2) ℂ) :
    cellBackgroundEval K z (a • B) = a * cellBackgroundEval K z B := by
  simp only [cellBackgroundEval, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro t _
  ring

theorem cellBackgroundEval_star (K : ℕ) (z : ℕ → ℂ)
    (B : Matrix (Fin 2) (Fin 2) ℂ) :
    cellBackgroundEval K z Bᴴ = star (cellBackgroundEval K z B) := by
  simp only [cellBackgroundEval, Matrix.conjTranspose_apply, star_sum,
    Pi.star_apply, star_mul, star_star]
  apply Finset.sum_congr rfl
  intro c _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro t _
  ring

theorem cellFieldEval_add (K : ℕ) (z : ℕ → ℂ) (A B : CellObservable) :
    cellFieldEval K z (A+B) = cellFieldEval K z A + cellFieldEval K z B := by
  change cellBackgroundEval K z (A.1+B.1) + matrixEval z (A.2+B.2) =
    (cellBackgroundEval K z A.1+matrixEval z A.2) +
      (cellBackgroundEval K z B.1+matrixEval z B.2)
  rw [cellBackgroundEval_add, matrixEval_add]
  ring

theorem cellFieldEval_smul (K : ℕ) (z : ℕ → ℂ) (c : ℂ) (A : CellObservable) :
    cellFieldEval K z (c • A) = c * cellFieldEval K z A := by
  change cellBackgroundEval K z (c • A.1) + matrixEval z (c • A.2) =
    c * (cellBackgroundEval K z A.1 + matrixEval z A.2)
  rw [cellBackgroundEval_smul, matrixEval_smul]
  ring

theorem cellFieldEval_star (K : ℕ) (z : ℕ → ℂ) (A : CellObservable) :
    cellFieldEval K z (cellObservableStar A) = star (cellFieldEval K z A) := by
  change cellBackgroundEval K z A.1ᴴ + matrixEval z (finiteStar A.2) =
    star (cellBackgroundEval K z A.1 + matrixEval z A.2)
  rw [cellBackgroundEval_star, matrixEval_star, star_add]

/-- Literal contiguous-site/cell sum adapter; no source normalization is assumed. -/
theorem sum_cells_flat (K : ℕ) (f : ℕ → ℂ) :
    (∑ c ∈ Finset.range K, ∑ s : Fin 2, f (2*c+s.val)) =
      ∑ n ∈ Finset.range (2*K), f n := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, ih]
    rw [show 2*(K+1) = (2*K+1)+1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ]
    simp [Fin.sum_univ_two, add_assoc]

theorem cellFieldEval_one (K : ℕ) (z : ℕ → ℂ) :
    cellFieldEval K z cellOne = ∑ n ∈ Finset.range (2*K), star (z n)*z n := by
  have hcell (c : ℕ) :
      (∑ s : Fin 2, ∑ t : Fin 2,
        star (z (2*c+s.val)) * (1 : Matrix (Fin 2) (Fin 2) ℂ) s t *
          z (2*c+t.val)) =
        ∑ s : Fin 2, star (z (2*c+s.val))*z (2*c+s.val) := by
    norm_num [Fin.sum_univ_two, Matrix.one_apply]
  change cellBackgroundEval K z (1 : Matrix (Fin 2) (Fin 2) ℂ) +
    matrixEval z 0 = _
  rw [show matrixEval z 0 = 0 by simp [matrixEval], add_zero]
  unfold cellBackgroundEval
  simp_rw [hcell]
  exact sum_cells_flat K (fun n => star (z n)*z n)

theorem cellFieldEval_zero (K : ℕ) (A : CellObservable) :
    cellFieldEval K (fun _ => 0) A = 0 := by
  simp [cellFieldEval, cellBackgroundEval, matrixEval]

theorem cellFieldEval_valid_of_finite_normalized (K : ℕ) (z : ℕ → ℂ)
    (hs : ∀ n, 2*K ≤ n → z n = 0)
    (hn : (∑ n ∈ Finset.range (2*K), star (z n)*z n) = 1) :
    ValidCellQuantumState (cellFieldEval K z) := by
  refine ⟨cellFieldEval_add K z, cellFieldEval_smul K z, ?_, cellFieldEval_star K z, ?_⟩
  · rw [cellFieldEval_one, hn]
  · intro A hA
    exact hA K z hs

/-- Unnormalized (1,1) in one actual cell; norm squared is two, not one. -/
def cellPairField (c : ℕ) (n : ℕ) : ℂ := if n = 2*c ∨ n = 2*c+1 then 1 else 0

theorem cellPairField_support (c : ℕ) :
    ∀ n, 2*(c+1) ≤ n → cellPairField c n = 0 := by
  intro n hn
  have h0 : n ≠ 2*c := by omega
  have h1 : n ≠ 2*c+1 := by omega
  simp [cellPairField, h0, h1]

theorem cellPairField_at (c d : ℕ) (s : Fin 2) :
    cellPairField c (2*d+s.val) = if d = c then 1 else 0 := by
  fin_cases s
  · by_cases hd : d = c
    · subst d; simp [cellPairField]
    · have h0 : 2*d ≠ 2*c := by omega
      have h1 : 2*d ≠ 2*c+1 := by omega
      simp [cellPairField, h0, h1, hd]
  · by_cases hd : d = c
    · subst d; simp [cellPairField]
    · have h0 : 2*d+1 ≠ 2*c := by omega
      have h1 : 2*d+1 ≠ 2*c+1 := by omega
      simp [cellPairField, h0, h1, hd]

theorem cellBackgroundEval_pair (c : ℕ) (B : Matrix (Fin 2) (Fin 2) ℂ) :
    cellBackgroundEval (c+1) (cellPairField c) B = ∑ s : Fin 2, ∑ t : Fin 2, B s t := by
  unfold cellBackgroundEval
  rw [Finset.sum_eq_single c]
  · simp [cellPairField_at]
  · intro d _ hd
    simp [cellPairField_at, hd]
  · simp

theorem matrixEval_pair_outside (F : FiniteMatrix) (c : ℕ)
    (hrow : ∀ p ∈ F.support, p.1 < 2*c) : matrixEval (cellPairField c) F = 0 := by
  unfold matrixEval Finsupp.sum
  apply Finset.sum_eq_zero
  intro p hp
  have hr := hrow p hp
  have h0 : p.1 ≠ 2*c := by omega
  have h1 : p.1 ≠ 2*c+1 := by omega
  simp [cellPairField, h0, h1]

/-- Positivity of the limit is derived by a plus-vector test outside the actual
finite correction. The factor two comes from the test vector's norm squared. -/
theorem cellLimitEval_positive (A : CellObservable) (hA : CellPositive A) :
    (cellLimitEval A).im = 0 ∧ 0 ≤ (cellLimitEval A).re := by
  let c := A.2.support.sup (fun p : ℕ × ℕ => p.1) + 1
  have hrow : ∀ p ∈ A.2.support, p.1 < 2*c := by
    intro p hp
    have hle := Finset.le_sup (f := fun p : ℕ × ℕ => p.1) hp
    change p.1 ≤ A.2.support.sup (fun p : ℕ × ℕ => p.1) at hle
    dsimp [c]
    omega
  have h := hA (c+1) (cellPairField c) (cellPairField_support c)
  have he : cellFieldEval (c+1) (cellPairField c) A =
      ∑ s : Fin 2, ∑ t : Fin 2, A.1 s t := by
    rw [cellFieldEval, cellBackgroundEval_pair, matrixEval_pair_outside A.2 c hrow, add_zero]
  rw [he] at h
  constructor
  · change ((∑ s : Fin 2, ∑ t : Fin 2, A.1 s t) / ((2 : ℝ) : ℂ)).im = 0
    rw [Complex.div_ofReal_im, h.1, zero_div]
  · change 0 ≤ ((∑ s : Fin 2, ∑ t : Fin 2, A.1 s t) / ((2 : ℝ) : ℂ)).re
    rw [Complex.div_ofReal_re]
    exact div_nonneg h.2 (by norm_num : (0 : ℝ) ≤ 2)

theorem cellLimitEval_add (A B : CellObservable) :
    cellLimitEval (A+B) = cellLimitEval A + cellLimitEval B := by
  simp [cellLimitEval, Matrix.add_apply, Finset.sum_add_distrib, add_div]

theorem cellLimitEval_smul (c : ℂ) (A : CellObservable) :
    cellLimitEval (c • A) = c * cellLimitEval A := by
  change (∑ s : Fin 2, ∑ t : Fin 2, c * A.1 s t)/2 =
    c * ((∑ s : Fin 2, ∑ t : Fin 2, A.1 s t)/2)
  simp only [← Finset.mul_sum]
  ring

theorem cellLimitEval_star (A : CellObservable) :
    cellLimitEval (cellObservableStar A) = star (cellLimitEval A) := by
  change (∑ s : Fin 2, ∑ t : Fin 2, star (A.1 t s))/2 =
    star ((∑ s : Fin 2, ∑ t : Fin 2, A.1 s t)/2)
  rw [star_div₀]
  have h2 : star (2 : ℂ) = 2 := by norm_num
  rw [h2]
  simp only [star_sum]
  congr 1
  exact Finset.sum_comm

theorem cellLimitEval_one : cellLimitEval cellOne = 1 := by
  norm_num [cellLimitEval, cellOne, Fin.sum_univ_two, Matrix.one_apply]

theorem cellLimitEval_valid : ValidCellQuantumState cellLimitEval :=
  ⟨cellLimitEval_add, cellLimitEval_smul, cellLimitEval_one,
    cellLimitEval_star, cellLimitEval_positive⟩

/-- Actual normalized pure state of the retained internal qubit. -/
def cellPlusState : SixBirdsQGGR.Density (Fin 2) :=
  SixBirdsQGGR.Density.pure (fun _ => SixBirdsBH.Evaporation.hadamardCoefficient) (by
    have h : SixBirdsBH.Evaporation.hadamardCoefficient *
        star SixBirdsBH.Evaporation.hadamardCoefficient = (1/2 : ℂ) := by
      simpa only [mul_comm] using SixBirdsBH.Evaporation.hadamardCoefficient_norm
    rw [Fin.sum_univ_two]
    change SixBirdsBH.Evaporation.hadamardCoefficient *
        star SixBirdsBH.Evaporation.hadamardCoefficient +
      SixBirdsBH.Evaporation.hadamardCoefficient *
        star SixBirdsBH.Evaporation.hadamardCoefficient = 1
    rw [h]
    norm_num)

theorem cellPlusState_matrix : cellPlusState.matrix = fun _ _ => (1/2 : ℂ) := by
  ext s t
  simp only [cellPlusState, SixBirdsQGGR.Density.pure, Matrix.vecMulVec_apply, Pi.star_apply]
  simpa only [mul_comm] using SixBirdsBH.Evaporation.hadamardCoefficient_norm

theorem cellLimitEval_plus_trace (A : CellObservable) :
    cellLimitEval A = Matrix.trace (cellPlusState.matrix * A.1) := by
  rw [cellPlusState_matrix]
  simp only [cellLimitEval, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two]
  ring

theorem cellLimitEval_X : cellLimitEval cellPauliX = 1 := by
  norm_num [cellLimitEval, cellPauliX, Fin.sum_univ_two]
theorem cellLimitEval_Y : cellLimitEval cellPauliY = 0 := by
  norm_num [cellLimitEval, cellPauliY, Fin.sum_univ_two]
theorem cellLimitEval_Z : cellLimitEval cellPauliZ = 0 := by
  norm_num [cellLimitEval, cellPauliZ, Fin.sum_univ_two]

theorem cellFieldEval_matrixUnit (K : ℕ) (z : ℕ → ℂ) (i j : ℕ) :
    cellFieldEval K z (cellMatrixUnit i j) = star (z i)*z j := by
  simp [cellFieldEval, cellBackgroundEval, cellMatrixUnit, matrixEval]

theorem cellLimitEval_matrixUnit (i j : ℕ) : cellLimitEval (cellMatrixUnit i j) = 0 := by
  simp [cellLimitEval, cellMatrixUnit]

def cellFiniteProjection (M : ℕ) : CellObservable :=
  (0, ∑ n ∈ Finset.range (2*M), Finsupp.single (n,n) (1 : ℂ))

theorem cellLimitEval_finiteProjection (M : ℕ) : cellLimitEval (cellFiniteProjection M) = 0 := by
  simp [cellLimitEval, cellFiniteProjection]

/-- The old scalar algebra is retained as an exact subalgebra. -/
def scalarEmbed (A : Observable) : CellObservable :=
  (A.1 • (1 : Matrix (Fin 2) (Fin 2) ℂ), A.2)

theorem cellLimitEval_scalarEmbed (A : Observable) :
    cellLimitEval (scalarEmbed A) = limitEval A := by
  norm_num [cellLimitEval, scalarEmbed, limitEval, Matrix.smul_apply, smul_eq_mul,
    Matrix.one_apply, Fin.sum_univ_two] <;> ring

theorem cellFieldEval_scalar_raw (K : ℕ) (z : ℕ → ℂ) (A : Observable) :
    cellFieldEval K z (scalarEmbed A) =
      A.1 * (∑ n ∈ Finset.range (2*K), star (z n)*z n) + matrixEval z A.2 := by
  have hi : cellBackgroundEval K z (1 : Matrix (Fin 2) (Fin 2) ℂ) =
      ∑ n ∈ Finset.range (2*K), star (z n)*z n := by
    simpa [cellFieldEval, cellOne, matrixEval] using cellFieldEval_one K z
  change cellBackgroundEval K z (A.1 • (1 : Matrix (Fin 2) (Fin 2) ℂ)) +
    matrixEval z A.2 = _
  rw [cellBackgroundEval_smul, hi]

/-- Equality with old normalized fieldEval needs the actual norm-one premise. -/
theorem cellFieldEval_scalarEmbed (K : ℕ) (z : ℕ → ℂ) (A : Observable)
    (hn : (∑ n ∈ Finset.range (2*K), star (z n)*z n) = 1) :
    cellFieldEval K z (scalarEmbed A) = fieldEval z A := by
  rw [cellFieldEval_scalar_raw, hn, mul_one]
  rfl

/-- Spatial singularity remains: already the old scalar restriction rules out
every finite density representation, independently of the retained qubit. -/
theorem cellLimitEval_no_finite_density (D : FiniteMatrix) :
    ¬∀ A : Observable, densityEval D A = cellLimitEval (scalarEmbed A) := by
  simpa only [cellLimitEval_scalarEmbed] using limitEval_no_finite_density D

open SixBirdsBH.Singularity.Localization SixBirdsBH.Singularity.Completion.Model

private theorem route_norm_range (j : ℕ) (plus : Bool) :
    (∑ n ∈ Finset.range (2 * SixBirdsBH.Singularity.Localization.cellCount
      (SixBirdsBH.Singularity.Completion.Model.resolutionDepth j)),
      (SixBirdsBH.Singularity.Completion.Model.paddedRoute j plus n)^2) = 1 := by
  have h := actual_finite_unit_norm j plus
  have he := (siteChart (resolutionDepth j)).sum_comp
    (fun p : Fin (cellCount (resolutionDepth j)*2) => (paddedRoute j plus p.val)^2)
  have hf : (∑ p : Fin (cellCount (resolutionDepth j)*2),
      (paddedRoute j plus p.val)^2) = 1 := he.symm.trans h
  have hr := (Fin.sum_univ_eq_sum_range (fun n => (paddedRoute j plus n)^2)
    (cellCount (resolutionDepth j)*2)).symm.trans hf
  simpa only [Nat.mul_comm] using hr

/-- The same actual P43 source, normalized by its accepted finite source proof. -/
theorem actual_route_cell_state_valid (j : ℕ) (plus : Bool) :
    ValidCellQuantumState
      (cellFieldEval (SixBirdsBH.Singularity.Localization.cellCount
        (SixBirdsBH.Singularity.Completion.Model.resolutionDepth j))
        (fun n => (SixBirdsBH.Singularity.Completion.Model.paddedRoute j plus n : ℂ))) := by
  apply cellFieldEval_valid_of_finite_normalized
  · intro n hn
    have hs := padded_support j plus n (by simpa only [Nat.mul_comm] using hn)
    simp only [hs, Complex.ofReal_zero]
  · have hc := congrArg (fun r : ℝ => (r : ℂ)) (route_norm_range j plus)
    simpa [Complex.ofReal_sum, Complex.ofReal_pow, pow_two] using hc

#print axioms CellObservable
#print axioms cellOne
#print axioms cellMatrixUnit
#print axioms cellPauliX
#print axioms cellPauliY
#print axioms cellPauliZ
#print axioms cellObservableStar
#print axioms cellBackgroundEval
#print axioms cellFieldEval
#print axioms cellLimitEval
#print axioms CellPositive
#print axioms ValidCellQuantumState
#print axioms cellBackgroundEval_add
#print axioms cellBackgroundEval_smul
#print axioms cellBackgroundEval_star
#print axioms cellFieldEval_add
#print axioms cellFieldEval_smul
#print axioms cellFieldEval_star
#print axioms sum_cells_flat
#print axioms cellFieldEval_one
#print axioms cellFieldEval_zero
#print axioms cellFieldEval_valid_of_finite_normalized
#print axioms cellPairField
#print axioms cellPairField_support
#print axioms cellPairField_at
#print axioms cellBackgroundEval_pair
#print axioms matrixEval_pair_outside
#print axioms cellLimitEval_positive
#print axioms cellLimitEval_add
#print axioms cellLimitEval_smul
#print axioms cellLimitEval_star
#print axioms cellLimitEval_one
#print axioms cellLimitEval_valid
#print axioms cellPlusState
#print axioms cellPlusState_matrix
#print axioms cellLimitEval_plus_trace
#print axioms cellLimitEval_X
#print axioms cellLimitEval_Y
#print axioms cellLimitEval_Z
#print axioms cellFieldEval_matrixUnit
#print axioms cellLimitEval_matrixUnit
#print axioms cellFiniteProjection
#print axioms cellLimitEval_finiteProjection
#print axioms scalarEmbed
#print axioms cellLimitEval_scalarEmbed
#print axioms cellFieldEval_scalar_raw
#print axioms cellFieldEval_scalarEmbed
#print axioms cellLimitEval_no_finite_density
#print axioms actual_route_cell_state_valid

end SixBirdsBH.Limits.WitnessReturn
