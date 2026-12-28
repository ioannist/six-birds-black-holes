import SixBirdsBH.Closure.Smoothness.GroupedBellRecords

/-! The registered control in §4 and Appendix C, in the same port chart
as the unconditional filter. Retain the prior result, both flags, all four
parity reports and the reference. Each of the two error terms is the actual
complete output distance on the specified input. -/
noncomputable section
open scoped Matrix Kronecker ComplexOrder MatrixOrder
namespace SixBirdsBH.Closure.Smoothness.RegisteredBellControl
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Instruments
open SixBirdsBH.Access.TerminalField FilteredPortSource CompletedFlaggedBell GroupedBellRecords

def Zop (z : Qubit) : CMatrix Ports Ports :=
  Matrix.diagonal fun p => if p.1.2 = z then 1 else 0

def readZ : Instrument Ports Ports Qubit Unit where
  op z _ := Zop z
  complete := by
    ext i j
    by_cases h : i = j
    · subst j
      simp [Zop, Matrix.sum_apply, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    · simp [Zop, Matrix.sum_apply, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, h]

def weight (i : Ports) : ℂ := if i.1.1 = i.1.2 ∧ i.2 = (0,0) then 1/2 else 0

/-- Pinching kills both off-diagonal entries of the Bell effect.
The two surviving diagonal entries are each 1/2, only for success flags. -/
theorem pinch : ∑ z, (Zop z)ᴴ * nominalEffect * Zop z = Matrix.diagonal weight := by
  ext i j
  rcases i with ⟨⟨a,b⟩,s⟩
  rcases j with ⟨⟨c,d⟩,t⟩
  simp only [Matrix.sum_apply, Zop, Matrix.diagonal_conjTranspose, Matrix.mul_diagonal,
    Matrix.diagonal_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  by_cases hb : b = d
  · subst d
    by_cases ha : a = b <;> by_cases hc : c = b <;> by_cases hs : s = (0,0) <;>
      by_cases ht : t = (0,0) <;>
      simp_all [nominalEffect, bell_density_entry, basisState,
        Density.pure, Matrix.vecMulVec_apply, Matrix.diagonal_apply, weight, Qubit]
    all_goals aesop
  · simp [hb]

variable {R : Type} [Fintype R] [DecidableEq R]
def prior (R : Type) [Fintype R] [DecidableEq R] := readZ.withReference R

def yes : Finset (Qubit × Fine) := Finset.univ ×ˢ completedRecords

theorem serial_effect :
    selected ((prior R).comp (test R)) yes =
      Matrix.diagonal (fun p : Port R => weight p.2) := by
  have he : selected ((prior R).comp (test R)) yes =
      ∑ z, ((prior R).op z ())ᴴ * selected (test R) completedRecords * (prior R).op z () := by
    simp only [selected, yes, Finset.sum_product, Fintype.sum_prod_type, Fintype.sum_unique, Instrument.comp,
      Matrix.conjTranspose_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]
  rw [he, test_effect]
  simp only [prior, Instrument.withReference, readZ, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  have h := pinch
  ext i j
  simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, ← Finset.mul_sum]
  rw [← Matrix.sum_apply, h]
  rcases i with ⟨r,p⟩
  rcases j with ⟨s,q⟩
  by_cases hr : r = s <;> simp [Matrix.one_apply, Matrix.diagonal_apply, hr]

/-- Every input, including mixed or correlated preparations. -/
theorem ideal (ρ : Density (Port R)) :
    mass yes (blocks ((prior R).comp (test R)) ρ) ≤ 1/2 := by
  unfold blocks
  rw [event_mass, serial_effect]
  calc
    _ ≤ (1/2:ℝ) * (ρ.matrix.trace).re := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul, Complex.re_sum,
        Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      have hp : 0 ≤ (ρ.matrix i i).re := (Complex.le_def.mp (ρ.positive.diag_nonneg (i:=i))).1
      unfold weight
      split
      · simp [Complex.mul_re]
      · simp only [zero_mul, Complex.zero_re]; positivity
    _ = _ := by simp [ρ.trace_one]

variable {K L : Type} [Fintype K] [Fintype L]

theorem after_read (Z : Instrument (Port R) (Port R) Qubit K) (ρ : Density (Port R)) :
    mass yes (blocks (Z.comp (test R)) ρ) =
      ∑ z, (selected (test R) completedRecords * blocks Z ρ z).trace.re := by
  simp only [mass, yes, Finset.sum_product, blocks, Instrument.comp_branch]
  exact Finset.sum_congr rfl fun z _ => event_mass (test R) completedRecords _

/-- First replace the Bell device on the physical read, then replace the read.
No independence between the reference, the records or the ports is needed. -/
theorem serial (ρ : Density (Port R)) (Z : Instrument (Port R) (Port R) Qubit K)
    (B : Instrument (Port R) (Port R) Fine L) :
    let εZ := halfDistance (blocks Z ρ) (blocks (prior R) ρ)
    let εB := halfDistance (blocks (Z.comp B) ρ) (blocks (Z.comp (test R)) ρ)
    mass yes (blocks (Z.comp B) ρ) ≤ 1/2 + εZ + εB := by
  have hb := (abs_le.mp (mass_stability yes (blocks (Z.comp B) ρ)
    (blocks (Z.comp (test R)) ρ) ((normalized _ _).trans (normalized _ _).symm))).2
  have hz : |mass yes (blocks (Z.comp (test R)) ρ) -
      mass yes (blocks ((prior R).comp (test R)) ρ)| ≤
        halfDistance (blocks Z ρ) (blocks (prior R) ρ) := by
    rw [after_read, after_read]
    have h := terminal_cq_effect_expectation_bound (fun _ => selected (test R) completedRecords)
      (blocks Z ρ) (blocks (prior R) ρ) (fun _ => (selected_effect _ _).1)
      (fun _ => (selected_effect _ _).2) ((normalized _ _).trans (normalized _ _).symm)
    simpa only [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re, Finset.sum_sub_distrib,
      halfDistance] using h
  dsimp only
  linarith [(abs_le.mp hz).2, ideal ρ]

#print axioms readZ
#print axioms pinch
#print axioms serial_effect
#print axioms ideal
#print axioms after_read
#print axioms serial
end SixBirdsBH.Closure.Smoothness.RegisteredBellControl
