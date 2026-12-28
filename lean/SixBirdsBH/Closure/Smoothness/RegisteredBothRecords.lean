import SixBirdsBH.Closure.Smoothness.RegisteredBellControl

/-! The installed read may keep a separate result for the physical
flag. Neither the prior flag nor any of the six later records is discarded
in computing either disturbance. -/
noncomputable section
open scoped Matrix Kronecker ComplexOrder MatrixOrder
namespace SixBirdsBH.Closure.Smoothness.RegisteredBothRecords
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Instruments
open SixBirdsBH.Access.TerminalField FilteredPortSource CompletedFlaggedBell GroupedBellRecords
open RegisteredBellControl
set_option maxHeartbeats 1300000

abbrev Pair := Qubit × Qubit

def seen (p : Ports) : Pair := (p.1.2,p.2.2)
def gate (z : Pair) : CMatrix Ports Ports :=
  Matrix.diagonal fun p => if seen p = z then 1 else 0

def both : Instrument Ports Ports Pair Unit where
  op z _ := gate z
  complete := by
    ext i j
    by_cases h : i = j
    · subst j
      simp [gate, Matrix.sum_apply, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    · simp [gate, Matrix.sum_apply, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,h]

theorem same_effect : ∑ z, (gate z)ᴴ * nominalEffect * gate z =
    ∑ z, (Zop z)ᴴ * nominalEffect * Zop z := by
  ext i j
  simp only [Matrix.sum_apply, gate,Zop, Matrix.diagonal_conjTranspose, Matrix.mul_diagonal,
    Matrix.diagonal_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  by_cases hi : i.2 = (0,0)
  · by_cases hj : j.2 = (0,0)
    · simp [seen,hi,hj]
    · simp [nominalEffect, Matrix.kroneckerMap_apply,basisState,Density.pure,
        Matrix.vecMulVec_apply,hj]
  · simp [nominalEffect, Matrix.kroneckerMap_apply,basisState,Density.pure,
      Matrix.vecMulVec_apply,hi]

variable {R : Type} [Fintype R] [DecidableEq R]
def fullYes := (Finset.univ : Finset Pair) ×ˢ completedRecords

theorem same :
    selected ((both.withReference R).comp (test R)) fullYes =
      selected ((prior R).comp (test R)) yes := by
  have he : selected ((both.withReference R).comp (test R)) fullYes =
      ∑ z, ((both.withReference R).op z ())ᴴ * selected (test R) completedRecords *
        (both.withReference R).op z () := by
    simp only [selected, fullYes, Finset.sum_product, Fintype.sum_prod_type, Fintype.sum_unique,
      Instrument.comp,Matrix.conjTranspose_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]
  rw [he, test_effect,serial_effect]
  simp only [Instrument.withReference, both, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  ext i j
  simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, ← Finset.mul_sum]
  rw [← Matrix.sum_apply,same_effect,pinch]
  rcases i with ⟨r,p⟩
  rcases j with ⟨s,q⟩
  by_cases hr : r = s <;> simp [Matrix.one_apply, Matrix.diagonal_apply, hr]

theorem ideal_full (ρ : Density (Port R)) :
    mass fullYes (blocks ((both.withReference R).comp (test R)) ρ) ≤ 1/2 := by
  have h := ideal ρ
  unfold blocks at h ⊢
  rw [event_mass] at h ⊢
  rw [same]
  exact h

variable {K L : Type} [Fintype K] [Fintype L]

theorem after_full (Z : Instrument (Port R) (Port R) Pair K) (ρ : Density (Port R)) :
    mass fullYes (blocks (Z.comp (test R)) ρ) =
      ∑ z, (selected (test R) completedRecords * blocks Z ρ z).trace.re := by
  simp only [mass, fullYes, Finset.sum_product, blocks, Instrument.comp_branch]
  exact Finset.sum_congr rfl fun z _ => event_mass (test R) completedRecords _

/-- Z is the actual prior read, B is the actual test following it.
The two inputs to the Bell comparison are identical and include both
physical prior records, in particular on failed filters. -/
theorem serial_full (ρ : Density (Port R)) (Z : Instrument (Port R) (Port R) Pair K)
    (B : Instrument (Port R) (Port R) Fine L) :
    let εZ := halfDistance (blocks Z ρ) (blocks (both.withReference R) ρ)
    let εB := halfDistance (blocks (Z.comp B) ρ) (blocks (Z.comp (test R)) ρ)
    mass fullYes (blocks (Z.comp B) ρ) ≤ 1/2 + εZ + εB := by
  have hb := (abs_le.mp (mass_stability fullYes (blocks (Z.comp B) ρ)
    (blocks (Z.comp (test R)) ρ) ((normalized _ _).trans (normalized _ _).symm))).2
  have hz : |mass fullYes (blocks (Z.comp (test R)) ρ) -
      mass fullYes (blocks ((both.withReference R).comp (test R)) ρ)| ≤
        halfDistance (blocks Z ρ) (blocks (both.withReference R) ρ) := by
    rw [after_full, after_full]
    have h := terminal_cq_effect_expectation_bound (fun _ => selected (test R) completedRecords)
      (blocks Z ρ) (blocks (both.withReference R) ρ) (fun _ => (selected_effect _ _).1)
      (fun _ => (selected_effect _ _).2) ((normalized _ _).trans (normalized _ _).symm)
    simpa only [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re, Finset.sum_sub_distrib,
      halfDistance] using h
  dsimp only
  linarith [(abs_le.mp hz).2, ideal_full ρ]

#print axioms both
#print axioms same_effect
#print axioms same
#print axioms ideal_full
#print axioms after_full
#print axioms serial_full
end SixBirdsBH.Closure.Smoothness.RegisteredBothRecords
