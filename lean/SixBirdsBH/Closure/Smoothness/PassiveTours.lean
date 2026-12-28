import SixBirdsBH.Closure.Smoothness.ExecutedFaces
import SixBirdsBH.Closure.Smoothness.OccupiedTours

/-! No pulse is addressed to the other orbitals. Their counterfactual
free phase still runs for the true proper duration. Protect the arrival
record by *generator* commutation, including imperfect physical areas. -/
noncomputable section
open scoped Matrix Kronecker Matrix.Norms.L2Operator
namespace SixBirdsBH.Closure.Smoothness.Executed
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Instruments
open CompleteSuffix CalibratedCommands JointWordErrors NormalRecordPrices ReadoutReplacements
  CalibratedPulses CompletedFlaggedBell GroupedBellRecords WholeRadiationChart
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1700000

variable {I J R G C O K L : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype R] [DecidableEq R] [Fintype G] [DecidableEq G] [Fintype C]
    [Fintype O] [DecidableEq O] [Fintype K] [Fintype L]
open PeriodMatchedSelector LaboratoryFrame

/-- Twice a free energy in units of χ. A zero entry on an active
summand makes the passive price simultaneous with that action. -/
def energyRow (v : I → ℤ) : CMatrix I I := Matrix.diagonal fun i => (v i : ℂ)

omit [Fintype I] in
theorem realRow (v : I → ℤ) : (energyRow v).IsHermitian := by
  rw [Matrix.IsHermitian,energyRow,Matrix.diagonal_conjTranspose]
  simp

theorem periodicRow (v : I → ℤ) {q : ℕ} (hq : 4 ∣ q) :
    SpectralContact.run (energyRow v) 0 (time q) = 1 := by
  letI : NormedAlgebra ℚ (CMatrix I I) := NormedAlgebra.restrictScalars ℚ ℂ _
  rw [SpectralContact.run,Complex.ofReal_zero,zero_smul,zero_add,energyRow,
    ← Matrix.diagonal_smul,Matrix.exp_diagonal,← Matrix.diagonal_one]
  congr 1
  funext i
  rw [Pi.coe_exp,Pi.smul_apply,smul_eq_mul,← Complex.exp_eq_exp_ℂ]
  have h := free q hq (v i)
  unfold CalibratedPulses.phase at h
  push_cast at h
  rw [← h]
  congr 1
  ring

theorem passive (p : Accuracy) {χ : ℝ} (hχ : 0 < χ) (v : I → ℤ) {q : ℕ} (hq : 4 ∣ q) :
    ∃ η : ℝ, 0 < η ∧ ∀ t, |t-duration χ q| ≤ η →
    Issued p (SpectralContact.run (energyRow v) 0 (signed χ t)) 1 := by
  let r := radius p _ (realRow v) (time q)
  have hr : 0 < r := open_area p _ _ _
  refine ⟨r/(χ/2),by positivity,fun t h => ?_⟩
  have ha : |signed χ t-time q| ≤ r := by
    rw [← nominal hχ, signed, signed, ← mul_sub, abs_mul, abs_neg,
      abs_of_pos (by positivity : 0 < χ/2), mul_comm]
    exact (le_div_iff₀ (by positivity : 0 < χ/2)).mp h
  have g : Issued p _ _ := .spin _ (realRow v) _ _ ha
  rw [periodicRow v hq] at g
  exact g

/- Intersect the open guard with the actual laboratory tolerance,
simultaneously for all the finite inactive frames at both wings. -/
omit [DecidableEq I] in
theorem tighter (δ : I → ℝ) (hd : ∀ i, 0 < δ i) (x : ℝ) (hx : 0 < x) :
    ∃ η, 0 < η ∧ η ≤ x ∧ ∀ i, η ≤ δ i := by
  obtain ⟨η,hη,hx',_,ha⟩ := simultaneous δ hd 0 hx
  simp only [share,Nat.cast_zero,zero_add,div_one] at hx' ha
  exact ⟨η,hη,hx',fun i => (ha i).le⟩

/-- In a basis with the measured bit made explicit, even a
displaced controlled contact commutes with the arrival projections. -/
def latch (s : I → Bool) (a : Bool) : CMatrix I I :=
  Matrix.diagonal fun i => if s i = a then 1 else 0

theorem noRewrite (s : I → Bool) (a : Bool) (A : CMatrix I I)
    (h : ∀ i j, s i ≠ s j → A i j = 0) (t : ℝ) :
    Commute (latch s a) (SpectralContact.run A 0 t) := by
  letI : NormedAlgebra ℚ (CMatrix I I) := NormedAlgebra.restrictScalars ℚ ℂ _
  have g : Commute (latch s a) A := by
    change latch s a * A = A * latch s a
    ext i j
    rw [latch,Matrix.diagonal_mul,Matrix.mul_diagonal]
    by_cases hj : s i = s j
    · rw [hj,mul_comm]
    · rw [h i j hj,mul_zero,zero_mul]
  rw [SpectralContact.run,Complex.ofReal_zero,zero_smul,zero_add]
  exact (g.smul_right _).exp_right

theorem stableRead (P U : CMatrix I I) (h : Commute P U)
    (hu : U ∈ Matrix.unitaryGroup I ℂ) (ρ : CMatrix I I) :
    (P * (U * ρ * Uᴴ)).trace = (P * ρ).trace := by
  have hh : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hu
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,h.eq,Matrix.mul_assoc U P,
    Matrix.trace_mul_cycle,← Matrix.mul_assoc,hh,Matrix.one_mul]

#print axioms realRow
#print axioms periodicRow
#print axioms passive
#print axioms tighter
#print axioms noRewrite
#print axioms stableRead
end SixBirdsBH.Closure.Smoothness.Executed
