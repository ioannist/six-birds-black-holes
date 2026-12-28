import SixBirdsBH.Closure.Smoothness.NormalProgrammeStop

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.NormalProgramme
open scoped Matrix Kronecker Matrix.Norms.L2Operator InnerProductSpace
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Replica.Scrambling
open SixBirdsBH.Access SixBirdsBH.Recovery
open Filter
open scoped Topology
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1520000
variable {F R J : Type} [Fintype F] [DecidableEq F] [Fintype R] [DecidableEq R]
    [Fintype J] [DecidableEq J] {n m : ℕ} {d η τ t r : ℝ}
open SixBirdsBH.Instruments
open CompleteSuffix CalibratedCommands JointWordErrors NormalRecordPrices ReadoutReplacements
  CalibratedPulses CompletedFlaggedBell GroupedBellRecords FilteredPortSource MatchedPortReadouts
  InstalledReadouts
open SixBirdsBH.Closure.Approximate.SelectedEarlyEstimate
variable {C I O K : Type} [Fintype C] [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    [Fintype K] {N : ℕ}

open scoped ComplexOrder MatrixOrder
open AppendedHandler

theorem flag_order :
    (((bellDensity Qubit).matrix ⊗ₖ (1 : CMatrix Flags Flags))-nominalEffect).PosSemidef := by
  let ρ := basisState ((0,0):Flags)
  have he : ρ.matrix*ρ.matrix=ρ.matrix := (show HasPureKet ρ from ⟨_,rfl⟩).idempotent
  have hh : (1-ρ.matrix).PosSemidef := by
    have hu := Matrix.posSemidef_conjTranspose_mul_self (1-ρ.matrix)
    rw [Matrix.conjTranspose_sub,Matrix.conjTranspose_one,ρ.positive.isHermitian.eq,
      Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,Matrix.one_mul,he,sub_self,sub_zero] at hu
    exact hu
  convert Matrix.PosSemidef.kronecker (bellDensity Qubit).positive hh using 1
  ext i j
  simp [nominalEffect,Matrix.kroneckerMap_apply,mul_sub,ρ]

omit [DecidableEq I] in
theorem forget_flags (T : CMatrix I I) (ρ : Density (I × J)) :
    ((T ⊗ₖ (1 : CMatrix J J)) * ρ.matrix).trace =
      (T * ρ.marginalRight.matrix).trace := by
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.kroneckerMap_apply,
    Matrix.one_apply,Fintype.sum_prod_type, mul_ite,mul_one,mul_zero,ite_mul,zero_mul,
    Density.marginalRight,partialTraceRight,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  simp

/-- Domination holds on the actual stopped state with its flags.
There is no identification of the flag or the handler with a POVM
on the unflagged data alone. -/
theorem counted (σ : Density (Port R)) :
    mass completedRecords (blocks (test R) σ) ≤ bellOverlap (ports σ).marginalRight := by
  have he := positive_trace_pairing _ _ flag_order (ports σ).positive
  rw [Matrix.sub_mul, Matrix.trace_sub,Complex.sub_re,forget_flags] at he
  rw [marginal,history_mass,fine_nominal_effect]
  exact sub_nonneg.mp he

/-- The measured handler is an actual instrument. Both the bit
alone and the bit validated against the original data have a floor. -/
theorem read_event (σ : Density (Port R)) (M : Instrument (Port R) (Port R) Delivered K)
    (h : Runs N (blocks M σ) (appendIdeal (blocks (test R) σ))) (b : Bool) :
    let E := selected M (AppendedHandler.yes b)
    E.PosSemidef ∧ (1-E).PosSemidef ∧
    mass (AppendedHandler.yes b) (blocks M σ) = (E*σ.matrix).trace.re ∧
    |mass (AppendedHandler.yes b) (blocks M σ) - mass completedRecords (blocks (test R) σ)| ≤
      allowance := by
  have ht := mass_stability (AppendedHandler.yes b) (blocks M σ) (appendIdeal (blocks (test R) σ))
    ((normalized M σ).trans ((normalized_append _).trans (normalized _ _)).symm)
  rw [ideal_result] at ht
  exact ⟨(selected_effect _ _).1,(selected_effect _ _).2,event_mass _ _ _,ht.trans (charge h)⟩

#print axioms flag_order
#print axioms forget_flags
#print axioms counted
#print axioms read_event
end SixBirdsBH.Closure.Smoothness.NormalProgramme
