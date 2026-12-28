import SixBirdsBH.Closure.Smoothness.TerminalBellReturn
import SixBirdsBH.Access.Quantum.SharedBCompatibility
import SixBirdsBH.Access.Quantum.OriginalCoherentPartner

/-! A source-restricted QUANTUM consumer for the causal fine Bell instrument.
On the original maximally mixed AB marginal its complete CQ/AB output is
the old binary output, so the accepted shared-B incompatibility applies.
This does not identify instruments on arbitrary inputs, retain arbitrary
Ref correlations, prove full-history equivalence, or supply a physical
exterior/interior source and emission clock.
-/
noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder

namespace SixBirdsBH.Closure.Smoothness.FineBellQuantumReturn
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
open SixBirdsBH.Access SixBirdsBH.Instruments
open SixBirdsBH.P3SharedBCompatibility

abbrev AB := Qubit × Qubit

def fineOp (b : Bool) (r : AB) : CMatrix AB AB :=
  if b then (if r = (0,0) then bellPOVM.effect r else 0)
  else (if r = (0,0) then 0 else bellPOVM.effect r)

private theorem fineOp_adjoint (b : Bool) (r : AB) :
    (fineOp b r)ᴴ = fineOp b r := by
  cases b <;> by_cases h : r = (0,0) <;>
    simp [fineOp, h, (bellPOVM.positive r).isHermitian.eq,
      (bellPOVM.positive (0,0)).isHermitian.eq]

private theorem fineOp_square (b : Bool) (r : AB) :
    fineOp b r * fineOp b r = fineOp b r := by
  cases b <;> by_cases h : r = (0,0) <;>
    simp [fineOp, h, bell_povm_projective]

private theorem fine_effect_return (b : Bool) :
    (∑ r : AB, fineOp b r) = binaryBellPOVM.effect b := by
  classical
  cases b
  · have hs : bellPOVM.effect (0,0) + (∑ r : AB, fineOp false r) = 1 := by
      calc
        _ = (∑ r : AB, if r = (0,0) then bellPOVM.effect r else 0) +
            (∑ r : AB, fineOp false r) := by simp
        _ = ∑ r : AB, bellPOVM.effect r := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro r _
          by_cases h : r = (0,0) <;> simp [fineOp, h]
        _ = 1 := bellPOVM.complete
    change (∑ r : AB, fineOp false r) = 1 - bellPOVM.effect (0,0)
    apply (eq_sub_iff_add_eq).mpr
    simpa only [add_comm] using hs
  · simp [fineOp, binaryBellPOVM]

/-- Coarse Bool record, fine Bell label hidden as a genuine Kraus index. -/
def fine : Instrument AB AB Bool AB where
  op := fineOp
  complete := by
    simp_rw [fineOp_adjoint, fineOp_square]
    simp_rw [fine_effect_return]
    exact binaryBellPOVM.complete

theorem branch_return (b : Bool) (X : CMatrix AB AB) :
    fine.branch b X = TerminalBellReturn.fineBranch b X := by
  classical
  have ht (r : AB) : fineOp b r * X * (fineOp b r)ᴴ =
      if b then (if r = (0,0) then bellPOVM.effect r * X * bellPOVM.effect r else 0)
      else (if r = (0,0) then 0 else bellPOVM.effect r * X * bellPOVM.effect r) := by
    cases b <;> by_cases h : r = (0,0) <;>
      simp [fineOp, h, (bellPOVM.positive r).isHermitian.eq,
        (bellPOVM.positive (0,0)).isHermitian.eq]
  change (∑ r, fineOp b r * X * (fineOp b r)ᴴ) = _
  simp_rw [ht]
  cases b <;> simp [TerminalBellReturn.fineBranch]

/-- A constructed instrument identity on scalar identity inputs. This is
the source property used below; it is not all-input instrument equality. -/
theorem scalar_branch (b : Bool) (a : ℂ) :
    fine.branch b (a • (1 : CMatrix AB AB)) = a • binaryBellPOVM.effect b := by
  change (∑ r, fineOp b r * (a • (1 : CMatrix AB AB)) * (fineOp b r)ᴴ) = _
  simp_rw [fineOp_adjoint]
  simp only [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, fineOp_square]
  rw [← Finset.smul_sum, fine_effect_return]

private theorem mixed_matrix : (maximallyMixed AB).matrix =
    (1/4 : ℂ) • (1 : CMatrix AB AB) := by
  ext ⟨a,b⟩ ⟨c,d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [maximallyMixed, Matrix.diagonal_apply, Matrix.one_apply,
      Matrix.smul_apply, Qubit, AB]

def fineCQAB : Density (Bool × AB) := fine.recorded.apply (maximallyMixed AB)

/-- Complete selective CQ/AB equality on the ORIGINAL marginal source.
An arbitrary reference correlated with AB is not retained by this statement. -/
theorem fine_source_eq_original : fineCQAB = bareCQAB := by
  apply density_ext
  ext ⟨b,i⟩ ⟨c,j⟩
  simp only [fineCQAB, bareCQAB, Instrument.recorded_entry]
  by_cases h : b = c
  · subst c
    simp only [if_pos rfl]
    rw [mixed_matrix, scalar_branch]
    simp only [SixBirdsBH.P3OriginalLudersG0History.bare, luders_branch,
      Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, binary_bell_projective]
  · simp [h]

/-- BOTH actual original inputs have this AB marginal at original cut2.
This returns a source-specific port, not arbitrary Ref/history branches. -/
theorem original_record_return (d : Bool) :
    fine.recorded.apply (SixBirdsBH.Exploration.PartnerHistory.preparedPhysical d).marginalRight = bareCQAB := by
  rw [SixBirdsBH.P3OriginalCoherentPartner.actual_AB_marginal]
  exact fine_source_eq_original

/-- The accepted shared-SAME-B obstruction transfers by its exact port
identity. No old monogamy, source or decoder proof is reconstructed. -/
theorem no_shared_fine_bell : ¬ SharedCompatible fineCQAB (bellDensity Qubit) := by
  rw [fine_source_eq_original]
  exact no_shared_bare_bell

theorem no_shared_fine_channel {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K]
    (M : KrausFamily I SharedOutput K) (rho : Density I) :
    ¬ (cqABPort (M.apply rho) = fineCQAB ∧ bcPort (M.apply rho) = bellDensity Qubit) := by
  intro h
  exact no_shared_fine_bell ⟨M.apply rho, h⟩

/-- Individually feasible child ports remain nonempty. This is not a
joint realization, a physical source identification, or a new gate bill. -/
theorem individual_fine_ports_extend :
    (∃ omega : Density SharedOutput, cqABPort omega = fineCQAB) ∧
      (∃ omega : Density SharedOutput, bcPort omega = bellDensity Qubit) := by
  rw [fine_source_eq_original]
  exact individual_ports_extend

end SixBirdsBH.Closure.Smoothness.FineBellQuantumReturn

#print axioms SixBirdsBH.Closure.Smoothness.FineBellQuantumReturn.fineOp
#print axioms SixBirdsBH.Closure.Smoothness.FineBellQuantumReturn.fine
#print axioms SixBirdsBH.Closure.Smoothness.FineBellQuantumReturn.fineCQAB
#print axioms SixBirdsBH.Closure.Smoothness.FineBellQuantumReturn.branch_return
#print axioms SixBirdsBH.Closure.Smoothness.FineBellQuantumReturn.scalar_branch
#print axioms SixBirdsBH.Closure.Smoothness.FineBellQuantumReturn.fine_source_eq_original
#print axioms SixBirdsBH.Closure.Smoothness.FineBellQuantumReturn.original_record_return
#print axioms SixBirdsBH.Closure.Smoothness.FineBellQuantumReturn.no_shared_fine_bell
#print axioms SixBirdsBH.Closure.Smoothness.FineBellQuantumReturn.no_shared_fine_channel
#print axioms SixBirdsBH.Closure.Smoothness.FineBellQuantumReturn.individual_fine_ports_extend
