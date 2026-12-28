import SixBirdsBH.Access.Quantum.FlaggedPortBound
import SixBirdsBH.Access.Quantum.SharedBCompatibility

/-! Literal original-port extraction for the fixed-source flagged optimum.
No inequality is reproved: positive diagonal blocks, actual AB port cells,
and the SAME-B BC objective are returned to original_blocks_bound. -/
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
open scoped BigOperators Matrix Kronecker ComplexOrder

namespace SixBirdsBH.P3FlaggedPortCompatibility
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
  SixBirdsBH.Access SixBirdsBH.Instruments SixBirdsBH.Decoding
open SixBirdsBH.Exploration.PartnerHistory
open SixBirdsBH.P3SharedBCompatibility
open SixBirdsBH.P3FlaggedPortOptimum SixBirdsBH.P3FlaggedPortBound

/-- Literal ((A,B),C) coordinates at a fixed original flag. -/
def flagIndex (b : Bool) : ABC → SharedOutput :=
  fun x => ((b,x.1.1),(x.1.2,x.2))

/-- Unnormalized diagonal flag block of the actual SharedOutput state. -/
def flagBlock (omega : Density SharedOutput) (b : Bool) : CMatrix ABC ABC :=
  omega.matrix.submatrix (flagIndex b) (flagIndex b)

theorem flagBlock_positive (omega : Density SharedOutput) (b : Bool) :
    (flagBlock omega b).PosSemidef :=
  omega.positive.submatrix (flagIndex b)

/-- Trace-C block extraction is exactly the original cqABPort entry. -/
theorem abBlock_flagBlock_entry (omega : Density SharedOutput) (b : Bool)
    (x y : Qubit × Qubit) :
    abBlock (flagBlock omega b) x y=(cqABPort omega).matrix (b,x) (b,y) := rfl

/-- Same accepted bare Lüders branch calculation, uniformly in the flag.
Only I4/4 and projectivity enter; this does not reconstruct source matrices. -/
theorem bare_branch_scaled (b : Bool) :
    SixBirdsBH.P3OriginalLudersG0History.bare.branch b
      (maximallyMixed (Qubit × Qubit)).matrix=
        (1/4 : ℂ) • binaryBellPOVM.effect b := by
  have hm : (maximallyMixed (Qubit × Qubit)).matrix=
      (1/4 : ℂ) • (1 : CMatrix (Qubit × Qubit) (Qubit × Qubit)) := by
    ext x y
    by_cases h : x=y
    · subst y
      norm_num [maximallyMixed,Matrix.diagonal_apply,Matrix.one_apply,
        Matrix.smul_apply,Qubit]
    · norm_num [maximallyMixed,Matrix.diagonal_apply,Matrix.one_apply,
        Matrix.smul_apply,h,Qubit]
  rw [SixBirdsBH.P3OriginalLudersG0History.bare,luders_branch,hm]
  simp only [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,binary_bell_projective]

/-- Diagonal blocks of the ORIGINAL recorded AB port, including the NO block. -/
theorem bareCQAB_flag_entry (b : Bool) (x y : Qubit × Qubit) :
    bareCQAB.matrix (b,x) (b,y)=
      ((1/4 : ℂ) • binaryBellPOVM.effect b) x y := by
  unfold bareCQAB
  rw [Instrument.recorded_entry,if_pos rfl,bare_branch_scaled]

theorem original_flag_abBlock (omega : Density SharedOutput)
    (hport : cqABPort omega=bareCQAB) (b : Bool) :
    abBlock (flagBlock omega b)=(1/4 : ℂ) • binaryBellPOVM.effect b := by
  ext x y
  rw [abBlock_flagBlock_entry,hport,bareCQAB_flag_entry]

theorem original_yes_abBlock (omega : Density SharedOutput)
    (hport : cqABPort omega=bareCQAB) :
    abBlock (flagBlock omega true)=(1/4 : ℂ) • (bellDensity Qubit).matrix := by
  simpa only [binary_bell_true_effect] using original_flag_abBlock omega hport true

theorem original_no_abBlock (omega : Density SharedOutput)
    (hport : cqABPort omega=bareCQAB) :
    abBlock (flagBlock omega false)=(1/4 : ℂ) •
      ((1 : CMatrix (Qubit × Qubit) (Qubit × Qubit))-(bellDensity Qubit).matrix) := by
  have h := original_flag_abBlock omega hport false
  change abBlock (flagBlock omega false)=(1/4 : ℂ) •
    ((1 : CMatrix (Qubit × Qubit) (Qubit × Qubit))-bellPOVM.effect (0,0)) at h
  simpa only [bell_zero_effect] using h

/-- Literal finite trace equality, with the SAME named B in both ports.
Flag off-diagonals disappear only under the actual partial trace, not by an
extra dephasing or a classical-source assumption. -/
theorem bc_objective_trace (d : Bool) (omega : Density SharedOutput) :
    Matrix.trace ((phaseBell d).matrix*(bcPort omega).matrix)=
      Matrix.trace (R d*(flagBlock omega true+flagBlock omega false)) := by
  cases d <;>
    norm_num [bcPort,Density.reindex,Density.marginalRight,partialTraceRight,
      R,flagBlock,flagIndex,Matrix.submatrix_apply,Matrix.trace,Matrix.diag,
      Matrix.mul_apply,Matrix.add_apply,Matrix.one_apply,phase_bell_entry,
      Fintype.sum_prod_type,Fintype.sum_bool,Fin.sum_univ_succ,Qubit] <;> ring

/-- Direct original SharedOutput/cqABPort/bcPort consumer of the new bound. -/
theorem original_port_bound (d : Bool) (omega : Density SharedOutput)
    (hport : cqABPort omega=bareCQAB) :
    (Matrix.trace ((phaseBell d).matrix*(bcPort omega).matrix)).re≤5/8 := by
  rw [bc_objective_trace]
  exact original_blocks_bound d (flagBlock omega true) (flagBlock omega false)
    (flagBlock_positive omega true) (flagBlock_positive omega false)
    (original_yes_abBlock omega hport) (original_no_abBlock omega hport)

/-- The actual original source's isolated flagged infaller port is the same
bareCQAB, for BOTH d. No phase, formation or source input is supplied freely. -/
theorem original_source_port_bound (d : Bool) (omega : Density SharedOutput)
    (hport : cqABPort omega=SixBirdsBH.P3OriginalLudersG0History.bare.recorded.apply
      (preparedPhysical d).marginalRight) :
    (Matrix.trace ((phaseBell d).matrix*(bcPort omega).matrix)).re≤5/8 := by
  apply original_port_bound d omega
  rw [SixBirdsBH.P3OriginalCoherentPartner.actual_bare_AB_record d] at hport
  exact hport

/-- Actual original cut2 density transport; the chart is physicalChart. -/
theorem original_cut2_port_bound (d : Bool) (omega : Density SharedOutput)
    (hport : cqABPort omega=SixBirdsBH.P3OriginalLudersG0History.bare.recorded.apply
      ((((originalFull d 2).marginalRight).reindex physicalChart).marginalRight)) :
    (Matrix.trace ((phaseBell d).matrix*(bcPort omega).matrix)).re≤5/8 := by
  apply original_source_port_bound d omega
  simpa only [original_physical_return d 2 (by decide)] using hport

/-- Every complete joint output channel inherits the original-port bound. -/
theorem original_channel_port_bound {I K : Type*}
    [Fintype I] [DecidableEq I] [Fintype K]
    (d : Bool) (M : KrausFamily I SharedOutput K) (rho : Density I)
    (hport : cqABPort (M.apply rho)=bareCQAB) :
    (Matrix.trace ((phaseBell d).matrix*(bcPort (M.apply rho)).matrix)).re≤5/8 :=
  original_port_bound d (M.apply rho) hport

/-- ONE fixed channel on the original physical source family; no d-dependent
choice of quantum operations or target phase correction is admitted. -/
theorem uniform_original_source_channel_bound {K : Type*} [Fintype K]
    (M : KrausFamily Quad SharedOutput K)
    (hport : ∀ d : Bool,cqABPort (M.apply (preparedPhysical d))=bareCQAB) :
    ∀ d : Bool,
      (Matrix.trace ((phaseBell d).matrix*
        (bcPort (M.apply (preparedPhysical d))).matrix)).re≤5/8 := by
  intro d
  exact original_channel_port_bound d M (preparedPhysical d) (hport d)

#print axioms flagBlock_positive
#print axioms abBlock_flagBlock_entry
#print axioms bare_branch_scaled
#print axioms bareCQAB_flag_entry
#print axioms original_flag_abBlock
#print axioms original_yes_abBlock
#print axioms original_no_abBlock
#print axioms bc_objective_trace
#print axioms original_port_bound
#print axioms original_source_port_bound
#print axioms original_cut2_port_bound
#print axioms original_channel_port_bound
#print axioms uniform_original_source_channel_bound

end SixBirdsBH.P3FlaggedPortCompatibility
