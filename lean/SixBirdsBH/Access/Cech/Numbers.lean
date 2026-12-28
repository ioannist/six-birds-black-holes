import SixBirdsBH.Access.Cech.Comparison

/-! Fixed number observables, deterministic Bell comparison values, and
the positive outcome anchor that supplies the signed affine edge datum.
The unconditional AR mean is separately proved zero. -/
noncomputable section
set_option maxHeartbeats 1000000
open scoped BigOperators Matrix Kronecker
namespace SixBirdsBH.Access.CechComparison
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Access
open SixBirdsBH.Access.CechLinearGluing SixBirdsBH.Access.CechSupport

def numberA : TMatrix := yEffect true ⊗ₖ ((1 : QMatrix) ⊗ₖ (1 : QMatrix))
def numberB : TMatrix := (1 : QMatrix) ⊗ₖ (yEffect true ⊗ₖ (1 : QMatrix))
def numberR : TMatrix := (1 : QMatrix) ⊗ₖ ((1 : QMatrix) ⊗ₖ yEffect true)
def comparisonAB : TMatrix := numberA+numberB
def comparisonBR : TMatrix := numberB+numberR
def comparisonAR : TMatrix := numberA-numberR

/-- The comparison grammar is fixed independently of any desired obstruction. -/
theorem universal_comparison_identity : comparisonAB-comparisonBR-comparisonAR=0 := by
  unfold comparisonAB comparisonBR comparisonAR
  abel

def pairNumberSum : PMatrix :=
  yEffect true ⊗ₖ (1 : QMatrix)+(1 : QMatrix) ⊗ₖ yEffect true
def pairNumberDifference : PMatrix :=
  yEffect true ⊗ₖ (1 : QMatrix)-(1 : QMatrix) ⊗ₖ yEffect true

theorem actual_bell_sum_eigenvalue :
    pairNumberSum*(bellDensity Qubit).matrix=(bellDensity Qubit).matrix := by
  ext ⟨a,b⟩ ⟨c,d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [pairNumberSum,yEffect,Matrix.mul_apply,Matrix.kronecker_apply,
      Matrix.one_apply,Fintype.sum_prod_type,Fin.sum_univ_succ,bell_density_entry,Qubit] <;> ring

theorem actual_bell_sum_expectation :
    Matrix.trace (pairNumberSum*(bellDensity Qubit).matrix)=1 := by
  rw [actual_bell_sum_eigenvalue]
  exact (bellDensity Qubit).trace_one

/-- A positive Bell measurement outcome has the actual rational comparison
value 1. This earns the two datum entries from source support, not a fit. -/
theorem positive_bell_comparison_value (a b : Bool)
    (hm : 0<pairYMass (bellDensity Qubit).matrix a b) : bit a+bit b=1 := by
  apply bit_anti_sum
  intro he
  rw [actual_bell_Y_mass,if_pos he] at hm
  norm_num at hm

theorem actual_anchor_positive_and_contrast :
    0<pairYMass (maximallyMixed (Qubit × Qubit)).matrix false true ∧
    bit false-bit true=-1 := by
  rw [actual_independent_Y_mass]
  norm_num [bit]

/-- The unconditional independent pair has mean contrast zero. The nonzero
class uses its positive AR01 event, never this unconditional mean. -/
theorem actual_unconditional_AR_mean :
    Matrix.trace (pairNumberDifference*(maximallyMixed (Qubit × Qubit)).matrix)=0 := by
  norm_num [pairNumberDifference,yEffect,maximallyMixed,Matrix.trace,Matrix.diag,
    Matrix.mul_apply,Matrix.kronecker_apply,Matrix.one_apply,Matrix.diagonal_apply,
    Fintype.sum_prod_type,Fin.sum_univ_succ,Qubit]

theorem unconditional_datum_exact :
    delta (1/2,1/2,1/2)=(1,1,0) := by norm_num [delta]

theorem physical_datum_from_fixed_readings (a b c d : Bool)
    (hAB : 0<pairYMass (bellDensity Qubit).matrix a b)
    (hBR : 0<pairYMass (bellDensity Qubit).matrix c d) :
    (bit a+bit b,bit c+bit d,bit false-bit true)=physicalDatum := by
  rw [positive_bell_comparison_value a b hAB,positive_bell_comparison_value c d hBR]
  norm_num [physicalDatum,bit]

end SixBirdsBH.Access.CechComparison
