import SixBirdsBH.Replica.Gravitational.FullLeadTone

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.FullLead
open SixBirdsQGGR SixBirdsBH.Replica.Scrambling Filter Set
open scoped Matrix Matrix.Norms.L2Operator Topology InnerProductSpace
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1300000
variable {Λ I R E G : Type} [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    {l : Filter Λ}

open MeasureTheory FourierTransform SchwartzMap
open scoped SchwartzMap Real ComplexConjugate ContDiff

abbrev Atom := Option Bool
abbrev System := CMatrix Atom Atom
local instance sysStar : CStarAlgebra System := {}

/-- The two counterrotating entries are retained. The common
ground is none, with both polarizations excited. -/
def flip (b : Bool) : System :=
  Matrix.of fun i j => if (i = none ∧ j = some b) ∨ (i = some b ∧ j = none) then 1 else 0

def selected (b : Bool) (i : Atom) : ℂ :=
  if i = none ∨ i = some b then 1 else 0

theorem flip_self (b : Bool) : star (flip b) = flip b := by
  ext i j
  change star (flip b j i) = flip b i j
  simp only [flip,Matrix.of_apply]
  split_ifs <;> simp_all <;> tauto

theorem flip_square (b : Bool) : flip b * flip b = Matrix.diagonal (selected b) := by
  ext i j
  fin_cases b <;> fin_cases i <;> fin_cases j <;>
    simp [Atom,Matrix.mul_apply,flip,selected]

theorem flip_bound (b : Bool) : ‖flip b‖ ≤ 1 := by
  have hh : ‖star (flip b) * flip b‖ ≤ 1 := by
    rw [flip_self,flip_square, Matrix.l2_opNorm_diagonal]
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro i
    unfold selected
    split <;> simp
  rw [CStarRing.norm_star_mul_self] at hh
  nlinarith [norm_nonneg (flip b)]

namespace Gap
variable (d : Gap)
def energy : Atom → ℝ
  | none => 0
  | some _ => d.val

def atomTime (t : ℝ) : System := Matrix.diagonal (fun i => phase t (d.energy i))

theorem atom_bound (t : ℝ) : ‖d.atomTime t‖ ≤ 1 := by
  rw [atomTime,Matrix.l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => (phase_norm ..).le

theorem atom_cont : Continuous d.atomTime := by
  unfold atomTime
  apply Continuous.matrix_diagonal
  exact continuous_pi fun i => by unfold phase; fun_prop

def testedAtom (S : System) (t : ℝ) : System :=
  ∑ b, flip b * S * d.atomTime t * flip b

theorem atom_test (S : System) (t : ℝ) : ‖d.testedAtom S t‖ ≤ 2 * ‖S‖ := by
  refine (norm_sum_le _ _).trans ?_
  have h (b : Bool) : ‖flip b * S * d.atomTime t * flip b‖ ≤ ‖S‖ :=
    (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) (flip_bound b)).trans
      ((norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) (d.atom_bound t)).trans
        ((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (flip_bound b))))))
  rw [Fintype.sum_bool,two_mul]
  exact add_le_add (h _) (h _)

theorem test_cont (S : System) : Continuous (d.testedAtom S) :=
  by
  unfold testedAtom
  simp_rw [Fintype.sum_bool]
  exact Continuous.add ((continuous_const.mul d.atom_cont).mul continuous_const)
    ((continuous_const.mul d.atom_cont).mul continuous_const)
end Gap

#print axioms Atom
#print axioms System
#print axioms flip
#print axioms selected
#print axioms flip_self
#print axioms flip_square
#print axioms flip_bound
#print axioms Gap.energy
#print axioms Gap.atomTime
#print axioms Gap.atom_bound
#print axioms Gap.atom_cont
#print axioms Gap.testedAtom
#print axioms Gap.atom_test
#print axioms Gap.test_cont
end SixBirdsBH.Replica.Gravitational.FullLead
