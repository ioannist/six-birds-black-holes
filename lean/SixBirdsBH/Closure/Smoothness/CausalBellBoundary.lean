import SixBirdsBH.Access.BellRecords

/-! A physical applicability obstruction for the ORIGINAL binary Bell
Luders instrument, keeping the second quantum factor exterior and available.
This checks actual density inputs and their nonselective quantum outputs.
It does not challenge the accepted finite instrument, replace it by a fine
Bell instrument, or prove a spacetime no-signaling premise from linear algebra.
-/
noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder

namespace SixBirdsBH.Closure.Smoothness.CausalBellBoundary

open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
open SixBirdsBH.Access SixBirdsBH.Instruments

def input (a : Qubit) : Density (Qubit × Qubit) := basisState (a, 0)

/-- The original binary Bell Luders channel, with only its classical
outcome forgotten. Its AB quantum output is retained exactly. -/
def binaryChannel (X : CMatrix (Qubit × Qubit) (Qubit × Qubit)) :
    CMatrix (Qubit × Qubit) (Qubit × Qubit) :=
  ∑ b : Bool, (luders binaryBellPOVM binary_bell_projective).branch b X

/-- Trace the FIRST factor A; retain the exterior quantum factor B. -/
def outside (X : CMatrix (Qubit × Qubit) (Qubit × Qubit)) :
    CMatrix Qubit Qubit := fun b c => ∑ a : Qubit, X (a, b) (a, c)

theorem binary_channel_return (X : CMatrix (Qubit × Qubit) (Qubit × Qubit)) :
    binaryChannel X = (bellDensity Qubit).matrix * X * (bellDensity Qubit).matrix +
      (1 - (bellDensity Qubit).matrix) * X * (1 - (bellDensity Qubit).matrix) := by
  simp [binaryChannel, Fintype.sum_bool, luders_branch, binaryBellPOVM,
    bell_zero_effect, add_comm]

/-- Both legal local preparations have exactly the SAME input on B. -/
theorem input_outside (a : Qubit) :
    outside (input a).matrix = (basisState (0 : Qubit)).matrix := by
  ext b c
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    norm_num [outside, input, basisState, Density.pure, Matrix.vecMulVec,
      Fin.sum_univ_succ, Qubit]

/-- Interior preparation 0 makes the retained exterior qubit maximally mixed. -/
theorem zero_output :
    outside (binaryChannel (input 0).matrix) = (1 / 2 : ℂ) • (1 : CMatrix Qubit Qubit) := by
  rw [binary_channel_return]
  ext b c
  fin_cases b <;> fin_cases c <;>
    norm_num [outside, input, basisState, Density.pure, Matrix.vecMulVec,
      Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
      Fintype.sum_prod_type, Fin.sum_univ_succ, bell_density_entry, Qubit]

/-- Interior preparation 1 leaves that SAME exterior input unchanged. -/
theorem one_output :
    outside (binaryChannel (input 1).matrix) = (basisState (0 : Qubit)).matrix := by
  rw [binary_channel_return]
  ext b c
  fin_cases b <;> fin_cases c <;>
    norm_num [outside, input, basisState, Density.pure, Matrix.vecMulVec,
      Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply,
      Fintype.sum_prod_type, Fin.sum_univ_succ, bell_density_entry, Qubit]

/-- No function of the incoming exterior marginal can reproduce the outgoing
exterior marginal of this channel on all density states. In particular no
exterior-only quantum channel can do so. Applying this to a causal horizon
still requires the physical ownership/location/time identification. -/
theorem not_outside_marginal_factor :
    ¬ ∃ T : CMatrix Qubit Qubit → CMatrix Qubit Qubit,
      ∀ rho : Density (Qubit × Qubit), outside (binaryChannel rho.matrix) = T (outside rho.matrix) := by
  rintro ⟨T, hT⟩
  have h0 := hT (input 0)
  have h1 := hT (input 1)
  rw [zero_output, input_outside] at h0
  rw [one_output, input_outside] at h1
  have he := h0.trans h1.symm
  have hh := congrArg (fun X : CMatrix Qubit Qubit => X 1 1) he
  norm_num [Matrix.smul_apply, Matrix.one_apply, basisState, Density.pure,
    Matrix.vecMulVec] at hh

end SixBirdsBH.Closure.Smoothness.CausalBellBoundary

#print axioms SixBirdsBH.Closure.Smoothness.CausalBellBoundary.input
#print axioms SixBirdsBH.Closure.Smoothness.CausalBellBoundary.binaryChannel
#print axioms SixBirdsBH.Closure.Smoothness.CausalBellBoundary.outside
#print axioms SixBirdsBH.Closure.Smoothness.CausalBellBoundary.binary_channel_return
#print axioms SixBirdsBH.Closure.Smoothness.CausalBellBoundary.input_outside
#print axioms SixBirdsBH.Closure.Smoothness.CausalBellBoundary.zero_output
#print axioms SixBirdsBH.Closure.Smoothness.CausalBellBoundary.one_output
#print axioms SixBirdsBH.Closure.Smoothness.CausalBellBoundary.not_outside_marginal_factor
