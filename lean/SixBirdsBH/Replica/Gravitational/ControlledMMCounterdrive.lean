import SixBirdsBH.Replica.Gravitational.ControlledMMBlocks

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.ControlledMM
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Access
open SixBirdsBH.Limits.NativeWordSource SixBirdsBH.Limits.NativeMomentNorms
open SixBirdsBH.Closure.NativeEvolution
open scoped Matrix Matrix.Norms.L2Operator Kronecker Topology
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1500000
variable {I L : Type} [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]

open NormedSpace
def quarter (κ : ℝ) := Real.pi / (2*κ)

def propagator (X Y : CMatrix L I) (H : CMatrix L L) (κ : ℝ) :=
  exp ((-Complex.I * quarter κ) • (H + drive X Y H κ))

namespace Pair
variable {X Y : CMatrix L I} (f : Pair X Y)
include f

/-- On the full two-mode chart and any larger finite chart. All
matrix elements of H cancel on both active columns, including leakage. -/
theorem transfer (H : CMatrix L L) {κ : ℝ} (hκ : 0 < κ) :
    propagator X Y H κ * X = Y := by
  let G := (-Complex.I/(κ:ℂ)) • (H + drive X Y H κ)
  have he : (-Complex.I/(κ:ℂ))*(Complex.I*κ) = 1 := by
    have hc : (κ:ℂ) ≠ 0 := by exact_mod_cast hκ.ne'
    rw [div_mul_eq_mul_div,← mul_assoc,neg_mul,Complex.I_mul_I,neg_neg,one_mul,div_self hc]
  have hx : G*X = Y := by
    unfold G
    rw [Matrix.smul_mul,(f.both H κ).1,smul_smul,he,one_smul]
  have hy : G*Y = -X := by
    dsimp [G]
    rw [Matrix.smul_mul,(f.both H κ).2,smul_smul,mul_neg,he,neg_one_smul]
  have h := turn hx hy
  unfold G at h
  rw [smul_smul] at h
  have hc : -Complex.I * quarter κ = (Real.pi:ℂ)/2 * (-Complex.I/κ) := by
    simp only [quarter,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_ofNat]
    ring
  unfold propagator
  rw [hc]
  exact h

omit [DecidableEq L] in
theorem programmed {U : CMatrix I I} (hu : Uᴴ * U = 1) : Pair X (Y*U) := by
  refine ⟨f.left,?_,?_⟩
  · rw [Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Yᴴ,f.right,
      Matrix.one_mul,hu]
  · rw [← Matrix.mul_assoc,f.sep,Matrix.zero_mul]

omit f [Fintype L] [DecidableEq L] in theorem same_support {U : CMatrix I I} (hu : Uᴴ * U = 1) :
    P X (Y * U) = P X Y := by
  unfold P
  rw [Matrix.conjTranspose_mul,Matrix.mul_assoc Y U,← Matrix.mul_assoc U,
    mul_eq_one_comm.mp hu,Matrix.one_mul]

theorem program {U : CMatrix I I} (hu : Uᴴ * U = 1) (H : CMatrix L L)
    {κ : ℝ} (hκ : 0 < κ) :
    propagator X (Y*U) H κ * X = Y*U :=
  (f.programmed hu).transfer H hκ
end Pair

#print axioms quarter
#print axioms propagator
#print axioms Pair.transfer
#print axioms Pair.programmed
#print axioms Pair.same_support
#print axioms Pair.program
end SixBirdsBH.Replica.Gravitational.ControlledMM
