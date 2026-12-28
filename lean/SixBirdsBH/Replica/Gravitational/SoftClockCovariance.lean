import SixBirdsBH.Replica.Gravitational.SoftClockNormal
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Analysis.CStarAlgebra.Matrix

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.SoftClock
open Matrix Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Matrix BigOperators Matrix.Norms.L2Operator
set_option maxHeartbeats 1500000

open MatrixOrder
variable {I : Type*} [Fintype I] [DecidableEq I]

def factor (M : Matrix I I ℝ) := CFC.sqrt M

theorem factor_cov {M : Matrix I I ℝ} (hM : M.PosSemidef) (i j : I) :
    ∑ k, factor M i k * factor M j k = M i j := by
  have he : (factor M)ᴴ = factor M := (CFC.sqrt_nonneg M).posSemidef.isHermitian
  have hh : factor M * (factor M)ᴴ = M := by
    rw [he]; exact CFC.sqrt_mul_sqrt_self M hM.nonneg
  exact (by simpa only [Matrix.mul_apply,Matrix.conjTranspose_apply,star_trivial] using
    congrArg (fun A : Matrix I I ℝ => A i j) hh)

omit [DecidableEq I] in
theorem cone_closed : IsClosed {A : Matrix I I ℝ | 0 ≤ A} := by
  simp only [Matrix.nonneg_iff_posSemidef,Matrix.posSemidef_iff_dotProduct_mulVec,
    setOf_and,setOf_forall]
  refine IsClosed.inter (isClosed_eq (continuous_id.matrix_conjTranspose)
    continuous_id) (isClosed_iInter fun x => ?_)
  apply isClosed_le continuous_const
  simp only [Matrix.mulVec,dotProduct]
  exact continuous_finset_sum _ (fun i _ => continuous_const.mul (continuous_finset_sum _
    (fun j _ => (continuous_id.matrix_elem i j).mul continuous_const)))

/-- Squaring is a continuous injection on the closed positive cone.
Its measurable inverse includes singular points. -/
theorem factor_meas {W : Type*} [MeasurableSpace W] (M : W → Matrix I I ℝ)
    (hM : ∀ w, (M w).PosSemidef) (hm : ∀ i j, Measurable fun w => M w i j) (i j : I) :
    Measurable fun w => factor (M w) i j := by
  letI : MeasurableSpace (Matrix I I ℝ) := borel (Matrix I I ℝ)
  letI : BorelSpace (Matrix I I ℝ) := ⟨rfl⟩
  let S := {A : Matrix I I ℝ | 0 ≤ A}
  letI : PolishSpace S := (cone_closed (I := I)).polishSpace
  let sqr : S → Matrix I I ℝ := fun A => A.val * A.val
  have hc : Continuous sqr := continuous_subtype_val.mul continuous_subtype_val
  have hinj : Function.Injective sqr := by
    intro A B he
    have hh := congrArg factor he
    simp only [factor,sqr,CFC.sqrt_mul_self A.val A.property,
      CFC.sqrt_mul_self B.val B.property] at hh
    exact Subtype.ext hh
  let g : W → S := fun w => ⟨factor (M w),CFC.sqrt_nonneg (M w)⟩
  have hg : Measurable g := by
    apply (hc.measurableEmbedding hinj).measurable_comp_iff.mp
    have he : sqr ∘ g = M := funext fun w => CFC.sqrt_mul_sqrt_self _ (hM w).nonneg
    rw [he]
    let mk : (I → I → ℝ) → Matrix I I ℝ := fun A => A
    have hmk : Continuous mk := continuous_matrix (fun i j =>
      (continuous_apply j).comp (continuous_apply i))
    exact hmk.measurable.comp
      (measurable_pi_lambda _ fun i => measurable_pi_lambda _ (hm i))
  exact (continuous_subtype_val.matrix_elem i j).measurable.comp hg

#print axioms factor_cov
#print axioms cone_closed
#print axioms factor_meas
end SixBirdsBH.Replica.Gravitational.SoftClock
