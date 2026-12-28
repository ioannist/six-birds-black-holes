import SixBirdsBH.Access.JointSource

noncomputable section
set_option maxHeartbeats 2000000
open scoped BigOperators Matrix Kronecker
namespace SixBirdsBH.Access
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery

theorem joint_density_entry (d : Bool) (a b c e f g : Qubit) :
    (jointDensity d).matrix (a,b,c) (e,f,g)=(1/8 : ℂ)*∑ m : Fin 8,
      jointWeight d m * phase (jointOutputPauli m).phaseIndex *
        qubitPauli ((jointOutputPauli m).x 0) ((jointOutputPauli m).z 0) a e *
        qubitPauli ((jointOutputPauli m).x 1) ((jointOutputPauli m).z 1) b f *
        qubitPauli ((jointOutputPauli m).x 2) ((jointOutputPauli m).z 2) c g := by
  rw [joint_density_expansion]
  simp [relocate,Matrix.smul_apply,Matrix.sum_apply,Pauli.matrix,FiniteTensor.matrix_apply,
    jointBasis,Fin.prod_univ_succ,mul_assoc,Finset.mul_sum]

theorem joint_exterior_matrix (d : Bool) :
    (exteriorView (jointDensity d)).matrix=(1/4 : ℂ) •
      ((1 : CMatrix (Qubit × Qubit) _) + (if d then (-1 : ℂ) else 1) • (yMatrix ⊗ₖ yMatrix)) := by
  ext ⟨b,c⟩ ⟨f,g⟩
  cases d <;> fin_cases b <;> fin_cases c <;> fin_cases f <;> fin_cases g <;>
    norm_num [exteriorView,Density.reindex,Density.marginalRight,partialTraceRight,joint_density_entry,
      jointWeight,jointMask,jointOutputPauli,jointBits,phase,qubitPauli,xMatrix,zMatrix,yMatrix,
      Matrix.mul_apply,Matrix.one_apply,Matrix.kronecker_apply,Fin.sum_univ_succ,Qubit,Complex.I_sq,
      Matrix.vecHead,Matrix.vecTail]

theorem joint_infall_pair_matrix (d : Bool) :
    (infallView (jointDensity d)).matrix=(1/4 : ℂ) •
      ((1 : CMatrix (Qubit × Qubit) _) - yMatrix ⊗ₖ yMatrix) := by
  ext ⟨a,b⟩ ⟨e,f⟩
  cases d <;> fin_cases a <;> fin_cases b <;> fin_cases e <;> fin_cases f <;>
    norm_num [infallView,referenceAccess,Density.reindex,Density.marginalRight,partialTraceRight,joint_density_entry,
      jointWeight,jointMask,jointOutputPauli,jointBits,phase,qubitPauli,xMatrix,zMatrix,yMatrix,
      Matrix.mul_apply,Matrix.one_apply,Matrix.kronecker_apply,Fin.sum_univ_succ,Qubit,Complex.I_sq,
      Matrix.vecHead,Matrix.vecTail]

theorem joint_infall_pair_independent : infallView (jointDensity false)=infallView (jointDensity true) := by
  apply density_ext
  rw [joint_infall_pair_matrix,joint_infall_pair_matrix]

theorem joint_hole_maximally_mixed (d : Bool) :
    (jointDensity d).marginalRight=maximallyMixed Qubit := by
  apply density_ext
  ext a e
  cases d <;> fin_cases a <;> fin_cases e <;>
    norm_num [Density.marginalRight,partialTraceRight,joint_density_entry,
      jointWeight,jointMask,jointOutputPauli,jointBits,phase,qubitPauli,xMatrix,zMatrix,
      Matrix.mul_apply,Matrix.one_apply,Fin.sum_univ_succ,Fintype.sum_prod_type,Qubit,
      Complex.I_sq,maximallyMixed,Matrix.diagonal_apply,
      Matrix.vecHead,Matrix.vecTail]

end SixBirdsBH.Access
