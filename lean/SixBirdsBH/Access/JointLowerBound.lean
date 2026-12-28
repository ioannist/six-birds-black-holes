import SixBirdsBH.Access.JointMarginals
import SixBirdsBH.Access.JointOriginal
import SixBirdsBH.Access.DepthOneCodes

noncomputable section
open scoped BigOperators Matrix Kronecker
namespace SixBirdsBH.Access
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Instruments SixBirdsBH.Decoding

def jointExteriorInput (d : Bool) : Density (Basis Bool) :=
  (exteriorView (jointDensity d)).reindex twoBasisEquiv.symm

theorem two_y_tensor :
    relocate twoBasisEquiv (FiniteTensor.matrix (fun _ : Bool => yMatrix))=yMatrix ⊗ₖ yMatrix := by
  ext ⟨a,b⟩ ⟨c,e⟩
  simp [relocate,FiniteTensor.matrix_apply,twoBasisEquiv,Fintype.prod_bool,Matrix.kronecker_apply,mul_comm]

theorem joint_exterior_difference :
    (jointExteriorInput false).matrix-(jointExteriorInput true).matrix=
      (1/2 : ℂ) • FiniteTensor.matrix (fun _ : Bool => yMatrix) := by
  apply relocate_injective twoBasisEquiv
  rw [show relocate twoBasisEquiv ((jointExteriorInput false).matrix-(jointExteriorInput true).matrix)=
    relocate twoBasisEquiv (jointExteriorInput false).matrix-
      relocate twoBasisEquiv (jointExteriorInput true).matrix from rfl,
    relocate_smul,two_y_tensor]
  change relocate twoBasisEquiv (relocate twoBasisEquiv.symm (exteriorView (jointDensity false)).matrix)-
    relocate twoBasisEquiv (relocate twoBasisEquiv.symm (exteriorView (jointDensity true)).matrix)=_
  rw [relocate_inverse,relocate_inverse,joint_exterior_matrix,joint_exterior_matrix]
  ext a b
  simp only [Bool.false_eq_true,↓reduceIte,Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  ring

/-- All zero-ancilla depth-one codes fail to distinguish the two reached
exterior densities, with unrestricted classical processing and output choice. -/
theorem joint_exterior_depth_one_codes {B : Type*} [Fintype B] [DecidableEq B]
    (code : MultiCode Bool B 0 1) :
    codeReadout code (jointExteriorInput false)=codeReadout code (jointExteriorInput true) :=
  depth_one_zero_ancilla_codes_equal _ _ (1/2) joint_exterior_difference code

theorem joint_exterior_depth_one_no_diary_code :
    ¬∃ code : MultiCode Bool Bool 0 1,∀ d,
      codeReadout code (jointExteriorInput d)=FiniteLaw.point d := by
  rintro ⟨code,h⟩
  have he := joint_exterior_depth_one_codes code
  rw [h false,h true] at he
  have hz := congrArg (fun μ : FiniteLaw Bool => μ.mass false) he
  norm_num [FiniteLaw.point] at hz

theorem original_joint_exterior_depth_one_no_diary_code :
    ¬∃ code : MultiCode Bool Bool 0 1,∀ d,
      codeReadout code ((jointRadiation d).reindex twoBasisEquiv.symm)=FiniteLaw.point d := by
  simpa only [joint_radiation_return] using joint_exterior_depth_one_no_diary_code

end SixBirdsBH.Access
