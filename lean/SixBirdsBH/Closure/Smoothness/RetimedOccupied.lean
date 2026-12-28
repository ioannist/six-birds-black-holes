import SixBirdsBH.Closure.Smoothness.RetimedFresh
import SixBirdsBH.Closure.Smoothness.WholeRadiationChart
import SixBirdsBH.Closure.Smoothness.NormalProgrammeCopy

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.NarrowStation
set_option maxHeartbeats 1050000
open scoped Matrix Kronecker Topology
open Filter
namespace Source
variable {A : Type*} [Ring A] [Algebra ℂ A]
variable {P F G Z : A}

open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Replica.Scrambling
open WholeRadiationChart NormalProgramme
variable {I J R : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype R] [DecidableEq R]
abbrev Square (I : Type) := CMatrix I I

def eval (ρ : Square I) : Square I →ₗ[ℂ] ℂ where
  toFun T := (T * ρ).trace
  map_add' X Y := by rw [Matrix.add_mul,Matrix.trace_add]
  map_smul' c X := by simp [Matrix.smul_mul]

def joint (V : Frame I J) (R : Type) [DecidableEq R] :=
  (1 : Square R) ⊗ₖ V.V

theorem prepared (V : Frame I J) (ρ : Density (R × I)) :
    let U := joint V R
    OnCode (U*Uᴴ) (eval (U*ρ.matrix*Uᴴ)) := by
  intro U
  have he : Uᴴ*U = 1 :=
    local_product_isometry _ _ (show IsEncoding (1 : Square R) by simp [IsEncoding]) V.iso
  refine ⟨?_,?_,?_⟩
  · change ((1:Square (R × J)) * _).trace = _
    rw [Matrix.one_mul,encoding_trace _ he,ρ.trace_one]
  · rw [Matrix.mul_assoc,← Matrix.mul_assoc Uᴴ,he,Matrix.one_mul]
  · intro X
    change ((U*Uᴴ*X*(U*Uᴴ))*(U*ρ.matrix*Uᴴ)).trace = (X*(U*ρ.matrix*Uᴴ)).trace
    have hl : (U*Uᴴ)*(U*ρ.matrix*Uᴴ) = U*ρ.matrix*Uᴴ := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Uᴴ U,he,Matrix.one_mul]
    have hr : (U*ρ.matrix*Uᴴ)*(U*Uᴴ) = U*ρ.matrix*Uᴴ := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Uᴴ U,he,Matrix.one_mul]
    rw [Matrix.mul_assoc,hl,Matrix.mul_assoc,Matrix.trace_mul_comm,
      Matrix.mul_assoc,hr]

theorem compressed (V : Frame I J) (O : Square J) (k : ℂ)
    (h : V.Vᴴ * O * V.V = k • (1 : Square I)) :
    let P := V.V*V.Vᴴ
    P*O*P = k • P := by
  intro P
  change V.V*V.Vᴴ*O*(V.V*V.Vᴴ) = _
  rw [← Matrix.mul_assoc _ V.V V.Vᴴ,Matrix.mul_assoc V.V,
    Matrix.mul_assoc V.V,h]
  simp [P,Matrix.mul_smul,Matrix.smul_mul]

theorem detach (ρ : Square (R × I)) (X : Square R) (U : Square I) (h : Uᴴ * U = 1) :
    let V := (1 : Square R) ⊗ₖ U
    eval (V*ρ*Vᴴ) (X ⊗ₖ (1 : Square I)) = eval ρ (X ⊗ₖ (1 : Square I)) :=
  Powered.disconnected ρ X U h
end Source

#print axioms Source.prepared
#print axioms Source.compressed
#print axioms Source.detach
end SixBirdsBH.Closure.Smoothness.NarrowStation
