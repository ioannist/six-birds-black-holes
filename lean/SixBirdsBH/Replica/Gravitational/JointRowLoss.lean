import SixBirdsBH.Replica.Gravitational.JointRowCovariance

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.Joint
open Matrix Filter MeasureTheory MeasureTheory.Measure SixBirdsBH.Replica.Scrambling
open scoped BigOperators Matrix Topology ComplexConjugate Matrix.Norms.L2Operator
set_option maxHeartbeats 650000


local instance {I : Type*} : MeasurableSpace (Matrix I I ℂ) := borel _
local instance {I : Type*} : BorelSpace (Matrix I I ℂ) := ⟨rfl⟩
local instance {I : Type*} [Fintype I] [DecidableEq I] :
    CompactSpace (Matrix.unitaryGroup I ℂ) := matrixUnitary_compact
local instance {I : Type*} [Fintype I] [DecidableEq I] :
    IsProbabilityMeasure (frameHaar (I := I)) := isProbabilityMeasure_frameHaar
local instance {I : Type*} [Fintype I] [DecidableEq I] :
    IsHaarMeasure (frameHaar (I := I)) := by unfold frameHaar; infer_instance

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

variable {C : Type*} [Fintype C]
variable {E A R : C → Type*} [∀ u, Fintype (E u)] [∀ u, DecidableEq (E u)]
  [∀ u, Fintype (A u)] [∀ u, DecidableEq (A u)]
  [∀ u, Fintype (R u)] [∀ u, DecidableEq (R u)]
variable {u v w : C}

variable (j : A v) (Q : Matrix (Full A R v) (Full A R u) ℂ)
  (P : Matrix (Full A R v) (Full A R w) ℂ)

theorem expected_diagonal (i : I) (M : Matrix I I ℂ) (ht : M.trace = 0) :
    (∫ W : U I, Complex.normSq ((W.val * M * W.valᴴ) i i) ∂frameHaar) =
      mass M / (size I * (size I + 1)) := by
  have he (W : U I) : (Complex.normSq ((W.val * M * W.valᴴ) i i) : ℂ) =
      (W.val * M * W.valᴴ) i i * (W.val * Mᴴ * W.valᴴ) i i := by
    rw [Complex.normSq_eq_conj_mul_self,mul_comm,←Complex.star_def,←conjTranspose_apply,
      conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc,Matrix.mul_assoc]
  apply Complex.ofReal_injective
  rw [←integral_complex_ofReal,Complex.ofReal_div,mass_cast]
  simp only [he,frameHaar_row_quadratic_product,ht,zero_mul,zero_add,size,Complex.ofReal_mul,
    Complex.ofReal_add,Complex.ofReal_natCast,Complex.ofReal_one,gram]

theorem own_loss [Subsingleton (A v)] (M : Matrix (Full A R v) (Full A R v) ℂ)
    (ht : M.trace = 0) :
    (∫ V, loss j M V ∂joint (Full A R)) =
      mass M / (size (Full A R v) * (size (Full A R v)+1)) := by
  let f (W : U (Full A R v)) := Complex.normSq ((W.val * M * W.valᴴ) (.inl j) (.inl j))
  have hc : Continuous f := by unfold f;fun_prop
  have h (V : Frames (Full A R)) : loss j M V = f (V v) :=
    Finset.sum_eq_single_of_mem j (Finset.mem_univ _)
      (by intros i _ hn; exact absurd (Subsingleton.elim _ _) hn)
  simp_rw [h]
  rw [projected (E := Full A R) (u := v) hc]
  exact expected_diagonal _ _ ht

#print axioms expected_diagonal
#print axioms own_loss
end SixBirdsBH.Replica.Gravitational.Joint
