import SixBirdsBH.Replica.Gravitational.JointRowWhole
import SixBirdsBH.Replica.Gravitational.JointRowContraction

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

def mass {I J : Type*} [Fintype I] [Fintype J] (M : Matrix I J ℂ) := (gram M).trace.re
def cross {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]
    (M : Matrix I J ℂ) (N : Matrix I K ℂ) := (gram M * gram N).trace.re

theorem mass_cast (M : Matrix I J ℂ) : (mass M : ℂ) = (gram M).trace := by
  simp only [mass,Matrix.trace,diag_apply,Complex.re_sum,Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [←mass_diag M i, Complex.ofReal_re]

theorem whole_mean :
    (∫ V, whole j Q V ∂joint (Full A R)) = mass Q / size (Full A R v) := by
  let f (W : U (Full A R v)) := (W.val * gram Q * W.valᴴ) (.inl j) (.inl j)
  have hc : Continuous f := by unfold f;fun_prop
  apply Complex.ofReal_injective
  rw [←integral_complex_ofReal,Complex.ofReal_div,mass_cast]
  simp only [whole_cast]
  rw [projected (E := Full A R) (u := v) hc]
  simp only [f,frameHaar_row_quadratic,size,Complex.ofReal_natCast]

theorem whole_pair :
    (∫ V, whole j Q V * whole j P V ∂joint (Full A R)) =
      (mass Q * mass P + cross Q P) / (size (Full A R v) * (size (Full A R v)+1)) := by
  let f (W : U (Full A R v)) := (W.val * gram Q * W.valᴴ) (.inl j) (.inl j) *
    (W.val * gram P * W.valᴴ) (.inl j) (.inl j)
  have hc : Continuous f := by unfold f;fun_prop
  rw [←Complex.ofReal_re (∫ V, whole j Q V * whole j P V ∂joint (Full A R)),
    ←integral_complex_ofReal]
  simp only [Complex.ofReal_mul,whole_cast]
  rw [projected (E := Full A R) (u := v) hc]
  simp only [f,frameHaar_row_quadratic_product]
  rw [←mass_cast Q,←mass_cast P,←Complex.ofReal_mul]
  let n := size (Full A R v)
  have hn : (Fintype.card (Full A R v) : ℂ) * (Fintype.card (Full A R v) + 1) =
      ((n * (n+1) : ℝ) : ℂ) := by simp [n,size]
  rw [hn,Complex.div_ofReal_re,Complex.add_re,Complex.ofReal_re]
  rfl

#print axioms mass_cast
#print axioms whole_mean
#print axioms whole_pair
end SixBirdsBH.Replica.Gravitational.Joint
