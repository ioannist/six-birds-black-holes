import SixBirdsBH.Closure.Smoothness.RetimedPhysicalCalibration
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.NarrowStation.OnMember
open scoped Matrix Kronecker Topology ComplexOrder
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Replica.Scrambling
open SixBirdsBH.Access SixBirdsBH.Recovery SixBirdsBH.Instruments
open ProtectedReader ProtectedReader.Narrow Retimed
open Source Source.Live
open Filter Set
set_option synthInstance.maxSize 2300
set_option maxHeartbeats 2100000
variable {F R J C I Z : Type} [Fintype F] [DecidableEq F] [Fintype R] [DecidableEq R]
    [Fintype J] [DecidableEq J] [Fintype C] [DecidableEq C] [Fintype I] [DecidableEq I]
    [Fintype Z] [DecidableEq Z]

namespace Plateau
open MeasureTheory Real
open scoped ContDiff
variable {δ x : ℝ}

def φ (x : ℝ) := smoothTransition ((9-16*x^2)/4)
def χ (x : ℝ) := 1 - smoothTransition (4*(x-1/2))

theorem smooth : ContDiff ℝ ∞ φ ∧ ContDiff ℝ ∞ χ := by
  constructor
  · exact smoothTransition.contDiff.comp (f:=fun x : ℝ => (9-16*x^2)/4) (by fun_prop)
  · exact contDiff_const.sub
      (smoothTransition.contDiff.comp (f:=fun x : ℝ => 4*(x-1/2)) (by fun_prop))

theorem window (x : ℝ) :
    0 ≤ φ x ∧ φ x ≤ 1 ∧ 0 ≤ χ x ∧ χ x ≤ 1 := by
  refine ⟨smoothTransition.nonneg _,smoothTransition.le_one _,?_,?_⟩
  · exact sub_nonneg.mpr (smoothTransition.le_one _)
  · exact sub_le_self _ (smoothTransition.nonneg _)

theorem collar :
    (∀ x, 3/4 ≤ |x| → φ x = 0) ∧ (∀ x, |x| ≤ 1/2 → φ x = 1) ∧
    (∀ x, x ≤ 1/2 → χ x = 1) ∧ (∀ x, 3/4 ≤ x → χ x = 0) ∧
    Antitone χ := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro x hx
    apply smoothTransition.zero_of_nonpos
    rcases le_abs.mp hx with h|h <;> nlinarith
  · intro x hx
    apply smoothTransition.one_of_one_le
    obtain ⟨a,b⟩ := abs_le.mp hx
    nlinarith
  · intro x hx
    unfold χ
    rw [smoothTransition.zero_of_nonpos (by linarith),sub_zero]
  · intro x hx
    unfold χ
    rw [smoothTransition.one_of_one_le (by linarith),sub_self]
  · intro x y h
    exact sub_le_sub_left (smoothTransition.monotone (by linarith : 4*(x-1/2) ≤ 4*(y-1/2))) _
end Plateau

#print axioms Plateau.smooth
#print axioms Plateau.window
#print axioms Plateau.collar
end SixBirdsBH.Closure.Smoothness.NarrowStation.OnMember
