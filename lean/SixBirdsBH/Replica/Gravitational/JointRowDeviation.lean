import SixBirdsBH.Replica.Gravitational.JointRowSurplus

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

variable {j : A v} {Q : ∀ u, Matrix (Full A R v) (Full A R u) ℂ}
variable {M D : ℝ}

variable (h : Calibrated j Q D M)


theorem real_comparison {a b d t n m x : ℝ} (hn : 0 < n) (ha : 0 ≤ a)
    (hab : a ≤ b) (ht : 0 ≤ t) (hd : 0 ≤ d)
    (hl : n^2*a ≤ m) (hu : m ≤ n^2*b)
    (he : d = (m+t)/(n*(n+1)) - x) :
    |x-a| ≤ t/(n*(n+1)) + b/(n+1) + (b-a) + d := by
  have h1 : (m+t)/(n*(n+1)) ≤ t/(n*(n+1)) + b := by
    rw [add_div,add_comm]
    exact add_le_add le_rfl ((div_le_iff₀ (by positivity)).mpr (by nlinarith [mul_nonneg hn.le (ha.trans hab)]))
  have h2 : a - b/(n+1) ≤ (m+t)/(n*(n+1)) := by
    calc
      _ ≤ a - a/(n+1) := sub_le_sub_left (div_le_div_of_nonneg_right hab (by positivity)) _
      _ = n^2*a/(n*(n+1)) := by field_simp;ring
      _ ≤ _ := div_le_div_of_nonneg_right (hl.trans (le_add_of_nonneg_right ht)) (by positivity)
  have hc : 0 ≤ t/(n*(n+1)) := by positivity
  have hw : 0 ≤ b/(n+1) := div_nonneg (ha.trans hab) (by positivity)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

include h in
theorem Calibrated.comparison (u w : C) :
    defect (D := D) j Q u w ≤
      price (D := D) Q u w + surplus (A := A) (R := R) (D := D) u w + missing j Q u w := by
  have hn := h.npos
  have un := h.rest_nn u
  have wn := h.rest_nn w
  have hl := h.mass_low u
  have hw := h.mass_low w
  refine real_comparison (m := mass (Q u) * mass (Q w)) hn (mul_nonneg un wn)
    (sub_nonneg.mp (h.surplus_nn u w)) (cross_nn _ _) (missing_nn j Q u w) ?_ ?_ ?_
  · rw [sq,mul_mul_mul_comm]
    exact mul_le_mul hl hw (mul_nonneg hn.le wn) ((mul_nonneg hn.le un).trans hl)
  · rw [sq,mul_mul_mul_comm]
    exact mul_le_mul (h.mass_high u) (h.mass_high w)
      ((mul_nonneg hn.le wn).trans hw) (mul_nonneg hn.le (h.full_nn u))
  · simp only [missing,meanPair,Z,whole_pair]

#print axioms real_comparison
#print axioms Calibrated.comparison
end SixBirdsBH.Replica.Gravitational.Joint
