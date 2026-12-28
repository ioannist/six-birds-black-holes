import SixBirdsBH.Replica.Gravitational.JointRowBath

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


variable {d B Ω : ℝ} {χ ψ : ℝ → ℝ}
variable (e : ∀ u, R u → ℝ) (x : ℝ) (G : ∀ u w, R u → R w → ℝ)

def physical (Ω : ℝ) (χ ψ : ℝ → ℝ) (u w : C) (i : R u) (k : R w) :=
  G u w i k * (response Ω χ (e u i-x) * response Ω ψ (x-e w k))

omit [Fintype C] [∀ u, Fintype (R u)] [∀ u, DecidableEq (R u)] in
theorem physical_small (hB : 0 ≤ B) (hd : 0 ≤ d) (ho : 0 < Ω)
    (hχ : ∀ t, |χ t| ≤ 1) (hψ : ∀ t, |ψ t| ≤ 1)
    (he : ∀ u i k, e u i - e u k ≤ d) (hv : ∀ i, |e v i - x| ≤ d)
    (hg : ∀ u w i k, |G u w i k| ≤ B) :
    Small v (physical e x G Ω χ ψ) (B*(d/Ω)) (B*(d/Ω)^2) := by
  refine ⟨by positivity,by positivity,?_,?_,?_,?_⟩
  · intro u i
    unfold physical
    rcases le_total (e u i) x with h|h
    · rw [none (sub_nonpos.mpr h),zero_mul,mul_zero]
    · rw [none (sub_nonpos.mpr h),mul_zero,mul_zero]
  · intro w i k
    rw [physical,abs_mul,abs_mul]
    refine mul_le_mul (hg _ _ _ _) ?_ (by positivity) hB
    exact (mul_le_of_le_one_right (abs_nonneg _) (response_le ho (hψ _))).trans
      (small_response ho (hχ _) hd (le_trans (le_abs_self _) (hv i)))
  · intro u i k
    rw [physical,abs_mul,abs_mul]
    refine mul_le_mul (hg _ _ _ _) ?_ (by positivity) hB
    exact (mul_le_of_le_one_left (abs_nonneg _) (response_le ho (hχ _))).trans
      (small_response ho (hψ _) hd (by linarith [(abs_le.mp (hv k)).1]))
  · intro u i k
    rw [physical,abs_mul]
    exact mul_le_mul (hg _ _ _ _) (double_response ho (hχ _) (hψ _) hd
      (by linarith [he u i k])) (abs_nonneg _) hB

#print axioms physical
#print axioms physical_small
end SixBirdsBH.Replica.Gravitational.Joint
