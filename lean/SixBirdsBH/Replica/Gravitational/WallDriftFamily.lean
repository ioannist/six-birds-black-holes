import SixBirdsBH.Replica.Gravitational.WallDriftFactor

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.WallInverse
open Filter MeasureTheory MeasureTheory.Measure Set Real
open scoped ENNReal Topology Interval
set_option maxHeartbeats 650000

open BohrThermalEmissionContinuumReturn BohrBeyEquilibrium
variable {lam : ℝ} {f g : ℝ → ℝ}

open BohrSpectralQuantiles
variable {D : ℕ} {a b C K : ℝ} (hl : 0 < lam) (hd : 0 < D)

variable {X : Fin D → ℝ}

variable {V v : ℝ → ℝ}

open BohrBeyRigidity

variable (bey : BeyTheorem24)


variable {b₀ : ℝ} (hb₀ : 0 < b₀) (m : ℕ)

variable {P Q : ℕ → ℝ} {R : ℝ}

open Polynomial.Chebyshev


def familyGrowth (a : ℝ) (F : ℕ → ℝ → ℝ) :=
  ∃ P, safeGrowth P ∧ ∀ m x, |x| ≤ a → |F m x| ≤ P m

variable {F G : ℕ → ℝ → ℝ}

theorem familyGrowth.restrictEq (h : familyGrowth a F)
    (he : ∀ m x, |x| ≤ a → G m x = F m x) : familyGrowth a G := by
  obtain ⟨P,hP,hF⟩ := h
  exact ⟨P,hP,fun m x hx => (congrArg abs (he m x hx)).le.trans (hF m x hx)⟩

theorem familyGrowth.mul (h : familyGrowth a F) (k : familyGrowth a G) :
    familyGrowth a (fun m x => F m x * G m x) := by
  obtain ⟨P,hP,hF⟩ := h
  obtain ⟨Q,hQ,hG⟩ := k
  refine ⟨_,hP.mul hQ,fun m x hx => ?_⟩
  rw [abs_mul]
  exact mul_le_mul (hF m x hx) (hG m x hx) (abs_nonneg _) ((abs_nonneg _).trans (hF m x hx))

theorem familyGrowth.add (h : familyGrowth a F) (k : familyGrowth a G) :
    familyGrowth a (fun m x => F m x + G m x) := by
  obtain ⟨P,hP,hF⟩ := h
  obtain ⟨Q,hQ,hG⟩ := k
  exact ⟨_,hP.add hQ,fun m x hx => (abs_add_le _ _).trans (add_le_add (hF m x hx) (hG m x hx))⟩

theorem safeGrowth.family (h : safeGrowth P) (a : ℝ) :
    familyGrowth a (fun m _ => P m) := by
  obtain ⟨K,hK,he⟩ := h
  exact ⟨_,growth_exp K,fun m _ _ => he m⟩

theorem familyGrowth.fixed (h : Continuous f) (a : ℝ) : familyGrowth a (fun _ => f) := by
  obtain ⟨K,hK⟩ := (isCompact_Icc (a := -a) (b := a)).exists_bound_of_continuousOn h.continuousOn
  exact ⟨_,growth_const K,fun _ x hx => hK x (abs_le.mp hx)⟩

#print axioms familyGrowth
#print axioms familyGrowth.restrictEq
#print axioms familyGrowth.mul
#print axioms familyGrowth.add
#print axioms safeGrowth.family
#print axioms familyGrowth.fixed
end SixBirdsBH.Replica.Gravitational.WallInverse
