import SixBirdsBH.Replica.Gravitational.WallRampMixed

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

variable {r M L : ℝ} {ψ : ℝ → ℝ}

variable {x x' y y' : ℝ} {F G : ℝ → ℝ → ℝ} {A B : ℝ}

theorem Smooth.price (h : Smooth F) (b : ℝ) :
    ∃ K : ℝ, Kink b K F := by
  have hc : Family 2 F := h.flip.family
  obtain ⟨L,hl,hs⟩ := hc.uniform_on b
  obtain ⟨A,ha,h₁⟩ := h.family.lip_on b
  obtain ⟨B,hb,h₂⟩ := hc.lip_on b
  obtain ⟨C,hk,hm⟩ := h.mixed b
  let K := L + A + B + C
  have hn : 0 ≤ K := by unfold K;positivity
  refine ⟨K,h.continuous,hn,?_,?_,?_,?_⟩
  · intro x hx y hy;exact (hs _ hx _ hy).trans (by unfold K;linarith)
  · intro y hy;exact lip_enlarge (h₁ y hy) (by unfold K;linarith)
  · intro x hx;exact lip_enlarge (h₂ x hx) (by unfold K;linarith)
  · intro x hx x' hx' ho y hy y' hy'
    refine (hm x hx x' hx' y hy y' hy').trans ?_
    rw [mul_add,mul_assoc C]
    exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right
      (by unfold K;linarith) (by positivity)) (by positivity)

theorem Smooth.up (h : Smooth F) (hb : 0 ≤ b) : ∃ K : ℝ, Kink b K (upward F) := by
  obtain ⟨K,hk⟩ := h.price b
  exact ⟨_,hk.mul (positive_part hb)⟩

theorem Smooth.down (h : Smooth F) (hb : 0 ≤ b) : ∃ K : ℝ, Kink b K (downward F) := by
  obtain ⟨K,hk⟩ := h.price b
  exact ⟨_,hk.mul (negative_part hb)⟩

theorem smooth_row (hf : ContDiff ℝ 1 f) (b : ℝ) : ∃ K : ℝ, Row b K f := by
  obtain ⟨A,ha,h₁⟩ := lip_of_smooth b hf
  obtain ⟨B,hb⟩ := (isCompact_Icc (a := -b) (b := b)).exists_bound_of_continuousOn
    hf.continuous.continuousOn
  exact ⟨max A B,hf.continuous,ha.trans (le_max_left _ _),
    fun x hx => (hb x (abs_le.mp hx)).trans (le_max_right _ _),
    lip_enlarge h₁ (le_max_left _ _)⟩

#print axioms Smooth.price
#print axioms Smooth.up
#print axioms Smooth.down
#print axioms smooth_row
end SixBirdsBH.Replica.Gravitational.WallInverse
