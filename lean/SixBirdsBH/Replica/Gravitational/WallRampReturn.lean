import SixBirdsBH.Replica.Gravitational.WallRampProjection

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

theorem cap_price (hg : Continuous g) (ht : ∀ x, 0 < g x) (hb : 0 ≤ b) :
    ∃ m : ℝ, 0 < m ∧ ∀ x, |x| ≤ b → m ≤ g x := by
  obtain ⟨x,_,he⟩ := (isCompact_Icc (a := -b) (b := b)).exists_isMinOn
    (nonempty_Icc.mpr (by linarith)) hg.continuousOn
  exact ⟨g x,ht x,fun _ hx => he (abs_le.mp hx)⟩

def rawGoal (F G : ℝ → ℝ → ℝ) (g : ℝ → ℝ) :=
  Tendsto (fun d : ℕ => (d:ℝ)*(avgRate (D := d) hl id F G g - population hl F G g))
    atTop (𝓝 0)

include bey

theorem Projected.raw (h : Projected hl F) (k : Projected hl G)
    (hg : ContDiff ℝ 2 g) (ht : ∀ x, 0 < g x) :
    rawGoal hl F G g := by
  have hw := (wall_pos hl).le
  obtain ⟨A,hA⟩ := h.price _ hw
  obtain ⟨B,hB⟩ := k.price _ hw
  obtain ⟨C,hC⟩ := smooth_row (first hg) (wall lam)
  obtain ⟨m,hm,hj⟩ := cap_price hg.continuous ht hw
  exact raw_limit hl bey hA hB hC hm hj le_rfl (h.regular hl k hg)

theorem both_raw (h : Smooth F) (k : Smooth G)
    (hg : ContDiff ℝ 2 g) (ht : ∀ x, 0 < g x) :
    rawGoal hl (downward F) (fun _ _ => 1) g ∧
    rawGoal hl (downward F) (upward G) g := by
  have hi : Smooth (fun _ _ => 1) := contDiff_const
  exact ⟨(h.falling hl).raw hl bey (hi.project hl) hg ht,
    (h.falling hl).raw hl bey (k.rising hl) hg ht⟩

#print axioms cap_price
#print axioms rawGoal
#print axioms Projected.raw
#print axioms both_raw
end SixBirdsBH.Replica.Gravitational.WallInverse
