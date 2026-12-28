import SixBirdsBH.Replica.Gravitational.CenteredEditCenter

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.CenteredEdit
open Matrix Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Matrix BigOperators Matrix.Norms.L2Operator
set_option maxHeartbeats 960000
open SoftClock TwinRecord HardRecord BohrSpectralQuantiles BohrBeyEquilibrium BohrThermalEmissionContinuumReturn BohrBeyRigidity
variable {l a C β lo hi Φ M K L q g Ω T F S : ℝ} {D : ℕ}
variable {W : Type*} [MeasurableSpace W]

open SourceLimit
variable {n : ℕ → ℕ} {δ ε η r : ℝ} {k m : ℕ}

open MarkedLimit
variable {P Q G U V : ℝ} {X Y Z : Coupling D}


variable {s : Setup} {F G H J : RV}

/-- Closeness up to deterministic translation, without any condition
on the variances or on the rates of convergence of the old source. -/
structure Link (s : Setup) (F G : RV) : Prop where
  left : ∀ d, 2 ≤ d → MemLp (F d) 2 (μ s d)
  right : ∀ d, 2 ≤ d → MemLp (G d) 2 (μ s d)
  near : Tendsto (fun d => ∫ w,
    ‖center (μ s d) (G d) w - center (μ s d) (F d) w‖^2 ∂μ s d) atTop (𝓝 0)

theorem Link.reverse (h : Link s F G) : Link s G F :=
  ⟨h.right,h.left,h.near.congr fun d =>
    integral_congr_ae (ae_of_all _ fun w => by rw [norm_sub_rev])⟩

def conjugate (F : RV) : RV := fun d w => star (F d w)

theorem star_lp {ν : Measure W} {X : W → ℂ} (h : MemLp X 2 ν) :
    MemLp (fun w => star (X w)) 2 ν := by
  refine (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable.star).mpr ?_
  simpa only [Pi.star_apply,norm_star] using (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h

theorem Link.conjugate (h : Link s F G) : Link s (conjugate F) (conjugate G) := by
  refine ⟨fun d hd => star_lp (h.left d hd),fun d hd => star_lp (h.right d hd),?_⟩
  refine h.near.congr fun d => integral_congr_ae (ae_of_all _ fun w => ?_)
  have integral_star (f : World → ℂ) : (∫ x, star (f x) ∂μ s d) = star (∫ x, f x ∂μ s d) := integral_conj
  simp only [CenteredEdit.conjugate,center,integral_star,←star_sub,norm_star]

def residual (s : Setup) (F G : RV) : RV := fun d w =>
  center (μ s d) (G d) w - center (μ s d) (F d) w
def correction (s : Setup) (F G : RV) (d : ℕ) :=
  (∫ w, G d w ∂μ s d) - ∫ w, F d w ∂μ s d

theorem link_eq (s : Setup) (F G : RV) (d : ℕ) :
    (fun w => F d w + correction s F G d + residual s F G d w) = G d := by
  funext w
  unfold correction residual center
  abel

theorem Link.lp (h : Link s F G) (d : ℕ) (hd : 2 ≤ d) :
    MemLp (residual s F G d) 2 (μ s d) :=
  ((h.right d hd).sub (memLp_const (∫ w, G d w ∂μ s d))).sub
    ((h.left d hd).sub (memLp_const (∫ w, F d w ∂μ s d)))

theorem Covered.link {f : Action} (h : Covered s f) (bey : BeyTheorem24) (p : Bool) :
    Link s (value s f .base) (value s f (side p)) :=
  ⟨fun _ hd => h.lp _ hd, fun _ hd => h.lp _ hd,h.centered bey p⟩

#print axioms Link
#print axioms Link.reverse
#print axioms conjugate
#print axioms star_lp
#print axioms Link.conjugate
#print axioms residual
#print axioms correction
#print axioms link_eq
#print axioms Link.lp
#print axioms Covered.link
end SixBirdsBH.Replica.Gravitational.CenteredEdit
