import SixBirdsBH.Replica.Gravitational.WallRankTransport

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

variable {P Q : ℝ → ℝ → ℝ} {n : ℕ}

/-- Only derivatives in x are required. The index t is a compact
parameter in the eventual application. -/
def Family : ℕ → (ℝ → ℝ → ℝ) → Prop
  | 0, P => Continuous (Function.uncurry P)
  | n+1, P => Continuous (Function.uncurry P) ∧
      (∀ t, Differentiable ℝ (P t)) ∧ Family n (fun t => deriv (P t))

theorem Family.cont (h : Family n P) : Continuous (Function.uncurry P) := by
  cases n with
  | zero => exact h
  | succ n => exact h.1

theorem Family.diff (h : Family (n+1) P) (t : ℝ) : Differentiable ℝ (P t) := h.2.1 t

theorem Family.slope (h : Family (n+1) P) : Family n (fun t => deriv (P t)) := h.2.2

theorem Family.fiber (h : Family n P) (t : ℝ) : ContDiff ℝ n (P t) := by
  induction n generalizing P with
  | zero => simpa using left h.cont t
  | succ n ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_deriv]
    exact ⟨h.diff t,by simp,ih h.slope⟩

theorem Family.lower (h : Family (n+1) P) : Family n P := by
  induction n generalizing P with
  | zero => exact h.cont
  | succ n ih => exact ⟨h.cont,h.diff,ih h.slope⟩

theorem Family.fixed (h : ContDiff ℝ n f) : Family n (fun _ => f) := by
  induction n generalizing f with
  | zero => exact h.continuous.comp continuous_snd
  | succ n ih =>
    rw [Nat.cast_succ] at h
    exact ⟨h.continuous.comp continuous_snd,
      (fun _ => h.differentiable (by simp)),ih h.deriv'⟩

def shift (f : ℝ → ℝ) (t x : ℝ) := f (x+t)

theorem Family.shifted (h : ContDiff ℝ n f) : Family n (shift f) := by
  have hc : Continuous (Function.uncurry (shift f)) :=
    h.continuous.comp (continuous_snd.add continuous_fst)
  induction n generalizing f with
  | zero => exact hc
  | succ n ih =>
    rw [Nat.cast_succ] at h
    have he (t x : ℝ) : HasDerivAt (shift f t) (deriv f (x+t)) x := by
      simpa only [mul_one] using ((h.differentiable (by simp) (x+t)).hasDerivAt.comp x
        ((hasDerivAt_id' x).add_const t))
    refine ⟨hc,fun t x => (he t x).differentiableAt,?_⟩
    rw [show (fun t => deriv (shift f t)) = shift (deriv f) from
      funext fun t => funext fun x => (he t x).deriv]
    exact ih h.deriv' (h.deriv'.continuous.comp (continuous_snd.add continuous_fst))

#print axioms Family
#print axioms Family.cont
#print axioms Family.diff
#print axioms Family.slope
#print axioms Family.fiber
#print axioms Family.lower
#print axioms Family.fixed
#print axioms shift
#print axioms Family.shifted
end SixBirdsBH.Replica.Gravitational.WallInverse
