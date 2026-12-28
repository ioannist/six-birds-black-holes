import SixBirdsBH.Replica.Gravitational.WallArcDifferentiation

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.WallInverse
open Filter MeasureTheory MeasureTheory.Measure Set Real
open scoped ENNReal Topology Interval
set_option maxHeartbeats 650000

variable {a x y t : ℝ} {f f' g : ℝ → ℝ}

variable {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

variable {p : ℝ → ℝ} {n : ℕ}

theorem mean_smooth (hp : Continuous p) (hf : ContDiff ℝ n f) (y : ℝ) :
    ContDiff ℝ n (fun x => mean p f x y) := by
  induction n generalizing f p with
  | zero => simpa using right (mean_cont hp hf.continuous) y
  | succ n ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_deriv]
    have h₁ : ContDiff ℝ 1 f := hf.of_le (by exact_mod_cast Nat.succ_pos n)
    refine ⟨fun x => (mean_diff hp h₁ x y).differentiableAt,by simp,?_⟩
    rw [show deriv (fun x => mean p f x y) = fun x =>
      mean (fun t => p t*(1-t)) (deriv f) x y from funext fun x => (mean_diff hp h₁ x y).deriv]
    rw [Nat.cast_succ] at hf
    exact ih (by fun_prop) hf.deriv'

theorem averaged_smooth (h : confined μ) (hp : Continuous p) (hf : ContDiff ℝ n f) :
    ContDiff ℝ n (fun x => ∫ y, mean p f x y ∂μ) := by
  induction n generalizing f p with
  | zero => simpa using h.cont (mean_cont hp hf.continuous)
  | succ n ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_deriv]
    have h₁ : ContDiff ℝ 1 f := hf.of_le (by exact_mod_cast Nat.succ_pos n)
    have hd := h.diff (mean_cont hp hf.continuous)
      (mean_cont (p := fun t => p t*(1-t)) (by fun_prop) (h₁.continuous_deriv le_rfl))
      (mean_diff hp h₁)
    refine ⟨fun x => (hd x).differentiableAt,by simp,?_⟩
    rw [show deriv (fun x => ∫ y, mean p f x y ∂μ) = fun x =>
      ∫ y, mean (fun t => p t*(1-t)) (deriv f) x y ∂μ from funext fun x => (hd x).deriv]
    rw [Nat.cast_succ] at hf
    exact ih (by fun_prop) hf.deriv'

theorem chord_smooth (hf : ContDiff ℝ (n+1 : ℕ) f) (y : ℝ) :
    ContDiff ℝ n (fun x => chord f x y) := by
  rw [Nat.cast_succ] at hf
  simpa only [mean,one_mul,chord] using
    mean_smooth (p := fun _ => 1) continuous_const hf.deriv' y

theorem A_smooth (hf : ContDiff ℝ (n+1 : ℕ) f) (a : ℝ) :
    ContDiff ℝ n (A a f) := by
  rw [Nat.cast_succ] at hf
  simpa only [mean,one_mul,A,chord] using
    averaged_smooth (on_arc a) (p := fun _ => 1) continuous_const hf.deriv'

#print axioms mean_smooth
#print axioms averaged_smooth
#print axioms chord_smooth
#print axioms A_smooth
end SixBirdsBH.Replica.Gravitational.WallInverse
