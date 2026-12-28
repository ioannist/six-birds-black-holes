import SixBirdsBH.Replica.Gravitational.WallRankUniform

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

def primitive (f : ℝ → ℝ) (x : ℝ) := ∫ t in (0:ℝ)..x, f t

theorem primitive_diff (h : Continuous f) (x : ℝ) :
    HasDerivAt (primitive f) (f x) x :=
  intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable _ _)
    (h.stronglyMeasurableAtFilter _ _) h.continuousAt

theorem deriv_primitive (h : Continuous f) : deriv (primitive f) = f :=
  funext fun _ => (primitive_diff h _).deriv

theorem primitive_regular (h : ContDiff ℝ n f) : ContDiff ℝ (n+1 : ℕ) (primitive f) := by
  rw [Nat.cast_succ,contDiff_succ_iff_deriv,deriv_primitive h.continuous]
  exact ⟨fun x => (primitive_diff h.continuous x).differentiableAt,by simp,h⟩

theorem increment {x s : ℝ} (hs : 0 < s) (h : ∀ u, HasDerivAt f (g u) u) :
    ∃ y ∈ Ioo x (x+s), f (x+s) - f x = s * g y := by
  obtain ⟨y,hy,he⟩ := exists_hasDerivAt_eq_slope f g (show x < x+s by linarith)
    (continuous_iff_continuousAt.mpr fun x => (h x).continuousAt).continuousOn
    (fun z _ => h z)
  rw [add_sub_cancel_left] at he
  exact ⟨y,hy,by rw [he,mul_div_cancel₀ _ hs.ne']⟩

def step (s : ℝ) (f : ℝ → ℝ) (x : ℝ) := f (x+s) - f x

theorem step_diff (h : ∀ u, HasDerivAt f (g u) u) (s x : ℝ) :
    HasDerivAt (step s f) (step s g x) x := by
  have ht : HasDerivAt (fun z => f (z+s)) (g (x+s)) x := by
    simpa only [mul_one] using (h (x+s)).comp x ((hasDerivAt_id' x).add_const s)
  exact ht.sub (h x)

#print axioms primitive
#print axioms primitive_diff
#print axioms deriv_primitive
#print axioms primitive_regular
#print axioms increment
#print axioms step
#print axioms step_diff
end SixBirdsBH.Replica.Gravitational.WallInverse
