import SixBirdsBH.Replica.Gravitational.WallLatentSquare
import Mathlib.Analysis.Calculus.ContDiff.Polynomial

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


def modes (lam : ℝ) (X : Fin D → ℝ) := bohrNativeAnnularModes (law lam D) id lam X

def threshold (lam : ℝ) (D m : ℕ) :=
  (D:ℝ)^(1/8:ℝ) * (m+1 : ℝ)^2 * bohrWardModeClipPrice lam m

def clipped (lam : ℝ) (m : ℕ) (X : Fin D → ℝ) :=
  bohrScalarModeClip (threshold lam D m) (modes lam X m)

theorem trace_smooth (lam : ℝ) : ContDiff ℝ 1 (bohrWardTraceMode lam m) := by
  let P := Polynomial.Chebyshev.T ℝ ((m:ℤ)+1)
  have he : ContDiff ℝ 1 (fun x : ℝ => P.eval x) := by
    simpa only [Polynomial.coe_aeval_eq_eval] using P.contDiff_aeval (𝕜 := ℝ) 1
  exact he.comp (contDiff_id.div_const (bohrRawRadius lam))

theorem trace_cont (lam : ℝ) (D : ℕ) : Continuous (fun X : Fin D → ℝ => modes lam X m) :=
  (continuous_finset_sum _ (fun j _ =>
    (trace_smooth m lam).continuous.comp (continuous_apply j))).sub continuous_const

theorem clip_cont (lam : ℝ) (D : ℕ) : Continuous (clipped (D := D) lam m) :=
  continuous_const.max (continuous_const.min (trace_cont m lam D))

theorem clip_lip : Lip (wall lam) (bohrWardModeClipPrice lam m) (bohrWardTraceMode lam m) := by
  have h := trace_smooth m lam
  refine lip_diff (f' := deriv (bohrWardTraceMode lam m))
    (fun x => (h.differentiable one_ne_zero x).hasDerivAt) ?_
  intro x hx
  let F (z : ℝ) := |deriv (bohrWardTraceMode lam m) z|
  have hF : Continuous F := (h.continuous_deriv le_rfl).abs
  change F x ≤ 1 + sSup (F '' Icc (-wall lam) (wall lam))
  exact le_add_of_nonneg_of_le zero_le_one
    (le_csSup (isCompact_Icc.image hF).bddAbove ⟨x,abs_le.mp hx,rfl⟩)

include hl in
theorem clip_price_pos : 0 < bohrWardModeClipPrice lam m := by
  let F (z : ℝ) := |deriv (bohrWardTraceMode lam m) z|
  have hF : Continuous F := ((trace_smooth m lam).continuous_deriv le_rfl).abs
  change 0 < 1 + sSup (F '' Icc (-wall lam) (wall lam))
  have hz : (0:ℝ) ∈ Icc (-wall lam) (wall lam) := ⟨by linarith [wall_pos hl],(wall_pos hl).le⟩
  exact add_pos_of_pos_of_nonneg zero_lt_one ((abs_nonneg _).trans
    (le_csSup (isCompact_Icc.image hF).bddAbove ⟨0,hz,rfl⟩))

include hl in
theorem clip_bound : |clipped lam m X| ≤ threshold lam D m :=
  clip_abs (by have := clip_price_pos hl m;unfold threshold;positivity) _

#print axioms modes
#print axioms threshold
#print axioms clipped
#print axioms trace_smooth
#print axioms trace_cont
#print axioms clip_cont
#print axioms clip_lip
#print axioms clip_price_pos
#print axioms clip_bound
end SixBirdsBH.Replica.Gravitational.WallInverse
