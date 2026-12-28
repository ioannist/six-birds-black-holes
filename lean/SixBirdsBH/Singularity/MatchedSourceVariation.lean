import SixBirdsBH.Singularity.MatchedSourceEinstein
import Mathlib.Analysis.Calculus.ParametricIntegral

noncomputable section
namespace SixBirdsBH.Singularity.MatchedSource
open scoped Matrix BigOperators Topology
open MatchedHistory MatchedHistoryCoframeAndStock Filter Set
set_option maxHeartbeats 1300000

variable {κ t : ℝ} {w : ℝ → ℝ} {j : ℝ → Form}
def density (κ p : ℝ) (K : Form) (w : ℝ) (j : Form) := -κ⁻¹*w*lag j K p
def rateX (κ p : ℝ) (K : Form) (w w' : ℝ) (j j' : Form) :=
  -κ⁻¹*(w'*lag j K p+w*(j'*K).trace/2)
def pairs (v : ℝ) (δ T : Form) := -v/2*(δ*T).trace

/-- Entrywise differentiation in the pulled-back chart with the
label coefficient held fixed, even on a front of the replay. -/
theorem first (p : ℝ) (K : Form) (w' : ℝ) (j' : Form)
    (hw : HasDerivAt w w' t)
    (hj : ∀ a b, HasDerivAt (fun s => j s a b) (j' a b) t) :
    HasDerivAt (fun s => density κ p K (w s) (j s))
      (rateX κ p K (w t) w' (j t) j') t := by
  have he : HasDerivAt (fun s => (j s*K).trace) (j'*K).trace t := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    apply HasDerivAt.fun_sum
    intro a _
    apply HasDerivAt.fun_sum
    intro b _
    exact (hj a b).mul_const _
  have hx := ((hw.const_mul (-κ⁻¹)).mul (((he.div_const 2).sub_const p)))
  convert hx using 1
  unfold rateX lag
  ring

theorem metric (g j δ K : Form) (w κ p : ℝ) :
    rateX κ p K w (-w/2*(g*δ).trace) j δ =
      pairs w δ (κ⁻¹ • material g j K p) := by
  rw [rateX,pairs,material,Matrix.mul_smul,Matrix.trace_smul,Matrix.mul_sub,
    Matrix.mul_smul,Matrix.trace_sub,Matrix.trace_smul,Matrix.trace_mul_comm g δ]
  simp only [smul_eq_mul]
  ring

theorem adds (δ X Y : Form) (w κ : ℝ) :
    pairs w δ (κ • (X+Y)) = κ * (pairs w δ X + pairs w δ Y) := by
  rw [pairs,Matrix.mul_smul,Matrix.trace_smul,Matrix.mul_add,Matrix.trace_add]
  simp only [pairs,smul_eq_mul]
  ring

#print axioms first
#print axioms metric
#print axioms adds
end SixBirdsBH.Singularity.MatchedSource
