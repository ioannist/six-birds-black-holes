import SixBirdsBH.Singularity.MatchedSourceJordan

noncomputable section
namespace SixBirdsBH.Singularity.MatchedSource
open scoped Matrix BigOperators Topology
open MatchedHistory MatchedHistoryCoframeAndStock Filter Set
set_option maxHeartbeats 1300000

namespace Ingress
open Sphere
variable {b c H m x w ρ W r R s t : ℝ} {E : Form}
def dust (b H w ρ : ℝ) := 2*H*w/(b^2*ρ^2)
def source (d : ℝ) := block d 0 0 0

/-- Pre-drive affine null dust and its physical switch. x is
C² f_s /(2ρ), m is the advanced mass derivative. -/
structure Pad (b c H m x w ρ W r R s t : ℝ) (E : Form) : Prop where
  lapse : 0 < b
  away : 0 < ρ
  share : 0 < c
  floor : 0 < W
  incoming : 0 ≤ H
  old : ∃ w₀, w ≤ w₀ ∧ H*w₀ ≤ b*m
  radial : r = x + 2*m/(b*ρ^2)
  static : c*W ≤ x
  ingoing : c*W ≤ s
  angle : c*W ≤ t+R
  sym : Eᵀ = E
  small : ∀ i j, |E i j| ≤ c/64 * W/2

theorem Pad.pay (p : Pad b c H m x w ρ W r R s t E) :
    c*W ≤ r-dust b H w ρ := by
  obtain ⟨w₀,h₀,h₁⟩ := p.old
  have ha := p.lapse
  have hp := p.away
  have hh := (mul_le_mul_of_nonneg_left h₀ p.incoming).trans h₁
  rw [p.radial,dust]
  have uu : 2*H*w/(b^2*ρ^2) ≤ 2*m/(b*ρ^2) := by
    field_simp
    linarith
  linarith only [uu,p.static]

theorem Pad.returned (p : Pad b c H m x w ρ W r R s t E) :
    let A := block r R s t - rev nullMetric4D nullMetric4D (source (dust b H w ρ)+E)
    Positive (kinetic nullMetric4D A (A 0 1)) := by
  have hh := (Pulse.finite_box p.floor (div_nonneg p.share.le (by norm_num)) p.sym p.small).reverse
  have h := full (γ:=0) (D:=0) p.share p.floor le_rfl le_rfl zero_le_one p.pay
    (by simpa using p.ingoing : c*(W+0) ≤ s) p.angle (a:=c/64) (E:=rev nullMetric4D nullMetric4D E)
    (by simpa [angles] using hh) le_rfl
  have revs (d : ℝ) : rev nullMetric4D nullMetric4D (source d + E) =
      source d + rev nullMetric4D nullMetric4D E := by
    have hz : (nullMetric4D * source d).trace = 0 := by
      simp [nullMetric4D,source,block,spherical,Matrix.trace,Matrix.diag_apply,
        Fin.sum_univ_succ]
    rw [rev,Matrix.mul_add,Matrix.trace_add,hz,zero_add,rev]
    abel
  have hr (d : ℝ) : block r R s t-source d = block (r-d) R s t := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [source,block,spherical]
  dsimp only
  rw [revs,← sub_sub,hr]
  simpa only [step,zero_mul,zero_div,add_zero] using h

end Ingress

#print axioms Ingress.Pad.pay
#print axioms Ingress.Pad.returned
end SixBirdsBH.Singularity.MatchedSource
