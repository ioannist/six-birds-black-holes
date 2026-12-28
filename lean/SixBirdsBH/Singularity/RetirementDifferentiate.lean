import SixBirdsBH.Singularity.RetirementEscape
import SixBirdsBH.Singularity.LateGeodesicEnergy

noncomputable section
namespace SixBirdsBH.Singularity.Retirement
open scoped Topology
open Filter Set MeasureTheory
set_option maxHeartbeats 1100000

namespace Wide
open Real
variable {p : Frozen} {b r a u : ℝ} {w : Clock} (h : Wide p b)
variable {K : ℝ}

def MaxSlope (K : ℝ) := 1 ≤ K ∧ ∀ x : ℝ, |deriv sat x| ≤ K

theorem max_slope : ∃ K : ℝ, MaxSlope K := by
  obtain ⟨K,hK⟩ : BddAbove ((fun x => |deriv sat x|) '' Icc (0:ℝ) 1) :=
    isCompact_Icc.bddAbove_image sat_jet.abs.continuousOn
  refine ⟨max 1 K,le_max_left _ _,fun x => ?_⟩
  rcases lt_or_ge x 0 with hx|hx
  · have he : sat =ᶠ[𝓝 x] id :=
      (eventually_lt_nhds hx).mono fun _ hz => left (by linarith)
    rw [he.deriv_eq,deriv_id,abs_one]
    exact le_max_left _ _
  rcases lt_or_ge 1 x with hu|hu
  · have he : sat =ᶠ[𝓝 x] fun _ => 1 :=
      (eventually_gt_nhds hu).mono fun _ hz => right hz.le
    rw [he.deriv_eq,deriv_const',abs_zero]
    exact zero_le_one.trans (le_max_left _ _)
  exact (hK ⟨x,⟨hx,hu⟩,rfl⟩).trans (le_max_right _ _)

def run (A g : ℝ → ℝ) (μ : Measure ℝ) (q : ℝ) := ∫ x, sat (q*A x)*g x ∂μ
def vary (A g : ℝ → ℝ) (μ : Measure ℝ) (q : ℝ) :=
  ∫ x, deriv sat (q*A x)*A x*g x ∂μ

theorem differentiate {μ : Measure ℝ} {A g : ℝ → ℝ} {q : ℝ}
    (hk : MaxSlope K) (hp : ∀ x, 0 < A x) (hc : Measurable A) (hg : Measurable g)
    (hi : Integrable g μ) (hd : Integrable (fun x => A x*g x) μ) (hq : 0 < q) :
    HasDerivAt (run A g μ) (vary A g μ q) q ∧
    |vary A g μ q| ≤ K*(∫ x, |A x*g x| ∂μ) := by
  let F (v x : ℝ) := sat (v*A x)*g x
  let G (v x : ℝ) := deriv sat (v*A x)*A x*g x
  have hm (v : ℝ) : Measurable (F v) :=
    (Readout.sat_cont.measurable.comp (hc.const_mul v)).mul hg
  have hj : Integrable (F q) μ := by
    refine hi.norm.mono' (hm _).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    have hl := limits (mul_pos hq (hp x)).le
    simp only [F,Real.norm_eq_abs,abs_mul,abs_of_nonneg hl.1]
    exact mul_le_of_le_one_left (abs_nonneg _) hl.2
  have hv : Integrable (fun x => K*|A x*g x|) μ := hd.abs.const_mul _
  have he (v x : ℝ) : ‖G v x‖ ≤ K*|A x*g x| := by
    dsimp only [G]
    rw [Real.norm_eq_abs,mul_assoc,abs_mul]
    exact mul_le_mul_of_nonneg_right (hk.2 _) (abs_nonneg _)
  have ht := hasDerivAt_integral_of_dominated_loc_of_deriv_le (s:=univ) (F:=F) (F':=G)
    (bound:=fun x => K*|A x*g x|) univ_mem (Eventually.of_forall fun v =>
      (hm v).aestronglyMeasurable) hj
    ((((sat_jet.measurable.comp (hc.const_mul q)).mul hc).mul hg).aestronglyMeasurable)
    (Eventually.of_forall fun x v _ => he v x) hv (by
      refine Eventually.of_forall fun x v _ => ?_
      simpa only [F,G,id_eq,one_mul,Function.comp_apply] using
        (((sat_deriv (v*A x)).comp v ((hasDerivAt_id v).mul_const (A x))).mul_const (g x)))
  refine ⟨ht.2,?_⟩
  change |∫ x, G q x ∂μ| ≤ _
  rw [← Real.norm_eq_abs,←integral_const_mul]
  exact (norm_integral_le_integral_norm _).trans (integral_mono ht.1.norm hv (he q))
end Wide

#print axioms Wide.max_slope
#print axioms Wide.differentiate
end SixBirdsBH.Singularity.Retirement
