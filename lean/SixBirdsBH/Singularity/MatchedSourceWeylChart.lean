import SixBirdsBH.Singularity.MatchedSourceAbsorption

noncomputable section
namespace SixBirdsBH.Singularity.MatchedSource
open scoped Matrix BigOperators Topology
open MatchedHistory MatchedHistoryCoframeAndStock Filter Set
set_option maxHeartbeats 1300000

namespace Weyl

def ratio (u c d y : ℝ) := 1-u*(2*c*y+3*d*y^2)
def compactness (m y : ℝ) := 1-2*m*y
def measured (ρ C q E a b y : ℝ) := ρ/2*(1-C*q^2)-q*E*(a+b*y)
def rate (ρ C q E a b y Cv qv Ev H ν yv : ℝ) :=
  -(ρ/2)*(Cv*q^2+C*2*q*qv) - ((qv*E+q*Ev)*(a+b*y)+q*E*(-H+(2*a-ν)*y+b*yv))

/-- The area transform r = x Ω and its radial derivative J.
The seed inverse lapse E is evaluated at x. -/
theorem chart {ρ x c d m E a b : ℝ} (hρ : 0 < ρ) (hx : 0 < x)
    (hr : ρ = x*(1+c/x^2+d/x^3)) :
    let Ω := 1+c/x^2+d/x^3
    let J := 1-c/x^2-2*d/x^3
    let y := x⁻¹
    let C := 1-2*m/x
    let rv := a/x+b/x^2
    J/Ω = ratio ρ⁻¹ c d y ∧
    ρ/2*(1-(C*J^2+2*E*rv*J)/Ω^2) =
      measured ρ (compactness m y) (ratio ρ⁻¹ c d y) E a b y := by
  intro Ω J y C rv
  have ho : 0 < Ω := pos_of_mul_pos_right (show 0 < x*Ω from hr ▸ hρ) hx.le
  have he : J/Ω = ratio ρ⁻¹ c d y := by
    change ρ = x*Ω at hr
    rw [hr]
    unfold ratio y
    field_simp
    unfold Ω J
    field_simp
    ring
  refine ⟨he,?_⟩
  rw [← he]
  change ρ = x*Ω at hr
  rw [hr]
  unfold measured C compactness rv y
  field_simp
  ring

/-- Actual differentiation at fixed area. a=c', b=d' and
a'=-H, b'=2a-ν on the same incoming history. -/
theorem fixed {ρ v H ν Cv qv Ev yv : ℝ}
    {C q E a b y : ℝ → ℝ}
    (hc : HasDerivAt C Cv v) (hq : HasDerivAt q qv v)
    (he : HasDerivAt E Ev v) (ha : HasDerivAt a (-H) v)
    (hb : HasDerivAt b (2*a v-ν) v) (hy : HasDerivAt y yv v) :
    HasDerivAt (fun z => measured ρ (C z) (q z) (E z) (a z) (b z) (y z))
      (rate ρ (C v) (q v) (E v) (a v) (b v) (y v) Cv qv Ev H ν yv) v := by
  have hh := ((((hc.mul (hq.pow 2)).const_sub 1).const_mul (ρ/2))).sub
    ((hq.mul he).mul (ha.add (hb.mul hy)))
  refine hh.congr_deriv ?_
  unfold rate
  norm_num
  ring

end Weyl

#print axioms Weyl.chart
#print axioms Weyl.fixed
end SixBirdsBH.Singularity.MatchedSource
