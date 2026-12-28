import SixBirdsBH.Singularity.MatchedSourceForming

noncomputable section
namespace SixBirdsBH.Singularity.MatchedSource
open scoped Matrix BigOperators Topology
open MatchedHistory MatchedHistoryCoframeAndStock Filter Set
set_option maxHeartbeats 1300000

namespace Pulse
open Sphere
variable {c C m z h k n f r R s t : ℝ} {S A H E : Form}

theorem finite_box {u w : ℝ} (hw : 0 < w) (hu : 0 ≤ u) (hs : Eᵀ = E)
    (he : ∀ i j, |E i j| ≤ u*w/2) : Bounds w w w u E := by
  have hn := mul_nonneg hu hw.le
  have row (i j) := abs_le.mp (he i j)
  refine ⟨hu,hs,(he _ _).trans (by linarith),(he _ _).trans (by linarith),?_,?_,
    fun i _ => (he _ _).trans (by linarith),?_⟩
  · rw [joint,alAngularTrace]
    apply abs_le.mpr
    constructor <;> linarith only [row 0 1,row 2 2,row 3 3]
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [alAnisotropy,alAngularTrace,abs_le] <;>
      constructor <;> linarith only [hn,row 2 2,row 2 3,row 3 2,row 3 3]
  · intro i _
    rw [root,Real.sqrt_mul_self hw.le]
    exact (he _ _).trans (by linarith)

/-- In an auxiliary null frame, A is the physical Ricci form.
H denotes the physical Hessian of F plus g_J □F/2. The two
identifications are the conformal Ricci formula and the on-shell
trace-reversed mean stress with the cancelling current. -/
structure Forming (A S : Form) (f r R s t c C m z h k n : ℝ) where
  H : Form
  E : Form
  conformal : 0 < f
  stock : 0 < m
  lapse : 0 < z
  pad : 0 < h
  factor : 0 < c
  small : 6*C^2*(z*m) ≤ c
  shoulder : 6*C^2*z ≤ c*h
  v : |k| ≤ C/h
  ρ : |n| ≤ C*(z*m)
  kk : c*m/width m z h ≤ r
  nn : c*(z*m) ≤ s
  ang : c*m ≤ t+R
  ricci : block r R s t = A - f⁻¹ • H + dust k n
  terms : S = (1-f) • A + H + f • E
  sym : Eᵀ = E
  extra : ∀ i j, |E i j| ≤ c/128 * least m z h/2

theorem Forming.real (g : Forming A S f r R s t c C m z h k n) :
    let a := block r R s t - dust k n - g.E
    Positive (kinetic (f⁻¹ • nullMetric4D) (A-S) (f^2*a 0 1)) := by
  intro a
  have hw := (reserve g.stock g.lapse g.pad g.factor g.small g.shoulder g.v g.ρ
    g.kk g.nn g.ang).1
  have hx := drive g.stock g.lapse g.pad g.factor g.small g.shoulder g.v g.ρ
    g.kk g.nn g.ang (finite_box hw (div_nonneg g.factor.le (by norm_num)) g.sym g.extra)
  have he : A-S = f • a := by
    conv_lhs => rw [g.terms]
    dsimp only [a]
    rw [g.ricci,add_sub_cancel_right,smul_sub,smul_sub,smul_inv_smul₀ g.conformal.ne']
    module
  rw [he,kinetic,smul_smul,show f^2*a 0 1*f⁻¹ = f*a 0 1 by
      have hf := g.conformal; field_simp,← smul_smul,← smul_add]
  intro v hv
  rw [Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul]
  exact mul_pos g.conformal (hx v hv)
end Pulse

#print axioms Pulse.finite_box
#print axioms Pulse.Forming.real
end SixBirdsBH.Singularity.MatchedSource
