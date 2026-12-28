import SixBirdsBH.Singularity.MatchedSourceSum

noncomputable section
namespace SixBirdsBH.Singularity.MatchedSource
open scoped Matrix BigOperators Topology
open MatchedHistory MatchedHistoryCoframeAndStock Filter Set
set_option maxHeartbeats 1300000

namespace Sphere
variable {W Z M a b c γ r s t R u D : ℝ} {E F : Form}

def angles (γ W D : ℝ) :=
  if γ = 1 then W + Real.sqrt (W*D) else W
def block (r R s t : ℝ) : Form := spherical r R s t
def step (E : Form) (γ : ℝ) := E 0 1 + γ*Real.sqrt (E 0 0*E 1 1)/2

theorem mixed (hw : 0 < W) (hd : 0 ≤ D) :
    0 < angles γ W D ∧ angles γ W D ≤ 2*rate γ W (W+D) := by
  unfold angles rate
  split
  · have h₁ : W ≤ Real.sqrt (W*(W+D)) := by
      nth_rw 1 [← Real.sqrt_sq hw.le]
      apply Real.sqrt_le_sqrt
      nlinarith
    have h₂ : Real.sqrt (W*D) ≤ Real.sqrt (W*(W+D)) :=
      Real.sqrt_le_sqrt (by nlinarith)
    exact ⟨by positivity,by linarith⟩
  · exact ⟨hw,by linarith⟩

/-- Sufficient local source estimates in their original normalization.
D here is the true J/r². -/
theorem full (hc : 0 < c) (hw : 0 < W) (hd : 0 ≤ D) (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    (hr : c*W ≤ r) (hs : c*(W+D) ≤ s) (ht : c*W ≤ t+R)
    (h : Bounds W (W+D) (angles γ W D) a E) (ha : a ≤ c/64) :
    Positive (kinetic nullMetric4D (block r R s t-E) (step (block r R s t-E) γ)) := by
  have hz : 0 < W+D := by positivity
  obtain ⟨hm,hb⟩ := mixed (γ:=γ) hw hd
  have hm' : a*angles γ W D ≤ c*rate γ W (W+D)/32 := by
    linarith only [mul_le_mul_of_nonneg_right ha hm.le,mul_le_mul_of_nonneg_left hb hc.le]
  refine installed r s R t E hc hw hz hg hg' hr hs ht h.hh
    (h.kk.trans ?_) (h.nn.trans ?_) (h.pressure.trans hm') (fun i j => (h.tf i j).trans hm')
    (fun j hj => (h.k _ hj).trans ?_) (fun j hj => (h.n _ hj).trans ?_)
  · linarith only [mul_le_mul_of_nonneg_right (by linarith : a ≤ c/2) hw.le]
  · linarith only [mul_le_mul_of_nonneg_right (by linarith : a ≤ c/2) hz.le]
  · linarith only [mul_le_mul_of_nonneg_right (by linarith : a ≤ c/16) hw.le]
  · unfold root
    linarith only [mul_le_mul_of_nonneg_right (by linarith : a ≤ c/16)
      (Real.sqrt_nonneg ((W+D)*W))]

/-- At the early gap the raw scalar rows have weights W, D,
√(WD). The advance/spatial side can instead use W for all three. -/
theorem gap (hw : 0 < W) (hd : 0 ≤ D) (ha : 0 ≤ a)
    (sym : Eᵀ = E) (h : quarterᵀ*E*quarter = E)
    (hk : |E 0 0| ≤ a*W) (hn : |E 1 1| ≤ a*D)
    (hp : |joint E| ≤ a*Real.sqrt (W*D)) :
    Bounds W (W+D) (angles 1 W D) a E := by
  refine homogeneous ha hw (mixed hw hd).1 sym h hk
    (hn.trans (mul_le_mul_of_nonneg_left (by linarith) ha)) (hp.trans ?_)
  simp only [angles,if_true]
  exact mul_le_mul_of_nonneg_left (by linarith) ha

theorem spatial (hw : 0 < W) (hd : 0 ≤ D) (ha : 0 ≤ a)
    (sym : Eᵀ = E) (h : quarterᵀ*E*quarter = E)
    (hk : |E 0 0| ≤ a*W) (hn : |E 1 1| ≤ a*W) (hp : |joint E| ≤ a*W) :
    Bounds W (W+D) (angles γ W D) a E := by
  refine homogeneous ha hw (mixed hw hd).1 sym h hk
    (hn.trans (mul_le_mul_of_nonneg_left (by linarith) ha)) (hp.trans ?_)
  apply mul_le_mul_of_nonneg_left _ ha
  unfold angles
  split <;> linarith [Real.sqrt_nonneg (W*D)]

end Sphere

#print axioms Sphere.mixed
#print axioms Sphere.full
#print axioms Sphere.gap
#print axioms Sphere.spatial
end SixBirdsBH.Singularity.MatchedSource
