import SixBirdsBH.Singularity.MatchedSourceOverlap

noncomputable section
namespace SixBirdsBH.Singularity.MatchedSource
open scoped Matrix BigOperators Topology
open MatchedHistory MatchedHistoryCoframeAndStock Filter Set
set_option maxHeartbeats 1300000

variable {c r s t d Y : ℝ}

def splitRoot (d Y : ℝ) := Real.sqrt (d^2-Y^2)

theorem splitRoot_sq (h : |Y| < d) :
    0 < splitRoot d Y ∧ splitRoot d Y ^ 2 = d ^ 2 - Y ^ 2 := by
  have hp := lt_of_le_of_lt (abs_nonneg _) h
  have hh : 0 < d^2-Y^2 := by nlinarith [sq_abs Y,mul_pos (sub_pos.mpr h) (add_pos_of_pos_of_nonneg hp (abs_nonneg Y))]
  exact ⟨Real.sqrt_pos.mpr hh,Real.sq_sqrt hh.le⟩

theorem outer_edge (h : |Y| < d) (x y : ℝ) :
    0 ≤ (d-splitRoot d Y)*x^2 + 2*Y*x*y + (d+splitRoot d Y)*y^2 := by
  obtain ⟨h0,hs⟩ := splitRoot_sq h
  have hp := lt_of_le_of_lt (abs_nonneg _) h
  apply nonneg_of_mul_nonneg_left _ (add_pos hp h0)
  rw [show ((d-splitRoot d Y)*x^2 + 2*Y*x*y + (d+splitRoot d Y)*y^2) *
      (d+splitRoot d Y) = (Y*x+(d+splitRoot d Y)*y)^2 by
    linear_combination -x^2 * hs]
  exact sq_nonneg _

theorem edge_loss (h : |Y| < d) (hy : Y^2 ≤ c*d/4) : d-splitRoot d Y ≤ c/4 := by
  obtain ⟨h0,hs⟩ := splitRoot_sq h
  have hp := lt_of_le_of_lt (abs_nonneg _) h
  have hu : splitRoot d Y ≤ d := by nlinarith [sq_nonneg Y]
  apply le_of_mul_le_mul_right _ hp
  nlinarith [mul_nonneg h0.le (sub_nonneg.mpr hu)]

def eta : Form := !![-1,0,0,0;0,1,0,0;0,0,1,0;0,0,0,1]
def spherical (r Y s t : ℝ) : Form := !![r,Y,0,0;Y,s,0,0;0,0,t,0;0,0,0,t]
def upper (r Y s c : ℝ) := (r-s)/2 + splitRoot ((r+s)/2-c/2) Y

/-- Curved train (3), including the matching annulus. A bound on
the actual mixed flux is required even if both null sums are large. -/
theorem train (hc : 0 < c) (hr : |Y| < (r+s)/2-c/2)
    (hy : Y^2 ≤ c*((r+s)/2-c/2)/4) (ha : 3*c/2 ≤ r+t) (v : Vec) :
    c/2 * dotProduct v v ≤ test (kinetic eta (spherical r Y s t) (upper r Y s c)) v := by
  have ht : c/2 ≤ t+upper r Y s c := by unfold upper; linarith [edge_loss hr hy]
  have hl := outer_edge hr (v 0) (v 1)
  have he := mul_le_mul_of_nonneg_right ht (sq_nonneg (v 2))
  have hf := mul_le_mul_of_nonneg_right ht (sq_nonneg (v 3))
  simp [kinetic,test,Matrix.mulVec,eta,spherical,dotProduct,Fin.sum_univ_succ]
  unfold upper at *
  linarith only [hl,he,hf]

#print axioms splitRoot_sq
#print axioms outer_edge
#print axioms edge_loss
#print axioms train
end SixBirdsBH.Singularity.MatchedSource
