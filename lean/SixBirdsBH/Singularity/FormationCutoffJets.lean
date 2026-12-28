import SixBirdsBH.Singularity.FormationMeanSupport

noncomputable section
namespace SixBirdsBH.Singularity.Formation
open scoped NNReal Topology
open Filter Set
set_option maxHeartbeats 1300000

namespace Plant
namespace Source
open MeasureTheory
def standard : ContDiffBump (0:ℝ) := ⟨1,2,by norm_num,by norm_num⟩
def square {c : ℝ} (g : ContDiffBump c) := fun y => g y ^ 2

theorem square_bounds {c x : ℝ} (g : ContDiffBump c) : square g x ∈ Icc (0:ℝ) 1 :=
  ⟨sq_nonneg _,by simpa only [one_pow] using pow_le_pow_left₀ g.nonneg (g.le_one (x:=x)) 2⟩

theorem square_smooth {c : ℝ} (g : ContDiffBump c) : ContDiff ℝ 1 (square g) :=
  (g.contDiff (n:=1)).pow 2

theorem square_price {a b c : ℝ} (g : ContDiffBump c) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x ∈ Icc a b, |deriv (square g) x| ≤ C := by
  obtain ⟨L,hl⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s:=Icc a b) ((square_smooth g).continuous_deriv le_rfl).continuousOn
  exact ⟨max 1 L,le_max_left _ _,fun x hx =>
    (by simpa only [Real.norm_eq_abs] using hl x hx : |deriv (square g) x| ≤ L).trans
      (le_max_right _ _)⟩

def CutoffBounds (C : ℝ) :=
  1 ≤ C ∧ (∀ r ∈ window, |deriv (square shoulderBand) r| ≤ C) ∧
  ∀ v ∈ Icc (-2:ℝ) 2, |deriv (square standard) v| ≤ C

theorem cutoff_bounds : ∃ C, CutoffBounds C := by
  obtain ⟨L,hL,hl⟩ := square_price (a:=99/50) (b:=101/50) shoulderBand
  obtain ⟨N,_,hn⟩ := square_price (a:=-2) (b:=2) standard
  exact ⟨max L N,hL.trans (le_max_left _ _),
    fun r hr => (hl _ hr).trans (le_max_left _ _),fun v hv => (hn _ hv).trans (le_max_right _ _)⟩

theorem flat_eq {η : ℝ} (h : Width η) (t x : ℝ) :
    square (flat t h) x = square standard ((x-t)/η) := by
  rw [square,square,ContDiffBump.apply,ContDiffBump.apply]
  simp only [flat,standard,smul_eq_mul,one_div,inv_one,one_mul,sub_zero,div_one]
  rw [mul_div_cancel_right₀ _ h.pos.ne',div_eq_inv_mul]

theorem cap_price {η C t x : ℝ} (h : Width η) (hb : CutoffBounds C)
    (ht : dist x t ≤ 2*η) :
    ∃ d : ℝ, |d| ≤ C/η ∧ HasDerivAt (square (flat t h)) d x := by
  let z := (x-t)/η
  have he := h.pos
  have hz : z ∈ Icc (-2:ℝ) 2 := by
    rw [Real.dist_eq,abs_le] at ht
    exact ⟨(le_div_iff₀ he).mpr (by linarith [ht.1]),(div_le_iff₀ he).mpr ht.2⟩
  have hd := ((square_smooth standard).differentiable one_ne_zero z).hasDerivAt
  have hh := hd.comp x (((hasDerivAt_id' x).sub_const t).div_const η)
  refine ⟨_,?_,hh.congr_of_eventuallyEq (Eventually.of_forall (flat_eq h t))⟩
  rw [← mul_div_assoc,mul_one,abs_div,abs_of_pos he]
  exact div_le_div_of_nonneg_right (hb.2.2 z hz) he.le

end Source
end Plant

#print axioms Plant.Source.square_bounds
#print axioms Plant.Source.square_smooth
#print axioms Plant.Source.square_price
#print axioms Plant.Source.cutoff_bounds
#print axioms Plant.Source.flat_eq
#print axioms Plant.Source.cap_price
end SixBirdsBH.Singularity.Formation
