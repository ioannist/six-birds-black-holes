import SixBirdsBH.Singularity.FormationOvershoot

noncomputable section
namespace SixBirdsBH.Singularity.Formation
open scoped NNReal Topology
open Filter Set
set_option maxHeartbeats 1300000

namespace Plant
def rate (B U V b : ℝ) := 1 + (B + b*(U + 2*V))/2
structure Family (p : Plant) where
  B : ℝ
  U : ℝ
  V : ℝ
  B₀ : 0 ≤ B
  U₀ : 0 ≤ U
  V₀ : 0 ≤ V
  held : ∀ t ∈ p.calendar, p.retained t ∈ Icc 0 1 ∧ p.incoming t ∈ Icc 0 1
  lapse : ∀ t ∈ p.calendar, ∀ x ∈ p.tube, ∀ y ∈ p.tube,
    |p.B (t,x)-p.B (t,y)| ≤ B*|x-y|
  diffuse : ∀ x ∈ p.tube, ∀ y ∈ p.tube,
    |2*p.diffuse x/x - 2*p.diffuse y/y| ≤ U*|x-y|
  ball : ∀ x ∈ p.tube, ∀ y ∈ p.tube, |2*p.Q x/x-2*p.Q y/y| ≤ V*|x-y|
namespace Family
variable {p : Plant} {c K t x y : ℝ} (f : Family p)
def J : ℝ≥0 := ⟨rate f.B f.U f.V p.b,by
  have := f.B₀
  have := f.U₀
  have := f.V₀
  unfold rate
  positivity⟩
theorem large : 1 ≤ (f.J:ℝ) := by
  change 1 ≤ rate _ _ _ _
  have := f.B₀
  have := f.U₀
  have := f.V₀
  exact le_add_of_nonneg_right (by positivity)

include f
theorem slow (g : Front p) (ht : t ∈ p.calendar) (hx : x ∈ p.tube) (hy : y ∈ p.tube) :
    |p.C 1 (t,x)-p.C 1 (t,y)| ≤ (f.U+2*f.V)*|x-y| := by
  obtain ⟨⟨hl,hh⟩,⟨hi,hj⟩⟩ := f.held _ ht
  let w := p.incoming t+(1-p.retained t)*p.stock
  have hw : w ∈ Icc (0:ℝ) 2 := by
    have hu := mul_nonneg (sub_nonneg.mpr hh) g.stock.le
    have hv := mul_nonneg hl g.stock.le
    unfold w
    constructor <;> linarith [g.bulk]
  have eq : p.C 1 (t,x)-p.C 1 (t,y) =
      -(p.retained t*(2*p.diffuse x/x-2*p.diffuse y/y)+w*(2*p.Q x/x-2*p.Q y/y)) := by
    simp only [C,M,regular,core,removed,w,div_eq_mul_inv]
    ring
  rw [eq,abs_neg,add_mul f.U,mul_assoc 2 f.V]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul,abs_of_nonneg hl]
    exact (mul_le_of_le_one_left (abs_nonneg _) hh).trans (f.diffuse _ hx _ hy)
  · rw [abs_mul,abs_of_nonneg hw.1]
    exact mul_le_mul hw.2 (f.ball _ hx _ hy) (abs_nonneg _) (by norm_num)

theorem reference (s : Setting p c K) (g : Front p) (ht : t ∈ p.calendar) :
    LipschitzOnWith f.J (p.base t) p.tube := by
  rw [← p.baseline]
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
  have hC := s.positive_C (Or.inr rfl : (1:ℝ) ∈ p.trials c K) ht hx
  have hb := s.lapse _ ht _ hy
  have h₁ : |(p.B (t,x)-p.B (t,y))*p.C 1 (t,x)| ≤ f.B*|x-y| := by
    rw [abs_mul,abs_of_pos hC.1]
    exact (mul_le_of_le_one_right (abs_nonneg _) hC.2).trans (f.lapse _ ht _ hx _ hy)
  have h₂ : |p.B (t,y)*(p.C 1 (t,x)-p.C 1 (t,y))| ≤ p.b*((f.U+2*f.V)*|x-y|) := by
    rw [abs_mul,abs_of_pos (s.low.trans_le hb.1)]
    exact mul_le_mul hb.2 (f.slow g ht hx hy) (abs_nonneg _) p.b.coe_nonneg
  have h := (abs_add_le _ _).trans (add_le_add h₁ h₂)
  rw [Real.dist_eq,Real.dist_eq,G,G,← sub_div,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  change _ ≤ rate _ _ _ _ * _
  rw [div_le_iff₀ (by norm_num)]
  rw [show (p.B (t,x)-p.B (t,y))*p.C 1 (t,x)+p.B (t,y)*(p.C 1 (t,x)-p.C 1 (t,y)) =
    p.B (t,x)*p.C 1 (t,x)-p.B (t,y)*p.C 1 (t,y) by ring] at h
  unfold rate
  linarith only [h,abs_nonneg (x-y)]
end Family

theorem selected {p : Plant} {c K : ℝ} (f : Family p) (s : Setting p c K)
    (g : Front p) (h : Chart p)
    (htime : travel p.L p.l p.a K ≤ 12)
    (herr : error p.b p.L p.l p.total f.J p.a K < 2*p.stock)
    (ha : ∀ r ∈ window, p.B (p.mark,r) ∈ Ico (999/1000:ℝ) 1) :
    ∃ d ∈ Ioo (c*p.a) (K*p.a), ∃ u, p.Track d u ∧
      u p.mark = 2*p.B (p.mark,u p.mark) ∧ u p.mark ∈ Ioo (99/50:ℝ) (101/50) := by
  obtain ⟨ray,H⟩ := h.launch s
  have hs := s.early (H _ s.left)
  have hf := s.late g f.large (fun _ => f.reference s g)
    (H _ s.right) (H _ (Or.inr rfl)) htime herr
  obtain ⟨d,hd,he,hu⟩ := h.crossing s.ordered.le (h.arrival H) hs hf ha
  exact ⟨d,hd,ray d,H d (Or.inl (Ioo_subset_Icc_self hd)),he,hu⟩

end Plant

#print axioms Plant.Family.large
#print axioms Plant.Family.slow
#print axioms Plant.Family.reference
#print axioms Plant.selected
end SixBirdsBH.Singularity.Formation
