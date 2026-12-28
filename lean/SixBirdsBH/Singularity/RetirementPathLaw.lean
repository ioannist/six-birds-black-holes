import SixBirdsBH.Singularity.RetirementVariation

noncomputable section
namespace SixBirdsBH.Singularity.Retirement
open scoped Topology
open Filter Set MeasureTheory
set_option maxHeartbeats 1100000

namespace Pre
open Real
variable {r t u X : ℝ → ℝ} {s l R L : ℝ}
open Wide
variable {p : Frozen} {b a K : ℝ} {w : Clock} (h : Wide p b)
variable (hw : w.Fits) (hp : Priced p b) (ha : 0 ≤ a) (hk : a < p.k) (hs : MaxSlope K)

theorem charge {E F : ℝ → ℝ} (hsl : s ≤ l)
    (he : ∀ x ∈ Icc s l, 0 < E x)
    (hd : ∀ x ∈ Icc s l, ∃ d : ℝ, d ≤ 0 ∧ HasDerivAt (fun y => log (E y)+F y) d x) :
    E l ≤ E s*exp (F s-F l) := by
  let G := fun x => log (E x)+F x
  have ha : AntitoneOn G (Icc s l) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc s l) ?_ ?_ ?_
    · intro x hx
      obtain ⟨_,_,hh⟩ := hd _ hx
      exact hh.continuousAt.continuousWithinAt
    · intro x hx
      obtain ⟨_,_,hh⟩ := hd _ (interior_subset hx)
      exact hh.differentiableAt.differentiableWithinAt
    intro x hx
    obtain ⟨_,ht,hh⟩ := hd _ (interior_subset hx)
    exact hh.deriv.trans_le ht
  have ht := ha (left_mem_Icc.mpr hsl) (right_mem_Icc.mpr hsl) hsl
  dsimp only [G] at ht
  have hu := exp_le_exp.mpr (by linarith : log (E l) ≤ log (E s) + (F s-F l))
  rwa [exp_add,exp_log (he _ (right_mem_Icc.mpr hsl)),
    exp_log (he _ (left_mem_Icc.mpr hsl))] at hu

theorem finite_slab {E t : ℝ → ℝ} {A T : ℝ} (hsl : s ≤ l)
    (ha : 0 ≤ A) (he : ∀ x ∈ Icc s l, 0 < E x) (ht : t l ≤ T)
    (hd : ∀ x ∈ Icc s l, ∃ e v : ℝ, HasDerivAt E e x ∧ HasDerivAt t v x ∧
      |e| ≤ A * E x * v) :
    E l ≤ E s*exp (A*(T-t s)) := by
  have hh : E l ≤ E s*exp (-A*t s - -A*t l) := by
    refine charge (F:=fun y => -A*t y) hsl he ?_
    intro x hx
    obtain ⟨e,v,h₁,h₂,h₃⟩ := hd x hx
    refine ⟨_,?_,(h₁.log (he x hx).ne').add (h₂.const_mul (-A))⟩
    have hu := (div_le_iff₀ (he x hx)).mpr
      (show e ≤ A*v*E x by linarith only [h₃,le_abs_self e])
    linarith
  exact hh.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (by linarith only [mul_le_mul_of_nonneg_left ht ha])) (he s (left_mem_Icc.mpr hsl)).le)

theorem displacement {r : ℝ → ℝ} {D : ℝ} (hsl : s ≤ l)
    (hd : ∀ x ∈ Icc s l, ∃ v, HasDerivAt r v x ∧ v ≤ D) :
    r l ≤ r s+D*(l-s) := by
  have hh : ∀ x ∈ Icc s l, DifferentiableAt ℝ r x ∧ deriv r x ≤ D := by
    intro x hx
    obtain ⟨v,hv,he⟩ := hd x hx
    exact ⟨hv.differentiableAt,hv.deriv.trans_le he⟩
  rcases hsl.eq_or_lt with he|he
  · simp [he]
  obtain ⟨x,hx,hu⟩ := exists_deriv_eq_slope r he
    (fun x hx => (hh _ hx).1.continuousAt.continuousWithinAt)
    (fun x hx => (hh _ (Ioo_subset_Icc_self hx)).1.differentiableWithinAt)
  have ht := (hh _ (Ioo_subset_Icc_self hx)).2
  rw [hu,div_le_iff₀ (sub_pos.mpr he)] at ht
  linarith
end Pre

#print axioms Pre.charge
#print axioms Pre.finite_slab
#print axioms Pre.displacement
end SixBirdsBH.Singularity.Retirement
