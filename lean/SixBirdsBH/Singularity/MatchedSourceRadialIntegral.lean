import SixBirdsBH.Singularity.MatchedSourceRadialVariables

noncomputable section
namespace SixBirdsBH.Singularity.MatchedSource
open scoped Matrix BigOperators Topology
open MatchedHistory MatchedHistoryCoframeAndStock Filter Set
set_option maxHeartbeats 1300000

namespace Weyl
namespace Radial
def integral (K k r : ℝ) := K/(1+k)*r^(-(1+k))

theorem price {K k r : ℝ} (hK : 0 < K) (hk : 0 < k) (hr : 1 ≤ r) :
    integral K k r ≤ K/(r*r^k) ∧ K/(r*r^k) ≤ K := by
  have hp := zero_lt_one.trans_le hr
  have hi := one_le_mul_of_one_le_of_one_le hr (Real.one_le_rpow hr hk.le)
  unfold integral
  rw [Real.rpow_neg hp.le,Real.rpow_add hp,Real.rpow_one,← div_eq_mul_inv]
  exact ⟨div_le_div_of_nonneg_right (div_le_self hK.le (by linarith)) (by positivity),
    div_le_self hK.le hi⟩

theorem primitive (K : ℝ) {k x : ℝ} (hk : 0 < k) (hx : 0 < x) :
    HasDerivAt (integral K k) (-base K k x) x := by
  have hd := Real.hasDerivAt_rpow_const (x:=x) (p:=-(1+k)) (Or.inl hx.ne')
  refine (hd.const_mul (K/(1+k))).congr_deriv ?_
  unfold base
  rw [Real.rpow_sub hx,Real.rpow_neg hx.le,Real.rpow_add hx,Real.rpow_one]
  field_simp

theorem normalized {K k r : ℝ} {F f : ℝ → ℝ} (hK : 0 < K)
    (hk : 0 < k) (hr : 1 ≤ r) (ht : Tendsto F atTop (𝓝 0))
    (h : ∀ x ≥ r, HasDerivAt F (f x) x ∧ f x ∈ Icc 0 (base K k x)) :
    0 ≤ -F r ∧ -F r ≤ K/(r*r^k) := by
  have hp := zero_lt_one.trans_le hr
  have hm : MonotoneOn F (Ici r) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici _)
      (fun x hx => (h x hx).1.continuousAt.continuousWithinAt)
      (fun x hx => (h x (interior_subset hx)).1.differentiableAt.differentiableWithinAt) ?_
    intro x hx
    obtain ⟨hd,hf⟩ := h x (interior_subset hx)
    exact hd.deriv.symm ▸ hf.1
  let G := fun x => F x + integral K k x
  have hd (x : ℝ) (hx : r ≤ x) : HasDerivAt G (f x + -base K k x) x :=
    (h x hx).1.add (primitive K hk (hp.trans_le hx))
  have hg : AntitoneOn G (Ici r) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici _)
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    have hu : r ≤ x := interior_subset hx
    rw [(hd x hu).deriv]
    linarith only [(h x hu).2.2]
  have hw : Tendsto G atTop (𝓝 0) := by
    simpa only [zero_add,mul_zero] using ht.add
      ((tendsto_rpow_neg_atTop (show 0 < 1+k by positivity)).const_mul (K/(1+k)))
  have hh : r ∈ Ici r := mem_Ici.mpr le_rfl
  have hl : F r ≤ 0 := ge_of_tendsto ht ((eventually_ge_atTop r).mono fun _ hx =>
    hm hh (mem_Ici.mpr hx) hx)
  have hu : 0 ≤ G r := le_of_tendsto hw ((eventually_ge_atTop r).mono fun _ hx =>
    hg hh (mem_Ici.mpr hx) hx)
  unfold G at hu
  exact ⟨neg_nonneg.mpr hl,by linarith only [hu,(price hK hk hr).1]⟩

end Radial
end Weyl

#print axioms Weyl.Radial.price
#print axioms Weyl.Radial.primitive
#print axioms Weyl.Radial.normalized
end SixBirdsBH.Singularity.MatchedSource
