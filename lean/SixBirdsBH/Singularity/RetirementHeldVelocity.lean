import SixBirdsBH.Singularity.RetirementHeldEnergy

noncomputable section
namespace SixBirdsBH.Singularity.Retirement
open scoped Topology
open Filter Set MeasureTheory
set_option maxHeartbeats 1100000

namespace Held
open Real Wide
variable {p : Frozen} {b r a u K : ℝ} {w : Clock} (h : Wide p b)
variable (hw : w.Fits) (hp : Priced p b) (ha : 0 ≤ a) (hk : a < p.k) (hs : MaxSlope K)
variable {j : Core} {P : ℝ} (hj : j.Regular b) (hb : j.Bound b P)

theorem scaled_cone {c v g e : ℝ} (hc : c ∈ Icc (1/2:ℝ) 2)
    (hg : 0 ≤ g) (ht : v^2/c+g ≤ e^2) : (v/2)^2/1+g/4 ≤ e^2 := by
  have hh : 0 < c := lt_of_lt_of_le (by norm_num) hc.1
  have hv := div_le_div_of_nonneg_left (sq_nonneg v) hh hc.2
  linarith only [ht,hg,hv,sq_nonneg v]

include h hw hp ha hk hs hb in
theorem velocity {d s t : ℝ} (hst : s ≤ t) (γ : Travel j p b a w d s t)
    (hu : ∀ x ∈ Icc s t, Ready w P (γ.U x)) :
    let E₁ := maxEn p b a K P w (γ.E s) (γ.U s)
    γ.U s ≤ γ.U t ∧ γ.E t ≤ E₁ ∧
    γ.v t^2+γ.g t ≤ 4*(E₁/lowN p b P)^2 ∧
    |γ.T t| ≤ ((lowN p b P)⁻¹ + 2*highD p b P)*(E₁/lowN p b P) := by
  intro E₁
  obtain ⟨hl,he⟩ := energy h hw hp ha hk hs hb hst γ hu
  have ht := right_mem_Icc.mpr hst
  obtain ⟨hn,hd⟩ := metric h hw hb a d (hu t ht) (γ.radius t ht)
  have hc := (uniform h hw hb a (hu t ht) (γ.radius t ht)).2
  have hh := (positive p b P).2
  have hm : 0 ≤ highD p b P := add_nonneg (inv_nonneg.mpr hh.le) zero_le_one
  have hD : |2*shift j p b a w d (γ.R t) (γ.U t)| ≤ 2*highD p b P := by
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact mul_le_mul_of_nonneg_left hd (by norm_num)
  have hv := late_geodesic_coordinate_velocity_bound (tDot:=γ.T t) hh hn
    (show (1:ℝ) ∈ Ioc 0 1 from ⟨zero_lt_one,le_rfl⟩) hD (γ.future t ht) (γ.pair t ht)
    (by rw [γ.time t ht]; ring) (div_nonneg (γ.angular t ht) (by norm_num : (0:ℝ) ≤ 4))
    (scaled_cone hc (γ.angular t ht) (γ.causal t ht))
  have hz : 0 < γ.E t := (γ.pair t ht).symm ▸ mul_pos (hh.trans_le hn) (γ.future t ht)
  have hj : γ.E t/lowN p b P ≤ E₁/lowN p b P := div_le_div_of_nonneg_right he hh.le
  refine ⟨hl,he,?_,hv.2.trans (mul_le_mul_of_nonneg_left hj (by positivity))⟩
  have hf := hv.1.trans (pow_le_pow_left₀ (div_pos hz hh).le hj 2)
  linarith only [hf]

include h hw hp ha hk hj in
theorem installed :
    ∃ K P U, ∀ d s t : ℝ, s ≤ t → ∀ γ : Travel j p b a w d s t,
      (∀ x ∈ Icc s t, U ≤ γ.U x) →
      let E₁ := maxEn p b a K P w (γ.E s) (γ.U s)
      γ.U s ≤ γ.U t ∧ γ.E t ≤ E₁ ∧
      γ.v t^2+γ.g t ≤ 4*(E₁/lowN p b P)^2 ∧
      |γ.T t| ≤ ((lowN p b P)⁻¹ + 2*highD p b P)*(E₁/lowN p b P) := by
  obtain ⟨K,hK⟩ := max_slope
  obtain ⟨P,hP⟩ := j.price hj
  obtain ⟨U,hU⟩ := (ready w P).exists
  exact ⟨K,P,U,fun d s t hst γ hu => velocity h hw hp ha hk hK hP hst γ
    (fun x hx => hU _ (hu x hx))⟩
end Held

#print axioms Held.scaled_cone
#print axioms Held.velocity
#print axioms Held.installed
end SixBirdsBH.Singularity.Retirement
