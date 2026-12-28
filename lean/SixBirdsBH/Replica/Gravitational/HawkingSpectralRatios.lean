import SixBirdsBH.Replica.Gravitational.HawkingDropKernel
import Mathlib.Analysis.Real.Pi.Bounds

/-! First-moment errors on the original recoil kernel. -/
noncomputable section
open Filter MeasureTheory Set Topology
namespace SixBirdsBH.Replica.Gravitational.HawkingRate
set_option maxHeartbeats 1500000


def poly (u x : ℝ) :=
  (1-x/u) * ((2-x/u)/2) * (((2-x/u)/2)^2 + (u⁻¹/2)^2)

def den (x : ℝ) := Real.exp (2*Real.pi*x) - 1
def ratio (u x : ℝ) := 1 - den x / den (2*u-x)

theorem den_pos {x : ℝ} (hx : 0 < x) : 0 < den x :=
  sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))

theorem polynomial {u x : ℝ} (hu : 1 ≤ u) (hx : 0 < x) (hxu : x < u) :
    0 ≤ poly u x ∧ 1-4*(x/u) ≤ poly u x ∧ poly u x ≤ 1+1/u := by
  have hp := zero_lt_one.trans_le hu
  have h : x/u < 1 := (div_lt_one hp).2 hxu
  have h0 : 0 ≤ x/u := by positivity
  have hs : 0 ≤ 1-x/u := by linarith
  have hr : 1-x/u ≤ (2-x/u)/2 := by linarith
  have hf : 0 ≤ (2-x/u)/2 := hs.trans hr
  have he : (2-x/u)/2 ≤ 1 := by linarith
  have hi := inv_le_one_of_one_le₀ hu
  have ha : (u⁻¹/2)^2 ≤ 1/u := by
    rw [one_div]
    nlinarith [inv_pos.2 hp]
  unfold poly
  refine ⟨by positivity,?_,?_⟩
  · calc
      _ ≤ (1-x/u)^4 := by
        have hsq := sq_nonneg ((1-x/u)^2-1)
        nlinarith only [hsq,sq_nonneg (x/u)]
      _ = (1-x/u)*(1-x/u)*((1-x/u)^2+0) := by ring
      _ ≤ _ := by gcongr; exact sq_nonneg _
  · calc
      _ ≤ (1:ℝ)*1*(1^2+1/u) := by gcongr; linarith
      _ = _ := by ring

theorem second {u x : ℝ} (hx : 0 < x) (hxu : x < u) :
    0 ≤ ratio u x ∧ ratio u x ≤ 1 ∧ u * (1-ratio u x) ≤ 1+x := by
  have hx' := den_pos hx
  have hy : 0 < den (2*u-x) := den_pos (by linarith)
  have he : 1+(u-x) ≤ Real.exp (4*Real.pi*(u-x)) := by
    have hh := mul_le_mul_of_nonneg_right (show 1 ≤ 4*Real.pi by linarith [Real.pi_gt_three])
      (sub_nonneg.mpr hxu.le)
    linarith [Real.add_one_le_exp (4*Real.pi*(u-x))]
  have hs : (1+(u-x)) * den x ≤ den (2*u-x) := by
    unfold den
    rw [show 2*Real.pi*(2*u-x) = 4*Real.pi*(u-x)+2*Real.pi*x by ring,Real.exp_add]
    linarith [mul_le_mul_of_nonneg_right he (Real.exp_pos (2*Real.pi*x)).le]
  have hden : den x ≤ den (2*u-x) := by nlinarith
  unfold ratio
  refine ⟨sub_nonneg.2 ((div_le_one hy).2 hden),sub_le_self _ (by positivity),?_⟩
  rw [sub_sub_cancel,← mul_div_assoc,div_le_iff₀ hy]
  linarith [mul_le_mul_of_nonneg_left hden hx.le]

theorem bath {Φ Ω u x : ℝ} (hΦ : 0 < Φ) (hΩ : 0 < Ω) (hx : 0 < x) (hxu : x < u) :
    let J := emissionBath Ω (recoilFrequency Φ u x)
    0 ≤ J ∧ J ≤ 1 ∧ u*x*(1-J) ≤ 4*Φ*Ω := by
  have hp : 0 < recoilFrequency Φ u x := by
    have h : 0 < 2*u-x := by linarith
    unfold recoilFrequency
    positivity
  have hq : u*x ≤ 4*Φ*recoilFrequency Φ u x := by
    unfold recoilFrequency
    field_simp
    nlinarith
  dsimp only [emissionBath]
  rw [max_eq_left hp.le]
  have hd := add_pos hΩ hp
  refine ⟨by positivity,(div_le_one hd).2 (by linarith),?_⟩
  rw [show 1 - recoilFrequency Φ u x / (Ω+recoilFrequency Φ u x) =
    Ω / (Ω+recoilFrequency Φ u x) by field_simp; ring,← mul_div_assoc,div_le_iff₀ hd]
  linarith [mul_le_mul_of_nonneg_right hq hΩ.le,show 0 ≤ 4*Φ*Ω^2 by positivity]

theorem normalized {g Φ Ω u x : ℝ} (hg : 0 < g) (hx : 0 < x) (hxu : x < u) :
    normalizedDropRate g Φ Ω u x =
      limitingBoseDrop x * (poly u x * ratio u x * emissionBath Ω (recoilFrequency Φ u x)) := by
  have hp := hx.trans hxu
  have hx' := den_pos hx
  have hy : 0 < den (2*u-x) := den_pos (by linarith)
  rw [normalizedDropRate,emission_source_drop_density g Φ Ω u x hx hxu]
  unfold limitingBoseDrop poly ratio emissionBose
  change _ * (1 / den x - 1 / den (2*u-x)) * _ / _ =
    _ * (1 / den x) * _
  field_simp
  ring

#print axioms den_pos
#print axioms polynomial
#print axioms second
#print axioms bath
#print axioms normalized
end SixBirdsBH.Replica.Gravitational.HawkingRate
