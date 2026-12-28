import SixBirdsBH.Replica.Gravitational.HawkingSpectralRatios

noncomputable section
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology
namespace SixBirdsBH.Replica.Gravitational.TimedDrops
set_option maxHeartbeats 1300000

/-- The first occupation factor has strictly positive recoil at every
positive physical drop. -/
theorem recoils {Φ u x : ℝ} (hΦ : 0 < Φ) (hx : 0 < x) (hxu : x < u) :
    emissionBose (2*Real.pi*x) <
      emissionBose (4*Real.pi*Φ/u*recoilFrequency Φ u x) := by
  have hu := hx.trans hxu
  have hp : 0 < recoilFrequency Φ u x := by
    have hh : 0 < 2*u-x := by linarith
    unfold recoilFrequency
    positivity
  have hs : 4*Real.pi*Φ/u*recoilFrequency Φ u x < 2*Real.pi*x :=
    lt_of_lt_of_eq (lt_add_of_pos_right _ (by positivity)) (emission_recoil_identity Φ u x hΦ hu)
  exact one_div_lt_one_div_of_lt
    (sub_pos.2 (Real.one_lt_exp_iff.2 (by positivity))) (sub_lt_sub_right (Real.exp_lt_exp.2 hs) _)

theorem second_occupation {u x : ℝ} (hu : 1 ≤ u) (hx : x < u) :
    let z := 2*Real.pi*(2*u-x)
    Real.exp (-z) ≤ emissionBose z ∧ emissionBose z ≤ 2*Real.exp (-z) := by
  let z := 2*Real.pi*(2*u-x)
  have hz : 1 ≤ z := by
    have hp : 1 ≤ 2*u-x := by linarith
    exact one_le_mul_of_one_le_of_one_le (by linarith [Real.pi_gt_three]) hp
  have h₂ : 2 ≤ Real.exp z := by linarith [Real.add_one_le_exp z]
  have h₁ : 0 < Real.exp z-1 := by linarith
  change Real.exp (-z) ≤ emissionBose z ∧ emissionBose z ≤ 2*Real.exp (-z)
  rw [Real.exp_neg,emissionBose,← one_div,← div_eq_mul_one_div]
  exact ⟨one_div_le_one_div_of_le h₁ (by linarith),(div_le_div_iff₀ h₁ (Real.exp_pos _)).2
    (by linarith)⟩

theorem bath_window {Φ Ω u x₀ x : ℝ} (hΦ : 0 < Φ) (hΩ : 0 < Ω) (hx₀ : 0 < x₀)
    (hx : x₀ ≤ x) (hxu : x < u) :
    |emissionBath Ω (recoilFrequency Φ u x) - 1| ≤ 4*Φ*Ω/(u*x) ∧
    4*Φ*Ω/(u*x) ≤ 4*Φ*Ω/(u*x₀) := by
  have hp := hx₀.trans_le hx
  have hu := hp.trans hxu
  have hb := HawkingRate.bath hΦ hΩ hp hxu
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.2 hb.2.1)]
  refine ⟨(le_div_iff₀' (by positivity)).2 hb.2.2,?_⟩
  gcongr

/-- At each finite u even arbitrarily small positive windows contain
drops where the bath differs from one by at least one half. -/
theorem infrared {Φ Ω u δ : ℝ} (hΦ : 0 < Φ) (hΩ : 0 < Ω) (hu : 0 < u) (hd : 0 < δ) :
    ∃ x ∈ Ioo 0 (min u δ), 1/2 ≤ |emissionBath Ω (recoilFrequency Φ u x)-1| := by
  obtain ⟨x,hx,hlt⟩ := exists_between (by positivity : 0 < min (min u δ) (2*Φ*Ω/u))
  obtain ⟨hh,h'⟩ := lt_min_iff.1 hlt
  have hr : recoilFrequency Φ u x ≤ Ω := by
    rw [recoilFrequency,div_le_iff₀ (by positivity)]
    nlinarith [(lt_div_iff₀ hu).1 h']
  have hm := max_le hr hΩ.le
  have hp := le_max_right (recoilFrequency Φ u x) 0
  have hJ : emissionBath Ω (recoilFrequency Φ u x) ≤ 1/2 :=
    (div_le_iff₀ (by positivity : 0 < Ω+max (recoilFrequency Φ u x) 0)).2 (by linarith)
  exact ⟨x, ⟨hx,hh⟩,le_trans (by linarith) (neg_le_abs _)⟩

#print axioms recoils
#print axioms second_occupation
#print axioms bath_window
#print axioms infrared
end SixBirdsBH.Replica.Gravitational.TimedDrops
