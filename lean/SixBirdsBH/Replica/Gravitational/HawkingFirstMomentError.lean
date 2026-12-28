import SixBirdsBH.Replica.Gravitational.HawkingSpectralRatios

/-! No excluded infrared interval. Multiplying by the drop before
comparing the bath keeps the error integrable down to zero. -/
noncomputable section
open Filter MeasureTheory Set Topology
namespace SixBirdsBH.Replica.Gravitational.HawkingRate
set_option maxHeartbeats 1500000


theorem product {P R J u x A : ℝ} (hu : 0 < u) (hx : 0 < x) (hA : 0 ≤ A)
    (hp : 0 ≤ P ∧ 1-4*(x/u) ≤ P ∧ P ≤ 1+1/u)
    (hr : 0 ≤ R ∧ R ≤ 1 ∧ u * (1-R) ≤ 1+x)
    (hj : 0 ≤ J ∧ J ≤ 1 ∧ u*x*(1-J) ≤ A) :
    u*x*|P*R*J-1| ≤ 5*x^2+x+A := by
  obtain ⟨hp0,hp1,hp2⟩ := hp
  obtain ⟨hr0,hr1,hr2⟩ := hr
  obtain ⟨hj0,hj1,hj2⟩ := hj
  have he : u*x*(4*(x/u)) = 4*x^2 := by field_simp
  have hRJ : R*J ≤ 1 := (mul_le_of_le_one_right hr0 hj1).trans hr1
  have h1 : 1-P*R*J ≤ 4*(x/u)+(1-R)+(1-J) := by
    linarith [mul_le_mul_of_nonneg_right hp1 (mul_nonneg hr0 hj0),
      mul_le_mul_of_nonneg_left hRJ (show 0 ≤ 4*(x/u) by positivity),
      mul_nonneg (sub_nonneg.mpr hr1) (sub_nonneg.mpr hj1)]
  have h2 : P*R*J ≤ 1+1/u := by
    rw [mul_assoc]
    exact (mul_le_of_le_one_right hp0 hRJ).trans hp2
  rw [← abs_of_pos (mul_pos hu hx),← abs_mul,abs_le]
  constructor
  · linarith [mul_le_mul_of_nonneg_left h1 (mul_pos hu hx).le,
      mul_le_mul_of_nonneg_left hr2 hx.le]
  · have hi : u*x*(1/u) = x := by field_simp
    linarith [mul_le_mul_of_nonneg_left h2 (mul_pos hu hx).le,sq_nonneg x]

theorem pointwise {g Φ Ω u x : ℝ}
    (hg : 0 < g) (hΦ : 0 < Φ) (hΩ : 0 < Ω) (hu : 1 ≤ u) (hx : 0 < x) :
    u * |x * normalizedDropRate g Φ Ω u x - x * limitingBoseDrop x| ≤
      (5*x^2+x+4*Φ*Ω)*limitingBoseDrop x := by
  have hp := zero_lt_one.trans_le hu
  have hb : 0 < limitingBoseDrop x := by
    have hh := den_pos hx
    unfold limitingBoseDrop emissionBose
    change 0 < _ * (1 / den x)
    positivity
  by_cases ht : x < u
  · rw [normalized hg hx ht]
    have h := product hp hx (by positivity : 0 ≤ 4*Φ*Ω) (polynomial hu hx ht)
      (second hx ht) (bath hΦ hΩ hx ht)
    rw [mul_left_comm x (limitingBoseDrop x),mul_comm x (limitingBoseDrop x),
      ← mul_sub,← mul_sub_one,abs_mul,abs_mul,abs_of_pos hb,abs_of_pos hx]
    exact (by linarith [mul_le_mul_of_nonneg_right h hb.le])
  · have hz : normalizedDropRate g Φ Ω u x = 0 := by
      simp [normalizedDropRate,sourceDropRate,ht]
    rw [hz,mul_zero,zero_sub,abs_neg,abs_of_pos (mul_pos hx hb),← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hb.le
    nlinarith [mul_le_mul_of_nonneg_right (le_of_not_gt ht) hx.le,mul_pos hΦ hΩ]

def C₁ (Φ Ω : ℝ) :=
  5*limitingEmissionMoment 2 + limitingEmissionMoment 1 + 4*Φ*Ω*limitingEmissionMoment 0

theorem positive {Φ Ω : ℝ} (hΦ : 0 < Φ) (hΩ : 0 < Ω) : 0 < C₁ Φ Ω := by
  unfold C₁
  have := limiting_emission_moment_pos 1
  rw [bose_drop_second_moment,bose_drop_total_moment]
  positivity

#print axioms product
#print axioms pointwise
#print axioms positive
end SixBirdsBH.Replica.Gravitational.HawkingRate
