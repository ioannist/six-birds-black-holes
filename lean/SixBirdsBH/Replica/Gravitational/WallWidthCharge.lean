import SixBirdsBH.Replica.Gravitational.WallWidthAligned

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.WallInverse
open Filter MeasureTheory MeasureTheory.Measure Set Real
open scoped ENNReal Topology Interval
set_option maxHeartbeats 650000

open BohrThermalEmissionContinuumReturn BohrBeyEquilibrium BohrSpectralQuantiles
variable {lam b₀ B R x y z S K A L m a c t J : ℝ} (hl : 0 < lam) (h₀ : 0 < b₀)
variable {d : ℕ} {X Y : Fin d → ℝ}

variable (hm : 0 < m) (hf : ∀ x, |x| ≤ bohrRawRadius lam → m ≤ bohrRawQProfile lam x)
variable (hx : |x| ≤ bohrRawRadius lam) (hy : |y| ≤ bohrRawRadius lam)

variable {j : ℕ} {u v : Fin d}
variable {C : Type*} {E : C → Type*} {σ : (Σ k, E k) ≃ Fin d}

variable (p : Tags) (hΦ : 0 < p.Φ) (hd : 0 < d)
variable {vD : ℕ → ℝ → ℝ} (hv : driftSmall lam vD)

open Joint
variable {M Ω D r δ T : ℝ} (hM : 0 ≤ M) (hB : 0 ≤ B) (ho : 0 < Ω)

include hM hB ho

theorem bad_cost (hK : K ≤ D) (hD : 1 ≤ D) (hT : 0 ≤ T) :
    scaleCost M B Ω T K / D ≤ scaleCost M B Ω T 1 := by
  have h := zero_lt_one.trans_le hD
  rw [div_le_iff₀ h]
  unfold scaleCost
  have ht := mul_le_mul_of_nonneg_right hK (sq_nonneg (T/Ω))
  have hu := le_mul_of_one_le_left (show 0 ≤ T/Ω by positivity) hD
  rw [mul_assoc ((1+M)*B)]
  exact mul_le_mul_of_nonneg_left (by linarith only [ht,hu]) (by positivity)

theorem twice_bad (hK : K ≤ D) (hk : 0 ≤ K) (hD : 1 ≤ D) (hT : 0 ≤ T)
    (hδ : 0 ≤ δ) :
    twiceBill D M B Ω T K r ≤ twiceBill D M B Ω δ K r +
      scaleCost M (B*8705) Ω T 1 := by
  have he := bad_cost hM (by positivity : 0 ≤ B*8705) ho hK hD hT
  have hh : 0 ≤ scaleCost M (B*8705) Ω δ K / D := by
    have := zero_lt_one.trans_le hD
    unfold scaleCost; positivity
  unfold twiceBill
  linarith only [he,hh]

#print axioms bad_cost
#print axioms twice_bad
end SixBirdsBH.Replica.Gravitational.WallInverse
