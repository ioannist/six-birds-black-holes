import SixBirdsBH.Replica.Gravitational.WallRankSquare

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.WallInverse
open Filter MeasureTheory MeasureTheory.Measure Set Real
open scoped ENNReal Topology Interval
set_option maxHeartbeats 650000

open BohrThermalEmissionContinuumReturn BohrBeyEquilibrium
variable {lam : ℝ} {f g : ℝ → ℝ}

open BohrSpectralQuantiles
variable {D : ℕ} {a b C K : ℝ} (hl : 0 < lam) (hd : 0 < D)

variable {X : Fin D → ℝ}

variable {V v : ℝ → ℝ}

open BohrBeyRigidity

variable (bey : BeyTheorem24)

def meanDistance (D : ℕ) :=
  ∫ X, distance2 hl X ∂law lam D

theorem meanDistance_le (hD : 2 ≤ D) :
    meanDistance hl D ≤ 6*(D:ℝ)^(-(23/12):ℝ) + (2*wall lam)^2 * (law lam D).real (rare hl D) := by
  haveI := probability hl hD
  have hm := measurable_rare hl (D := D)
  let F : (Fin D → ℝ) → ℝ := (rare hl D).indicator (fun _ => (2*wall lam)^2)
  have hi : Integrable F (law lam D) := (integrable_const _).indicator hm
  have ht := integral_mono_ae (wall_int hl hD (distance_cont hl))
    ((integrable_const (6*(D:ℝ)^(-(23/12):ℝ))).add hi)
  have hh : ∀ᵐ X ∂law lam D, (distance2 hl X) ≤ 6*(D:ℝ)^(-(23/12):ℝ) + F X := by
    filter_upwards [inside lam D] with X hw
    by_cases hx : X ∈ rare hl D
    · rw [show F X = _ from indicator_of_mem hx _]
      exact le_add_of_nonneg_of_le (by positivity) (distance_wall hl (by omega) hw)
    · rw [show F X = 0 from indicator_of_notMem hx _,add_zero]
      exact distance_good hl (by omega) hx
  refine (ht hh).trans_eq ?_
  simp only [Pi.add_apply]
  rw [integral_add (integrable_const _) hi]
  unfold F
  rw [integral_indicator hm,setIntegral_const,integral_const,probReal_univ,one_smul,
    smul_eq_mul,mul_comm _ ((2*wall lam)^2)]


theorem meanDistance_nn : 0 ≤ meanDistance hl D :=
  integral_nonneg fun _ => distance_nonneg hl

theorem cost_rank (hd : 0 < D) (X : Fin D → ℝ) :
    cost hl X ^ 2 ≤ 2 * distance2 hl X + 8*(bohrRawRadius lam)^2 * ((D:ℝ)⁻¹)^2 := by
  let r (i : Fin D) := |X i - classicalLocation hl i|
  have hp : 0 < (D:ℝ) := by positivity
  have hh : (∑ i, r i)^2 ≤ (D:ℝ) * ∑ i, r i^2 := by
    simpa only [Finset.card_univ,Fintype.card_fin] using
      (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := r))
  have hs : ((D:ℝ)⁻¹ * ∑ i, r i)^2 ≤ distance2 hl X := by
    rw [mul_pow]
    refine (mul_le_mul_of_nonneg_left hh (sq_nonneg _)).trans_eq ?_
    rw [sq,mul_assoc,inv_mul_cancel_left₀ hp.ne']
    rfl
  change ((D:ℝ)⁻¹ * ((∑ i, r i)+2*bohrRawRadius lam))^2 ≤ _
  nlinarith [sq_nonneg ((D:ℝ)⁻¹ * ∑ i, r i - 2*bohrRawRadius lam * (D:ℝ)⁻¹)]

theorem cost_mean (hD : 2 ≤ D) :
    secondCost hl D ≤ 2 * meanDistance hl D +
      8*(bohrRawRadius lam)^2 * ((D:ℝ)⁻¹)^2 := by
  haveI := probability hl hD
  have hj := (wall_int hl hD (distance_cont hl)).const_mul 2
  have ht := integral_mono (wall_int hl hD ((cost_cont hl D).pow 2))
    (hj.add (integrable_const _)) (cost_rank hl (by omega))
  simp only [Pi.add_apply,integral_add hj (integrable_const _),integral_const_mul,
    integral_const,probReal_univ,one_smul] at ht
  exact ht

#print axioms meanDistance
#print axioms meanDistance_le
#print axioms meanDistance_nn
#print axioms cost_rank
#print axioms cost_mean
end SixBirdsBH.Replica.Gravitational.WallInverse
