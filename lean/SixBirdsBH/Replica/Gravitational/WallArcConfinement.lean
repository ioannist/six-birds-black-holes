import SixBirdsBH.Replica.Gravitational.WallArcWall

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

def bad (D : ℕ) := {X : Fin D → ℝ | ∃ i,
  (D:ℝ)^(-5/8:ℝ) < |X i - classicalLocation hl i|}

def bound (lam : ℝ) (D : ℕ) := (1+2*bohrRawRadius lam)*(D:ℝ)^(-5/8:ℝ)

theorem measurable_bad : MeasurableSet (bad hl D) := by
  rw [bad,show {X : Fin D → ℝ | ∃ i, (D:ℝ)^(-5/8:ℝ) < |X i - classicalLocation hl i|} =
    ⋃ i, {X : Fin D → ℝ | (D:ℝ)^(-5/8:ℝ) < |X i - classicalLocation hl i|} by ext; simp]
  exact MeasurableSet.iUnion fun _ => measurableSet_lt measurable_const (by fun_prop)

theorem cost_cont (D : ℕ) : Continuous (cost (D := D) hl) := by
  unfold cost;fun_prop

include hd in
theorem cost_good (hx : X ∉ bad hl D) : cost hl X ≤ bound lam D := by
  let r := (D:ℝ)^(-5/8:ℝ)
  have he (i : Fin D) : |X i - classicalLocation hl i| ≤ r :=
    le_of_not_gt fun h => hx ⟨i,h⟩
  have hh := Finset.sum_le_sum (s := Finset.univ) fun i _ => he i
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
  have hp := radius_pos hl
  have hr : (D:ℝ)⁻¹ ≤ r := by
    rw [←Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hd) (by norm_num)
  refine (mul_le_mul_of_nonneg_left (add_le_add hh le_rfl)
    (inv_nonneg.mpr (Nat.cast_nonneg D))).trans ?_
  rw [mul_add,inv_mul_cancel_left₀ (by positivity)]
  change r + _ ≤ (1+2*bohrRawRadius lam)*r
  nlinarith

def secondCost (D : ℕ) :=
  ∫ X, cost hl X ^ 2 ∂law lam D

theorem cost_estimate (hD : 2 ≤ D) :
    secondCost hl D ≤ (bound lam D)^2 + (4*wall lam)^2 * (law lam D).real (bad hl D) := by
  haveI := probability hl hD
  have hm := measurable_bad hl (D := D)
  let F : (Fin D → ℝ) → ℝ := (bad hl D).indicator (fun _ => (4*wall lam)^2)
  have hi : Integrable F (law lam D) := (integrable_const _).indicator hm
  have ht := integral_mono_ae (wall_int hl hD ((cost_cont hl D).pow 2))
    ((integrable_const ((bound lam D)^2)).add hi)
  have hh : ∀ᵐ X ∂law lam D, (cost hl X)^2 ≤ (bound lam D)^2 + F X := by
    filter_upwards [inside lam D] with X hw
    by_cases hx : X ∈ bad hl D
    · rw [show F X = _ from indicator_of_mem hx _]
      exact le_add_of_nonneg_of_le (sq_nonneg _)
        (pow_le_pow_left₀ (positive_cost hl) (wall_cost hl (by omega) hw) 2)
    · rw [show F X = 0 from indicator_of_notMem hx _,add_zero]
      exact pow_le_pow_left₀ (positive_cost hl) (cost_good hl (by omega) hx) 2
  refine (ht hh).trans_eq ?_
  simp only [Pi.add_apply]
  rw [integral_add (integrable_const _) hi]
  unfold F
  rw [integral_indicator hm,setIntegral_const,integral_const,probReal_univ,one_smul,
    smul_eq_mul,mul_comm]

#print axioms bad
#print axioms bound
#print axioms measurable_bad
#print axioms cost_cont
#print axioms cost_good
#print axioms secondCost
#print axioms cost_estimate
end SixBirdsBH.Replica.Gravitational.WallInverse
