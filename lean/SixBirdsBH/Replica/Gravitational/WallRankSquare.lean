import SixBirdsBH.Replica.Gravitational.WallRankCubic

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

def rare (D : ℕ) := {X : Fin D → ℝ | ∃ i, radius i < |X i - classicalLocation hl i|}

theorem measurable_rare : MeasurableSet (rare hl D) := by
  simp only [rare,setOf_exists]
  exact MeasurableSet.iUnion fun _ => measurableSet_lt measurable_const (by fun_prop)

def distance2 (X : Fin D → ℝ) :=
  (D:ℝ)⁻¹ * ∑ i, |X i - classicalLocation hl i|^2

theorem distance_nonneg : 0 ≤ distance2 hl X := by unfold distance2;positivity
theorem distance_cont : Continuous (distance2 (D := D) hl) := by unfold distance2;fun_prop

theorem radius_sq (i : Fin D) : radius i ^ 2 = (D:ℝ)^(-(5/4):ℝ)*weight (rankNumber i) := by
  rw [radius,mul_pow,←rpow_mul_natCast (Nat.cast_nonneg _),←rpow_mul_natCast (Nat.cast_nonneg _)]
  norm_num [weight]

include hd

theorem distance_good (hx : X ∉ rare hl D) :
    distance2 hl X ≤ 6*(D:ℝ)^(-(23/12):ℝ) := by
  have hp : 0 < (D:ℝ) := by positivity
  have h (i : Fin D) : |X i - classicalLocation hl i|^2 ≤
      (D:ℝ)^(-(5/4):ℝ)*weight (rankNumber i) := by
    rw [←radius_sq]
    exact pow_le_pow_left₀ (abs_nonneg _) (le_of_not_gt (fun h => hx ⟨i,h⟩)) _
  have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ => h i
  rw [←Finset.mul_sum] at hs
  refine (mul_le_mul_of_nonneg_left (hs.trans (mul_le_mul_of_nonneg_left (ranked D)
    (by positivity))) (inv_nonneg.mpr hp.le)).trans_eq ?_
  rw [cube,show -(23/12:ℝ) = -1+(-(5/4))+1/3 by norm_num,rpow_add hp,rpow_add hp,rpow_neg_one]
  ring

theorem distance_wall (hx : order lam X) : distance2 hl X ≤ (2*wall lam)^2 := by
  have h (i : Fin D) : |X i - classicalLocation hl i|^2 ≤ (2*wall lam)^2 := by
    refine pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans ?_) 2
    linarith [hx i,(raw_locations hl i).1,band_inside hl]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := Finset.univ) fun i _ => h i)
    (inv_nonneg.mpr (Nat.cast_nonneg D))).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    inv_mul_cancel_left₀ (by positivity)]

#print axioms rare
#print axioms measurable_rare
#print axioms distance2
#print axioms distance_nonneg
#print axioms distance_cont
#print axioms radius_sq
#print axioms distance_good
#print axioms distance_wall
end SixBirdsBH.Replica.Gravitational.WallInverse
