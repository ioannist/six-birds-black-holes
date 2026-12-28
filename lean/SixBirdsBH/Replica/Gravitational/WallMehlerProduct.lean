import SixBirdsBH.Replica.Gravitational.WallMehlerFactor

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

variable {q d R u x y L : ℝ} {z : Plane}

def powers (q : ℝ) (j : ℕ) := q^2 * q^j
def sumLogs (a q R : ℝ) (z : Plane) :=
  ∑' j, term a R (margin q (R/a)) (powers q j) z

theorem powers_le (hq : 0 ≤ q) (hq' : q < 1) (j : ℕ) : powers q j ≤ q := by
  refine (mul_le_of_le_one_right (sq_nonneg q) (pow_le_one₀ hq hq'.le (n := j))).trans ?_
  nlinarith

theorem powers_in (hq : 0 ≤ q) (hq' : q < 1) (j : ℕ) : powers q j ∈ Icc (0:ℝ) 1 :=
  ⟨by unfold powers;positivity,(powers_le hq hq' j).trans hq'.le⟩

theorem powers_sum (hq : 0 ≤ q) (hq' : q < 1) : Summable (powers q) :=
  (summable_geometric_of_lt_one hq hq').mul_left _

theorem logs_product {f g : ℕ → ℝ} (hs : Summable f) (he : ∀ i, exp (f i) = g i) :
    (∏' i, g i) = exp (∑' i, f i) := by
  have ht : HasProd g (exp (∑' i, f i)) := by
    refine (Real.continuous_exp.continuousAt.tendsto.comp hs.hasSum).congr'
      (Eventually.of_forall fun s => ?_)
    simp only [Function.comp_apply,Real.exp_sum,he]
  exact ht.tprod_eq

variable (ha : 0 < a) (hq : 0 ≤ q) (hq' : q < 1) (hR : a ≤ R)
    (hm : 0 < margin q (R/a))

include ha hq hq' hR hm

theorem logs_local : LocalSeries (R+1) (term a R (margin q (R/a))) :=
  term_local a (ha.le.trans hR) hm (margin_small ((one_le_div ha).mpr hR) hq hq' hm)

theorem logs_smooth : ContDiff ℝ 2 (sumLogs a q R) := by
  simpa only [Nat.cast_ofNat] using
    (logs_local ha hq hq' hR hm).smooth (powers_in hq hq') (powers_sum hq hq') (n := 2)
      (by simpa using term_regular a R hm)

#print axioms powers
#print axioms sumLogs
#print axioms powers_le
#print axioms powers_in
#print axioms powers_sum
#print axioms logs_product
#print axioms logs_local
#print axioms logs_smooth
end SixBirdsBH.Replica.Gravitational.WallInverse
