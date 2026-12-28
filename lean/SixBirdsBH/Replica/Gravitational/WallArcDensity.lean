import SixBirdsBH.Replica.Gravitational.WallArcProduct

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

abbrev coeff (lam : ℝ) := H (bohrRawRadius lam) (bohrRawQProfile lam)
abbrev arcs (lam : ℝ) := A (bohrRawRadius lam)
abbrev prob (hl : 0 < lam) : Measure ℝ := qLaw hl

include hl

theorem coeff_reg (n : ℕ) : ContDiff ℝ n (coeff lam) :=
  ContDiff.mul (by unfold W;fun_prop) ((bohr_raw_q_profile_smooth hl).of_le le_top)

theorem coeff_one : ContDiff ℝ 1 (coeff lam) := by simpa using coeff_reg hl 1

theorem q_contract (hf : Continuous f) :
    (∫ x, f x * coeff lam x ∂arc (bohrRawRadius lam)) =
      2 * ∫ x, f x ∂prob hl := by
  rw [prob,arc_expectation hl hf,integral_div]
  unfold coeff; ring

theorem q_product (hv : ContDiff ℝ 1 v) (x : ℝ) :
    arcs lam (fun z => v z*coeff lam z) x =
      v x * arcs lam (coeff lam) x + 2*marginal hl v x := by
  rw [arcs,A_product hv (coeff_one hl)]
  simp_rw [mul_comm (coeff lam _)]
  rw [q_contract hl (left (chord_cont hv) x)]
  rfl

theorem q_swap (hv : ContDiff ℝ 1 v) :
    (∫ x, arcs lam (fun z => v z*coeff lam z) x ∂prob hl) +
      (∫ x, v x * arcs lam (coeff lam) x ∂prob hl) = 0 := by
  have hh := coeff_one hl
  have hc : ContDiff ℝ 1 (fun z => v z*coeff lam z) := hv.mul hh
  have hf : ContDiff ℝ 1 (fun z => bohrRawQProfile lam z * (v z*coeff lam z)) :=
    ((bohr_raw_q_profile_smooth hl).of_le le_top).mul hc
  have he := A_symmetric hh hc (bohrRawRadius lam)
  have hz : (∫ x, A (bohrRawRadius lam)
      (fun z => coeff lam z * (v z * coeff lam z)) x ∂arc (bohrRawRadius lam)) = 0 := by
    simp only [coeff,H,mul_assoc]
    simpa only [coeff,H,mul_assoc] using cancellation hf (bohrRawRadius lam)
  have ha := q_contract hl (A_cont hc (bohrRawRadius lam))
  have hb := q_contract hl (show Continuous (fun x => v x * arcs lam (coeff lam) x) from
    hv.continuous.mul (A_cont hh _))
  rw [hz] at he
  simp_rw [mul_comm (coeff lam _) (A _ _ _),mul_right_comm (v _) (coeff lam _)] at he
  unfold arcs at *
  linarith

#print axioms coeff
#print axioms arcs
#print axioms prob
#print axioms coeff_reg
#print axioms coeff_one
#print axioms q_contract
#print axioms q_product
#print axioms q_swap
end SixBirdsBH.Replica.Gravitational.WallInverse
