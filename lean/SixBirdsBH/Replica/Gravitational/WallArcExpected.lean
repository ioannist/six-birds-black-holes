import SixBirdsBH.Replica.Gravitational.WallArcVariance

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

theorem sample_cont (D : ℕ) (hf : Continuous f) :
    Continuous (fun X : Fin D → ℝ => sample X f) := by
  unfold sample;fun_prop

theorem error_cont (D : ℕ) (hf : Continuous f) :
    Continuous (fun X : Fin D → ℝ => delta hl X f) :=
  (sample_cont D hf).sub continuous_const

theorem second_cont (D : ℕ) (hv : ContDiff ℝ 1 v) :
    Continuous (fun X : Fin D → ℝ => second hl X (chord v)) := by
  simp_rw [square_expansion hl hv]
  have hc : Continuous (fun X : Fin D → ℝ => sample X (fun x => sample X (chord v x))) := by
    unfold sample;fun_prop
  exact (hc.sub (continuous_const.mul (sample_cont D (marginal_cont hl hv)))).add
    continuous_const

def bias (D : ℕ) (f : ℝ → ℝ) :=
  ∫ X, delta hl X f ∂law lam D

def error (D : ℕ) (v : ℝ → ℝ) :=
  ∫ X, second hl X (chord v) ∂law lam D

theorem bias_le (hD : 2 ≤ D) (hf : Continuous f) (hk : 0 ≤ K) (hp : Lip (wall lam) K f) :
    |bias hl D f| ≤ K * firstCost hl D := by
  rw [bias,firstCost,←integral_const_mul,←Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le ((wall_int hl hD (cost_cont hl D)).const_mul K)
    ((inside lam D).mono fun _ hx =>
      transport hl (by omega) (band_inside hl).le hx hf hk hp)

theorem error_le (hD : 2 ≤ D) (hv : ContDiff ℝ 1 v) (hk : 0 ≤ K)
    (hp : square (wall lam) K (chord v)) :
    |error hl D v| ≤ K * secondCost hl D := by
  rw [error,secondCost,←integral_const_mul,←Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le ((wall_int hl hD ((cost_cont hl D).pow 2)).const_mul K)
    ((inside lam D).mono fun _ hx =>
      double_price hl (by omega) (band_inside hl).le hx (chord_cont hv) hk hp)

#print axioms sample_cont
#print axioms error_cont
#print axioms second_cont
#print axioms bias
#print axioms error
#print axioms bias_le
#print axioms error_le
end SixBirdsBH.Replica.Gravitational.WallInverse
