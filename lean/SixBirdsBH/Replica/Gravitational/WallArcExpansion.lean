import SixBirdsBH.Replica.Gravitational.WallArcBase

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

theorem sample_twice (X : Fin D → ℝ) (f : ℝ → ℝ) :
    sample X (fun x => 2 * f x) = 2 * sample X f := by
  rw [sample,sample,←Finset.mul_sum];ring

theorem delta_xi (hv : ContDiff ℝ 1 v) (hV : ContDiff ℝ 1 V) (X : Fin D → ℝ) :
    delta hl X (xi hl V v) = sample X (drift V v) -
      2 * sample X (marginal hl v) - ((∫ x, drift V v x ∂(qLaw hl : Measure ℝ)) -
        2 * ∫ x, marginal hl v x ∂(qLaw hl : Measure ℝ)) := by
  have hh : Continuous (drift V v) := (hV.continuous_deriv le_rfl).mul hv.continuous
  have hg : Continuous (fun x => 2*marginal hl v x) :=
    continuous_const.mul (marginal_cont hl hv)
  unfold xi
  rw [delta,sample_sub,integral_sub ((on_q hl).int hh) ((on_q hl).int hg),
    integral_const_mul,sample_twice]

include hd in
theorem expansion (hv : ContDiff ℝ 1 v) (hV : ContDiff ℝ 1 V) (X : Fin D → ℝ) :
    score V v X / (D:ℝ)^2 = second hl X (chord v) - delta hl X (xi hl V v) - base hl V v := by
  rw [square_expansion hl hv,delta_xi hl hv hV,base]
  have hh : (D : ℝ) ≠ 0 := by positivity
  simp only [sample,drift,score,←Finset.mul_sum]
  field_simp
  ring

theorem balance (h : Field (-b) b v) (hV : ContDiff ℝ 1 V) :
    (∫ X, score V v X / (D:ℝ)^2 ∂bohrRawSpectrumLaw D V (-b) b) = 0 := by
  rw [integral_div,h.ward D hV,zero_div]

include hd in
theorem centered_mean (h : Field (-b) b v) (hV : ContDiff ℝ 1 V) :
    (∫ X, second hl X (chord v) - delta hl X (xi hl V v) - base hl V v
      ∂bohrRawSpectrumLaw D V (-b) b) = 0 := by
  simp_rw [←expansion hl hd h.regular hV]
  exact balance h hV

#print axioms sample_twice
#print axioms delta_xi
#print axioms expansion
#print axioms balance
#print axioms centered_mean
end SixBirdsBH.Replica.Gravitational.WallInverse
