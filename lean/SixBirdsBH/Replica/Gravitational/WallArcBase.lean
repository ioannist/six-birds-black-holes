import SixBirdsBH.Replica.Gravitational.WallArcQuadratic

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

def marginal (v : ℝ → ℝ) (x : ℝ) := ∫ y, chord v x y ∂(qLaw hl : Measure ℝ)
def drift (V v : ℝ → ℝ) (x : ℝ) := deriv V x * v x
def base (V v : ℝ → ℝ) :=
  (∫ x, drift V v x ∂(qLaw hl : Measure ℝ)) -
    ∫ x, marginal hl v x ∂(qLaw hl : Measure ℝ)
def xi (V v : ℝ → ℝ) (x : ℝ) := drift V v x - 2*marginal hl v x

theorem marginal_cont (hv : ContDiff ℝ 1 v) : Continuous (marginal hl v) :=
  (on_q hl).cont (chord_cont hv)

theorem marginal_smooth (hv : ContDiff ℝ 2 v) : ContDiff ℝ 1 (marginal hl v) := by
  have he : ContDiff ℝ 1 (deriv v) := (show ContDiff ℝ (1+1) v by simpa using hv).deriv'
  have hg := averaged_smooth (n := 1) (on_q hl) (p := fun _ => 1) continuous_const
    (by simpa using he : ContDiff ℝ (1:ℕ) (deriv v))
  simpa only [mean,one_mul,marginal,chord,Nat.cast_one] using hg

theorem xi_smooth (hV : ContDiff ℝ 2 V) (hv : ContDiff ℝ 2 v) :
    ContDiff ℝ 1 (xi hl V v) := by
  have he : ContDiff ℝ 1 (deriv V) := (show ContDiff ℝ (1+1) V by simpa using hV).deriv'
  exact (he.mul (first hv)).sub (contDiff_const.mul (marginal_smooth hl hv))

theorem exchange (hv : ContDiff ℝ 1 v) (X : Fin D → ℝ) :
    (∫ x, sample X (chord v x) ∂(qLaw hl : Measure ℝ)) = sample X (marginal hl v) := by
  unfold sample marginal
  rw [integral_const_mul,integral_finset_sum _ (f := fun i x => chord v x (X i))
    (fun i _ => (on_q hl).int (right (chord_cont hv) (X i)))]
  exact congrArg ((D:ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun i _ =>
    integral_congr_ae (ae_of_all _ fun x => chord_symm hv x _))

theorem square_expansion (hv : ContDiff ℝ 1 v) (X : Fin D → ℝ) :
    second hl X (chord v) = sample X (fun x => sample X (chord v x)) -
      2 * sample X (marginal hl v) + ∫ x, marginal hl v x ∂(qLaw hl : Measure ℝ) := by
  have hf : Continuous (fun x => sample X (chord v x)) :=
    continuous_const.mul (continuous_finset_sum _ (fun i _ => right (chord_cont hv) (X i)))
  have hh : second hl X (chord v) =
      delta hl X (fun x => sample X (chord v x) - marginal hl v x) := rfl
  rw [hh,delta_sub hl X hf (marginal_cont hl hv),delta,delta,exchange hl hv]
  ring

#print axioms marginal
#print axioms drift
#print axioms base
#print axioms xi
#print axioms marginal_cont
#print axioms marginal_smooth
#print axioms xi_smooth
#print axioms exchange
#print axioms square_expansion
end SixBirdsBH.Replica.Gravitational.WallInverse
