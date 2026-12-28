import SixBirdsBH.Replica.Gravitational.WallRampMeasurable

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

variable {r M L : ℝ} {ψ : ℝ → ℝ}

variable {x x' y y' : ℝ} {F G : ℝ → ℝ → ℝ} {A B : ℝ}

variable (hab : bohrRawRadius lam ≤ b) (hX : ∀ i, |X i| ≤ b)
  (hx : close hl X r) (hM : ceiling lam M) (hr : 0 ≤ r)

variable {m : ℝ} (h : Kink b A F) (k : Kink b B G) (hg : Row b C g)
   (hm : 0 < m) (hj : ∀ x, |x| ≤ b → m ≤ g x)

variable {Z : (Fin D → ℝ) → (Fin D → ℝ)}

def avgRate (_hl : 0 < lam) (Z : (Fin D → ℝ) → (Fin D → ℝ)) (F G : ℝ → ℝ → ℝ) (g : ℝ → ℝ) :=
  ∫ X, observed (Z X) F G g ∂law lam D

def variation (Z : (Fin D → ℝ) → (Fin D → ℝ)) (f : ℝ → ℝ) :=
  ∫ X, delta hl (Z X) f ∂law lam D

include hab hM h k hg hm hj

theorem averaged_price (hD : 2 ≤ D) (hL : 0 ≤ L) (hz : Measurable Z)
    (hu : ∀ᵐ X ∂law lam D, ∀ i, |Z X i| ≤ b)
    (hv : ∀ᵐ X ∂law lam D, close hl (Z X) (L*√(fee hl X))) :
    |avgRate hl Z F G g - population hl F G g - variation hl Z (rateDerivative hl F G g)| ≤
      (ratePrice A B C m * tollFactor lam M L ^ 2) * meanFee hl D := by
  let R (X : Fin D → ℝ) := observed (Z X) F G g
  let Y (X : Fin D → ℝ) := delta hl (Z X) (rateDerivative hl F G g)
  let c := population hl F G g
  let U := ratePrice A B C m * tollFactor lam M L ^ 2
  haveI := probability hl hD
  have hi : Integrable Y (law lam D) := delta_int hl hD hz hu (rateDerivative_cont hl h k hg)
  have hc : Integrable (fun _ : Fin D → ℝ => c) (law lam D) := integrable_const _
  have hb : ∀ᵐ X ∂law lam D, ‖R X - c - Y X‖ ≤ U * fee hl X := by
    filter_upwards [hu,hv] with X hx hz'
    rw [Real.norm_eq_abs]
    exact pointwise_fee hl (by omega) hab hx hM h k hg hm hj hL hz'
  have hj' := (fee_int hl hD).const_mul U
  have hr : Measurable R := (observed_measurable h.cont k.cont hg.cont).comp hz
  have he : Integrable (fun X => R X - c - Y X) (law lam D) :=
    hj'.mono' ((hr.aestronglyMeasurable.sub hc.aestronglyMeasurable).sub
      hi.aestronglyMeasurable) hb
  have he' : Integrable (fun X => R X-c) (law lam D) := by
    simpa only [Pi.add_def,sub_add_cancel] using he.add hi
  have he'' : Integrable R (law lam D) := by
    simpa only [Pi.add_def,sub_add_cancel] using he'.add hc
  have hs := norm_integral_le_of_norm_le hj' hb
  rw [integral_sub he' hi,integral_sub he'' hc,integral_const,probReal_univ,one_smul,
    Real.norm_eq_abs,integral_const_mul] at hs
  exact hs

#print axioms avgRate
#print axioms variation
#print axioms averaged_price
end SixBirdsBH.Replica.Gravitational.WallInverse
