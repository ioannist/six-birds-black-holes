import SixBirdsBH.Replica.Gravitational.WallRampAveraged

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

variable (chart : ∀ d : ℕ, (Fin d → ℝ) → (Fin d → ℝ))

include bey hab h k hg hm hj

theorem joint_limit (hL : 0 ≤ L)
    (hz : ∀ᶠ d in atTop, Measurable (chart d))
    (hu : ∀ᶠ d in atTop, ∀ᵐ X ∂law lam d, ∀ i, |chart d X i| ≤ b)
    (hv : ∀ᶠ d in atTop, ∀ᵐ X ∂law lam d, close hl (chart d X) (L*√(fee hl X)))
    (hs : Tendsto (fun d : ℕ => (d:ℝ)*variation hl (chart d) (rateDerivative hl F G g))
      atTop (𝓝 0)) :
    Tendsto (fun d : ℕ => (d:ℝ)*(avgRate hl (chart d) F G g - population hl F G g))
      atTop (𝓝 0) := by
  obtain ⟨M,hM⟩ := bounded_density hl
  have ht := (fee_decay hl bey).const_mul (ratePrice A B C m * tollFactor lam M L ^ 2)
  rw [mul_zero] at ht
  have he : Tendsto (fun d : ℕ => (d:ℝ)*(avgRate hl (chart d) F G g - population hl F G g -
      variation hl (chart d) (rateDerivative hl F G g))) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ ht
    filter_upwards [eventually_ge_atTop (2:ℕ),hz,hu,hv] with d hd h₁ h₂ h₃
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (Nat.cast_nonneg _),mul_left_comm _ (d:ℝ)]
    exact mul_le_mul_of_nonneg_left
      (averaged_price hl hab hM h k hg hm hj hd hL h₁ h₂ h₃) (Nat.cast_nonneg _)
  have he' := he.add hs
  rw [zero_add] at he'
  exact he'.congr (fun _ => by ring)

omit hab in
theorem raw_limit (hb : wall lam ≤ b) (hs : ContDiff ℝ 2 (rateDerivative hl F G g)) :
    Tendsto (fun d : ℕ => (d:ℝ)*(avgRate (D := d) hl id F G g - population hl F G g))
      atTop (𝓝 0) := by
  refine joint_limit hl bey ((band_inside hl).le.trans hb) h k hg hm hj (fun _ => id)
    (L := 1) zero_le_one (.of_forall fun _ => measurable_id) ?_ ?_ (raw_two hl bey hs)
  · exact .of_forall fun d => (inside lam d).mono fun _ hv i => (hv i).trans hb
  · refine .of_forall fun d => (inside lam d).mono fun X hv => ?_
    rw [one_mul]
    exact radius_fee hl hv

#print axioms joint_limit
#print axioms raw_limit
end SixBirdsBH.Replica.Gravitational.WallInverse
