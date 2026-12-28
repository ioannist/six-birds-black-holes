import SixBirdsBH.Replica.Gravitational.WallRampNear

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

include hd

theorem ramp_transport (hab : bohrRawRadius lam ≤ b) (hX : ∀ i, |X i| ≤ b)
    (hx : close hl X r) (hM : ceiling lam M) (hr : 0 ≤ r)
    (hc : Continuous ψ) (hm : Monotone ψ) (hh : ∀ x, ψ x ∈ Icc 0 L)
    (hf : Continuous f) (hk : 0 ≤ K) (hC : 0 ≤ C)
    (hp : ∀ x, |x| ≤ b → ∀ y, |y| ≤ b →
      |f x-f y| ≤ K*|x-y| + C*|ψ x-ψ y|) :
    |delta hl X f| ≤ K*cost hl X + C*((M*(2*r) + 2*(D:ℝ)⁻¹)*L) := by
  rw [delta,sample,←cells hl hd hf,Finset.mul_sum,←Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
    (fun i _ => local_price hl hd hf i (f (X i))
      (C := K*(|X i - classicalLocation hl i| + width hl hd i)
        + C*oscillation hl hd r ψ i) ?_)).trans ?_)
  · intro x hy
    obtain ⟨hu,he⟩ := on_cell hl hd i hy
    refine (hp _ (hX i) x (hu.trans hab)).trans (add_le_add
      (mul_le_mul_of_nonneg_left ((abs_sub_le _ _ _).trans (add_le_add le_rfl he)) hk) ?_)
    exact mul_le_mul_of_nonneg_left (osc_bound hl hd hx hr hm i hy) hC
  · rw [←Finset.mul_sum,Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,
      Finset.sum_add_distrib,widths,cost]
    refine le_trans (le_of_eq ?_)
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (spread_sum hl hd hM hr hc hm hh) hC))

    ring

#print axioms ramp_transport
end SixBirdsBH.Replica.Gravitational.WallInverse
