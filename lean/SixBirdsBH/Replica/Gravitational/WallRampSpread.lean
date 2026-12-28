import SixBirdsBH.Replica.Gravitational.WallRampDensity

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

variable (hM : ceiling lam M) (hr : 0 ≤ r) (hc : Continuous ψ) (hm : Monotone ψ)
  (hp : ∀ x, ψ x ∈ Icc 0 L)

include hM hr hc hm hp

theorem shift_q :
    (∫ x, ψ (x+r) ∂prob hl) - (∫ x, ψ (x-r) ∂prob hl) ≤ M*(2*r*L) := by
  let R (x : ℝ) := ψ (x+r)
  let S (x : ℝ) := ψ (x-r)
  have hu : Continuous R := hc.comp (continuous_id.add continuous_const)
  have hv : Continuous S := hc.comp (continuous_id.sub continuous_const)
  have ht := (hu.sub hv).mul (density_cont hl)
  rw [←integral_sub (f := fun x => ψ (x+r)) (g := fun x => ψ (x-r)) ((on_q hl).int hu) ((on_q hl).int hv),q_interval]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (shifted_interval hr hc hp (bohrRawRadius lam)) hM.1)
  rw [←intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on (by linarith [radius_pos hl])
    (ht.intervalIntegrable _ _)
    ((continuous_const.mul (hu.sub hv)).intervalIntegrable _ _) ?_
  intro x hx
  rw [mul_comm M]
  exact mul_le_mul_of_nonneg_left (hM.2 _ (abs_le.mpr hx))
    (sub_nonneg.mpr (hm (by linarith : x-r ≤ x+r)))

def oscillation (r : ℝ) (ψ : ℝ → ℝ) (i : Fin D) :=
  ψ (cut hl hd (i.val+1)+r) - ψ (cut hl hd i.val-r)

theorem spread_sum :
    (D:ℝ)⁻¹ * ∑ i, oscillation hl hd r ψ i ≤ (M*(2*r) + 2*(D:ℝ)⁻¹)*L := by
  have ha := le_of_abs_le (grid_error hl hd le_rfl (shift_cont hc r)
    (fun x y h => hm (show x+r ≤ y+r by linarith)) (fun _ => hp _))
  have hb := (abs_le.mp (grid_error hl hd (Nat.zero_le 1)
    (show Continuous (fun x => ψ (x-r)) from hc.comp (continuous_id.sub continuous_const))
    (fun x y h => hm (sub_le_sub_right h _)) (fun _ => hp _))).1
  unfold oscillation
  rw [Finset.sum_sub_distrib,mul_sub]
  simp only [grid,shift,Nat.add_zero] at ha hb
  linarith [shift_q hl hM hr hc hm hp]

#print axioms shift_q
#print axioms oscillation
#print axioms spread_sum
end SixBirdsBH.Replica.Gravitational.WallInverse
