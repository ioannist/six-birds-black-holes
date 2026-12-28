import SixBirdsBH.Replica.Gravitational.WallRampSpread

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

def close (hl : 0 < lam) (X : Fin D → ℝ) (r : ℝ) :=
  ∀ i, |X i - classicalLocation hl i| ≤ r

theorem osc_bound (hX : close hl X r) (hr : 0 ≤ r) (hm : Monotone ψ)
    (i : Fin D) {x : ℝ} (hx : x ∈ Icc (cut hl hd i.val) (cut hl hd (i.val+1))) :
    |ψ (X i) - ψ x| ≤ oscillation hl hd r ψ i := by
  have hh := abs_le.mp (hX i)
  rw [←cut_classical hl hd] at hh
  have ha := hm (show cut hl hd i.val - r ≤ X i by linarith [hx.1,hx.2,hh.1])
  have hb := hm (show X i ≤ cut hl hd (i.val+1) + r by linarith [hh.2])
  have hc := hm (show cut hl hd i.val - r ≤ x by linarith [hx.1])
  have he := hm (show x ≤ cut hl hd (i.val+1)+r by linarith [hx.2])
  unfold oscillation
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem close_cost (hX : close hl X r) (hd : 0 < D) :
    cost hl X ≤ r + 2*bohrRawRadius lam*(D:ℝ)⁻¹ := by
  have he := Finset.sum_le_sum (s := Finset.univ) fun i _ => hX i
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at he
  refine (mul_le_mul_of_nonneg_left (add_le_add he le_rfl)
    (inv_nonneg.mpr (Nat.cast_nonneg D))).trans_eq ?_
  rw [mul_add,inv_mul_cancel_left₀ (by positivity)]
  ring

#print axioms close
#print axioms osc_bound
#print axioms close_cost
end SixBirdsBH.Replica.Gravitational.WallInverse
