import SixBirdsBH.Replica.Gravitational.WallRankReturn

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

def gapSum (ψ : ℝ → ℝ) (i : Fin D) :=
  ψ (cut hl hd (i.val+1)) - ψ (cut hl hd i.val)

theorem telescope (ψ : ℝ → ℝ) :
    ∑ i : Fin D, gapSum hl hd ψ i =
      ψ (bohrRawRadius lam) - ψ (-bohrRawRadius lam) := by
  rw [show (∑ i : Fin D, gapSum hl hd ψ i) =
    ∑ i ∈ Finset.range D, (ψ (cut hl hd (i+1)) - ψ (cut hl hd i)) from
    Fin.sum_univ_eq_sum_range (fun i => ψ (cut hl hd (i+1))-ψ (cut hl hd i)) D,
    Finset.sum_range_sub (fun n => ψ (cut hl hd n)),cut_last,cut_zero]

def grid (j : ℕ) (ψ : ℝ → ℝ) :=
  (D:ℝ)⁻¹ * ∑ i : Fin D, ψ (cut hl hd (i.val+j))

theorem grid_error {j : ℕ} (hj : j ≤ 1) (hc : Continuous ψ) (hm : Monotone ψ)
    (hp : ∀ x, ψ x ∈ Icc 0 L) :
    |grid hl hd j ψ - ∫ x, ψ x ∂prob hl| ≤ (D:ℝ)⁻¹ * L := by
  rw [grid,prob,←cells hl hd hc,Finset.mul_sum,←Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
    (fun i _ => local_price hl hd hc i (ψ (cut hl hd (i.val+j)))
      (C := gapSum hl hd ψ i) ?_)).trans ?_)
  · intro x hx
    have hu := hm hx.1
    have hv := hm hx.2
    unfold gapSum
    rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl
    · simp only [Nat.add_zero,abs_of_nonpos (sub_nonpos.mpr hu)]
      linarith
    · rw [abs_of_nonneg (sub_nonneg.mpr hv)]
      linarith
  · rw [←Finset.mul_sum,telescope]
    exact mul_le_mul_of_nonneg_left
      ((sub_le_self _ (hp _).1).trans (hp _).2) (by positivity)

#print axioms gapSum
#print axioms telescope
#print axioms grid
#print axioms grid_error
end SixBirdsBH.Replica.Gravitational.WallInverse
