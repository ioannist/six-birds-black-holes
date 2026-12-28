import SixBirdsBH.Replica.Gravitational.WallLatentDraw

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


variable {b₀ : ℝ} (hb₀ : 0 < b₀) (m : ℕ)

variable {vD : ℕ → ℝ → ℝ} {S : ℝ} {x y z : ℝ}


def spatial (lam b₀ S : ℝ) :=
  1 ≤ S ∧ ∀ D : ℕ, 0 < D → ∀ X : Fin D → ℝ,
    (∀ x, |x| ≤ wall lam → |shiftField lam b₀ X x| ≤ bohrLatentScale D*S) ∧
    Lip (wall lam) (bohrLatentScale D*S) (shiftField lam b₀ X)

include hl hb₀ in
theorem spatial_exists : ∃ S, spatial lam b₀ S := by
  obtain ⟨R,S₀,S₁,hR,h⟩ := bohr_actual_annular_clipped_series_prices hl hb₀
  let S := max 1 (max S₀ S₁)
  have h₀ : S₀ ≤ S := le_trans (le_max_left _ _) (le_max_right _ _)
  have h₁ : S₁ ≤ S := le_trans (le_max_right _ _) (le_max_right _ _)
  refine ⟨S,le_max_left _ _,?_⟩
  intro d hd X
  have hn : 0 ≤ bohrLatentScale d := by unfold bohrLatentScale;positivity
  have he (x : ℝ) (hx : x ∈ Icc (-wall lam) (wall lam)) :=
    h d hd (modes lam X) x (abs_lt.mp ((abs_le.mpr hx).trans_lt hR))
  refine ⟨fun x hx => (he x (abs_le.mp hx)).1.trans (mul_le_mul_of_nonneg_left h₀ hn),?_⟩
  intro x hx y hy
  exact (convex_Icc (-wall lam) (wall lam)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := shiftField lam b₀ X) (f' := deriv (shiftField lam b₀ X))
    (fun z hz => (he z hz).2.1.hasDerivAt.hasDerivWithinAt)
    (fun z hz => (he z hz).2.2.trans (mul_le_mul_of_nonneg_left h₁ hn))
    (abs_le.mp hy) (abs_le.mp hx)

def driftSmall (lam : ℝ) (vD : ℕ → ℝ → ℝ) : Prop :=
  ∀ᶠ d : ℕ in atTop, Measurable (vD d) ∧
    ∀ x, |x| ≤ wall lam → |vD d x| ≤ (d:ℝ)^(1/4:ℝ)

def grain (D : ℕ) (S : ℝ) := bohrLatentScale D * S

theorem grain_nn (h : 1 ≤ S) (d : ℕ) : 0 ≤ grain d S := by
  have : 0 ≤ S := zero_le_one.trans h
  unfold grain bohrLatentScale;positivity

theorem correction_price (h : 1 ≤ S) (d : ℕ) {u : ℝ} (hu : |u| ≤ (d:ℝ)^(1/4:ℝ)) :
    |((d:ℝ)⁻¹)^2*u| ≤ grain d S^2 := by
  rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
  refine (mul_le_mul_of_nonneg_left hu (sq_nonneg _)).trans ?_
  unfold grain bohrLatentScale
  rw [mul_pow,div_eq_mul_inv _ (d:ℝ),mul_pow,←rpow_mul_natCast (Nat.cast_nonneg d),
    show (1/8:ℝ)*(2:ℕ) = 1/4 by norm_num,mul_comm]
  exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ h)

#print axioms spatial
#print axioms spatial_exists
#print axioms driftSmall
#print axioms grain
#print axioms grain_nn
#print axioms correction_price
end SixBirdsBH.Replica.Gravitational.WallInverse
