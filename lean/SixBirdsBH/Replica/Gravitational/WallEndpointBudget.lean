import SixBirdsBH.Replica.Gravitational.WallEndpointCoefficients

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.WallInverse
open Filter MeasureTheory MeasureTheory.Measure Set Real
open scoped ENNReal Topology Interval
set_option maxHeartbeats 650000

variable {x y t s z a b u v lam L K : ℝ}
open BohrThermalEmissionContinuumReturn
variable (hl : 0 < lam)

variable {F G : ℝ → ℝ → ℝ} {M : ℝ} {W : Type*} [MeasurableSpace W]

variable {b₀ d : ℝ} (hb₀ : 0 < b₀) (hb : b₀ ≤ b)

def imageBudgetConstant (lam b₀ K : ℝ) :=
  lam * √(cylinderBound b₀) / diskScale lam *
    (2 * (imageConstant b₀ * radialPrice lam / 4 * lam) * K)

include hl hb₀

theorem winding_bound (hk : PairLip (chamber lam) K (kernelInverse lam)) (n : ℕ) :
    PairLip (chamber lam) (imageBudget lam (imageBudgetConstant lam b₀ K) n)
      (windingFactor lam b₀ n) := by
  let L := lam*(n+1:ℝ)
  have he : windingFactor lam b₀ n =
      if b₀ ≤ L then (fun x y => imageScale lam L * (imageKernel lam L x y * kernelInverse lam x y))
      else (fun _ _ => (0:ℝ)) := by
    funext x y
    unfold windingFactor
    dsimp only [L]
    split <;> rfl
  rw [he]
  split
  next hb =>
    have hh := (imageKernel_bound hl hb₀ hb).product hk
    refine (hh.scale (imageScale lam L)).enlarge ?_
    refine (mul_le_mul_of_nonneg_right (imageScale_bound hl hb₀ hb) hh.nn).trans_eq ?_
    unfold imageBudget imageBudgetConstant L
    rw [show -(3/2)*(lam*(n+1:ℝ)) = -(3*lam/2)*(n+1:ℝ) by ring]
    ring
  next =>
    have h₀ := imageConstant_nn hb₀
    have h₁ := radialPrice_pos hl
    have h₂ := hk.nn
    have h₃ := disk_pos hl
    have hp : 0 ≤ imageBudget lam (imageBudgetConstant lam b₀ K) n := by
      unfold imageBudget imageBudgetConstant; positivity
    refine ⟨hp,fun _ _ _ _ => by rwa [abs_zero],?_⟩
    intro x hx y hy x' hx' y' hy'
    rw [sub_zero,abs_zero]
    positivity

theorem native_winding_control :
    ∃ P : ℕ → ℝ, WindControl lam (chamber lam) (windingFactor lam b₀) P := by
  obtain ⟨K,hK⟩ := inverse_bound hl
  exact ⟨_,wind_envelope hl _ (winding_meas hl b₀) (winding_bound hl hb₀ hK)⟩

#print axioms imageBudgetConstant
#print axioms winding_bound
#print axioms native_winding_control
end SixBirdsBH.Replica.Gravitational.WallInverse
