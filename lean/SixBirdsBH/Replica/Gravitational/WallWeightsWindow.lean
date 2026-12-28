import SixBirdsBH.Replica.Gravitational.WallWeightsChart

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.WallInverse
open Filter MeasureTheory MeasureTheory.Measure Set Real
open scoped ENNReal Topology Interval
set_option maxHeartbeats 650000

open Joint BohrThermalEmissionContinuumReturn
variable {lam b₀ B R x y z S K A L m : ℝ} (hl : 0 < lam) (h₀ : 0 < b₀)
variable {d : ℕ} (X Y : Fin d → ℝ)
variable (p : Tags) (hΩ : 0 < p.Ω) (h₁ : ContDiff ℝ 2 p.χ₁) (h₂ : ContDiff ℝ 2 p.χ₂)
variable {χ : ℝ → ℝ}

variable {C : Type*} {E : C → Type*} (σ : (Σ u, E u) ≃ Fin d)
variable {δ : ℝ} (hd : 0 < d) (hY : ∀ i, |Y i| ≤ chamber lam)

variable (hb : BareBound lam p A L m)
include hb hd hY hΩ

theorem single_price (u v : C) (i : E u) (j : E v) :
    |chartSingle Y p σ lam u v i j| ≤ billing A L m := by
  rw [chartSingle,incoming_factor,abs_mul,abs_mul]
  have hw := hb.first _ (hY (σ ⟨u,i⟩)) _ (hY (σ ⟨v,j⟩))
  have hr {x : ℝ} : |response p.Ω (fun _ => 1) x| ≤ 1 := response_le hΩ (by simp)
  have he := (mul_le_of_le_one_right (abs_nonneg _) (hr (x := energy p lam (Y (σ ⟨u,i⟩)) -
    energy p lam (Y (σ ⟨v,j⟩))))).trans hw
  refine (mul_le_mul he (BareBound.cap_inverse Y hb hd hY) (abs_nonneg _) hb.nn).trans ?_
  exact le_add_of_nonneg_right
    (mul_nonneg (mul_nonneg hb.nn hb.nn₂) (inv_nonneg.mpr hb.pos.le))

theorem price_window (hδ : 0 ≤ δ)
    (hm : ∀ u i k, chartEnergy Y p σ lam u i - chartEnergy Y p σ lam u k ≤ δ) :
    Window (chartEnergy Y p σ lam) (chartBare Y p σ lam) p.Ω δ (billing A L m)
      (fun _ => 1) (fun _ => 1) := by
  refine ⟨hΩ,hδ,hb.nn_bill,fun _ => by simp,fun _ => by simp,hm,?_⟩
  intro v j u w i k
  rw [chartBare,abs_mul,abs_mul]
  have he := mul_le_mul (hb.first _ (hY (σ ⟨u,i⟩)) _ (hY (σ ⟨v,j⟩)))
    (hb.last _ (hY (σ ⟨v,j⟩)) _ (hY (σ ⟨w,k⟩))) (abs_nonneg _) hb.nn
  refine (mul_le_mul he (BareBound.cap_inverse Y hb hd hY) (abs_nonneg _)
    (mul_nonneg hb.nn hb.nn₂)).trans ?_
  exact le_add_of_nonneg_left (mul_nonneg hb.nn (inv_nonneg.mpr hb.pos.le))

#print axioms single_price
#print axioms price_window
end SixBirdsBH.Replica.Gravitational.WallInverse
