import SixBirdsBH.Replica.Gravitational.WallWidthSchedule

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.WallInverse
open Filter MeasureTheory MeasureTheory.Measure Set Real
open scoped ENNReal Topology Interval
set_option maxHeartbeats 650000

open BohrThermalEmissionContinuumReturn BohrBeyEquilibrium BohrSpectralQuantiles
variable {lam b₀ B R x y z S K A L m a c t J : ℝ} (hl : 0 < lam) (h₀ : 0 < b₀)
variable {d : ℕ} {X Y : Fin d → ℝ}

open Joint
variable {D J₀ j : ℕ → ℕ} {F : ℕ → Type*} [∀ n, Fintype (F n)]

theorem Stages.room (h : Stages c D J₀ j F) (hd : Tendsto D atTop atTop)
    (hc : 0 < c) : ∀ᶠ i in atTop, 0 < j i ∧ j i ≤ D i ∧ size (F i) ≤ D i := by
  have sch := h.applies hd hc zero_le_one
  filter_upwards [h,count_bound sch,hd.eventually (eventually_ge_atTop 2)] with i hi hk hiD
  have h₀ : (1:ℝ) ≤ D i := by exact_mod_cast (show 1 ≤ D i by omega)
  have he : size (F i) ≤ D i := by
    refine (Real.log_le_log_iff (zero_lt_one.trans_le hk.1) (zero_lt_one.trans_le h₀)).mp ?_
    exact hk.2.trans (mul_le_of_le_one_right (Real.log_nonneg h₀) (by norm_num))
  have hj : (1:ℝ) ≤ j i := hi.2.2.1.symm ▸ head_one hi.1
  have hu : (j i:ℝ) ≤ D i := le_trans
    ((le_mul_of_one_le_left (zero_le_one.trans hj) hi.1).trans_eq hi.2.2.2.symm) he
  exact ⟨by exact_mod_cast zero_lt_one.trans_le hj,by exact_mod_cast hu,he⟩

open BohrBeyRigidity
variable (bey : BeyTheorem24)
include hl bey in
theorem averaged_prices (h : Stages c D J₀ j F) (hd : Tendsto D atTop atTop)
    (hc : 0 < c) (hL : 0 ≤ L) (hS : 0 ≤ S) (B M Ω T : ℝ) :
    Tendsto (fun i => (D i:ℝ) * (B * (100 * grain (D i) S^2))) atTop (𝓝 0) ∧
    Tendsto (fun i => (D i:ℝ) *
      (twiceBill (D i) M B Ω (diameter L (j i) (D i)) (size (F i)) (grain (D i) S) +
        T * meanFee hl (D i))) atTop (𝓝 0) := by
  have sch := h.applies hd hc hL
  obtain ⟨h₁,h₂⟩ := fields_decay sch hS B M Ω
  have hf := ((fee_decay hl bey).comp hd).const_mul T
  have hq := h₂.add hf
  rw [mul_zero,add_zero] at hq
  refine ⟨h₁,hq.congr (fun i => ?_)⟩
  simp only [Function.comp_apply,grain,bohrLatentScale,radiusPair]
  ring

#print axioms Stages.room
#print axioms averaged_prices
end SixBirdsBH.Replica.Gravitational.WallInverse
