import SixBirdsBH.Replica.Gravitational.WallWeightsBare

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

structure BareBound (lam : ℝ) (p : Tags) (A L m : ℝ) : Prop where
  nn : 0 ≤ A
  nn₂ : 0 ≤ L
  pos : 0 < m
  floor : ∀ x, |x| ≤ chamber lam → m ≤ thermal p lam x
  first : ∀ x, |x| ≤ chamber lam → ∀ y, |y| ≤ chamber lam → |firstBare p lam x y| ≤ A
  last : ∀ x, |x| ≤ chamber lam → ∀ y, |y| ≤ chamber lam → |secondBare p lam x y| ≤ L

include hl h₁ h₂ in
theorem bare_bound : ∃ A L m : ℝ, BareBound lam p A L m := by
  obtain ⟨m,hm,hf⟩ := cap_price (thermal_reg p lam).continuous
    (thermal_pos p lam) (chamber_positive hl).le
  have hh : Smooth (fun x y => thermal p lam x * bareExtension p lam p.χ₁ x y) :=
    ((thermal_reg p lam).comp contDiff_fst).mul (bare_smooth hl p h₁)
  obtain ⟨A,hA⟩ := hh.price (chamber lam)
  obtain ⟨L,hL⟩ := (bare_smooth hl p h₂).price (chamber lam)
  refine ⟨A,L,m,hA.nn,hL.nn,hm,hf,?_,?_⟩
  · intro x hx y hy
    rw [firstBare,bare_match hl p _ hx hy]
    exact hA.size x hx y hy
  · intro x hx y hy
    rw [secondBare,bare_match hl p _ hx hy]
    exact hL.size x hx y hy

def billing (A L m : ℝ) := A * m⁻¹ + A * L * m⁻¹

variable {p} (hb : BareBound lam p A L m)
include hb

theorem BareBound.nn_bill : 0 ≤ billing A L m := by
  have := hb.nn
  have := hb.nn₂
  have := hb.pos
  unfold billing; positivity

theorem BareBound.cap_inverse (hd : 0 < d) (hY : ∀ i, |Y i| ≤ chamber lam) :
    |(sample Y (thermal p lam))⁻¹| ≤ m⁻¹ := by
  have hh := sample_cap hd hY hb.floor
  rw [abs_of_pos (inv_pos.mpr (hb.pos.trans_le hh))]
  exact one_div_le_one_div_of_le hb.pos hh |>.trans_eq (one_div _)
    |>.trans' (one_div _).symm.le

#print axioms BareBound
#print axioms bare_bound
#print axioms billing
#print axioms BareBound.nn_bill
#print axioms BareBound.cap_inverse
end SixBirdsBH.Replica.Gravitational.WallInverse
