import SixBirdsBH.Replica.Gravitational.WallWidthDisplaced

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.WallInverse
open Filter MeasureTheory MeasureTheory.Measure Set Real
open scoped ENNReal Topology Interval
set_option maxHeartbeats 650000

open BohrThermalEmissionContinuumReturn BohrBeyEquilibrium BohrSpectralQuantiles
variable {lam b₀ B R x y z S K A L m a c t J : ℝ} (hl : 0 < lam) (h₀ : 0 < b₀)
variable {d : ℕ} {X Y : Fin d → ℝ}

variable (hm : 0 < m) (hf : ∀ x, |x| ≤ bohrRawRadius lam → m ≤ bohrRawQProfile lam x)
variable (hx : |x| ≤ bohrRawRadius lam) (hy : |y| ≤ bohrRawRadius lam)

variable {j : ℕ} {u v : Fin d}
variable {C : Type*} {E : C → Type*} {σ : (Σ k, E k) ≃ Fin d}

variable (p : Tags) (hΦ : 0 < p.Φ) (hd : 0 < d)
variable {vD : ℕ → ℝ → ℝ} (hv : driftSmall lam vD)

/-- Proved for all candidate dyadic scales simultaneously, without
conditioning on the old/interchanged occupancies. -/
def WidthOn (lam : ℝ) (p : Tags) (Y : Fin d → ℝ) (L : ℝ) :=
  ∀ j : ℕ, 0 < j → j ≤ d → ∀ u v : Fin d, newSlot j u = newSlot j v →
    energy p lam (Y u) - energy p lam (Y v) ≤ Joint.diameter L j d

include hl hΦ

theorem WidthOn.of_close (h : X ∉ bad hl d) (hc : close hl Y (L*√(fee hl X)))
    (hL : 0 ≤ L) (hm : 0 < m) (hf : ∀ x, |x| ≤ bohrRawRadius lam → m ≤ bohrRawQProfile lam x) :
    WidthOn lam p Y (unitDrop p lam *
      (((lowerScale lam m)⁻¹)^(2/3:ℝ)+2*L*(1+2*bohrRawRadius lam))) := by
  intro j hj hjd u v he
  rw [drop_eq]
  have hs := spread hl hm hf hj hjd he.symm hc h hL
  refine (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hs) (drop_pos hl p hΦ).le).trans_eq ?_
  unfold Joint.diameter;ring

include h₀ hv in
theorem displaced_width :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ᶠ d : ℕ in atTop, ∀ᵐ X ∂law lam d, X ∉ bad hl d →
      WidthOn lam p (displaced lam b₀ vD d X) L := by
  obtain ⟨m,hm,hf⟩ := profile_minimum hl
  obtain ⟨S,hS⟩ := spatial_exists hl h₀
  let L := 2*S+1
  have hL : 0 ≤ L := by unfold L; linarith [hS.1]
  have := radius_pos hl
  have := lowerScale_pos hl hm
  have := drop_pos hl p hΦ
  refine ⟨unitDrop p lam * (((lowerScale lam m)⁻¹)^(2/3:ℝ)+2*L*(1+2*bohrRawRadius lam)),
    by positivity,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℕ),(grain_tends S).eventually_le_const zero_lt_one,hv]
    with d hd hg hu
  exact (inside lam d).mono fun _ hx he => WidthOn.of_close hl p hΦ he
    (shift_close hl hd hS hu.2 hg hx) hL hm hf

#print axioms WidthOn
#print axioms WidthOn.of_close
#print axioms displaced_width
end SixBirdsBH.Replica.Gravitational.WallInverse
