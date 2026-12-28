import SixBirdsBH.Replica.Gravitational.WallWidthCompare

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.WallInverse
open Filter MeasureTheory MeasureTheory.Measure Set Real
open scoped ENNReal Topology Interval
set_option maxHeartbeats 650000

open BohrThermalEmissionContinuumReturn BohrBeyEquilibrium BohrSpectralQuantiles
variable {lam b₀ B R x y z S K A L m a c t J : ℝ} (hl : 0 < lam) (h₀ : 0 < b₀)
variable {d : ℕ} {X Y : Fin d → ℝ}

open Joint Matrix SoftClock SixBirdsBH.Replica.Scrambling
open scoped Matrix Matrix.Norms.L2Operator
local instance {I : Type*} : MeasurableSpace (Matrix I I ℂ) := borel _
local instance {I : Type*} : BorelSpace (Matrix I I ℂ) := ⟨rfl⟩
variable {C : Type*} [Fintype C] [DecidableEq C] {j : ℕ} {M : ℝ}
variable (p : Tags) (P : ℕ → ℝ → ℝ → ℝ) (X Y : Fin d → ℝ)
variable (s : Fin d → C) (Q : Matrix (Fin d) (Fin d) ℂ)

variable {W : Type*} [MeasurableSpace W]
variable {U V : W → ℝ} {raw chart : W → Fin d → ℝ}
variable {q0 : W → Matrix (Fin d) (Fin d) ℂ}
variable (hr : Measurable raw) (hy : Measurable chart) (hq : Measurable q0)
variable (hP : ∀ n, Measurable (Function.uncurry (P n)))
variable (h₁ : Measurable p.χ₁) (h₂ : Measurable p.χ₂)

theorem factor_prod {q : ℝ} (h₁ : 0 < q) (h₂ : q < 1) (r x y : ℝ) :
    Multipliable (fun n : ℕ => bohrMehlerDenomFactor (r*q^n) x y) := by
  have hs (k : ℕ) (hk : k ≠ 0) : Summable (fun n : ℕ => (r*q^n)^k) := by
    have hu := (summable_geometric_of_lt_one (pow_nonneg h₁.le k)
      (pow_lt_one₀ h₁.le h₂ hk)).mul_left (r^k)
    simpa only [mul_pow,pow_right_comm q _ k] using hu
  have ht := ((hs 4 (by decide)).sub ((hs 3 (by decide)).mul_left (4*x*y))).add
      ((hs 2 (by decide)).mul_left (4*(x^2+y^2)-2))
  have he := ht.sub ((hs 1 (by decide)).mul_left (4*x*y))
  refine (Real.multipliable_one_add_of_summable he).congr ?_
  intro n
  unfold bohrMehlerDenomFactor
  ring

include hl

theorem mehler_meas (hu : Measurable U) (hv : Measurable V) :
    Measurable (fun w => bohrMehlerKernel lam (U w) (V w)) := by
  let q := canonicalHeatQ lam
  let a := bohrRawRadius lam
  let G (n : ℕ) (w : W) := bohrMehlerDenomFactor (q^2*q^n) (U w/a) (V w/a)
  have he : Measurable (fun w => ∏' n, G n w) := by
    have ht (s : Finset ℕ) : Measurable fun w => ∏ n ∈ s, G n w :=
      Finset.measurable_prod s fun _ _ => by unfold G bohrMehlerDenomFactor;fun_prop
    refine measurable_of_tendsto_metrizable (fun n => ht (Finset.range n))
      (tendsto_pi_nhds.mpr fun w => ?_)
    exact (factor_prod (q := q) (exp_pos _) (exp_lt_one_iff.mpr (neg_lt_zero.mpr hl))
      (q^2) (U w/a) (V w/a)).hasProd.tendsto_prod_nat
  exact measurable_const.div he

theorem image_measurable (b₀ : ℝ) (n : ℕ) (hu : Measurable U) (hv : Measurable V) :
    Measurable (fun w => sourceImage lam b₀ n (U w) (V w)) := by
  unfold sourceImage
  dsimp only
  split
  · exact measurable_const.mul ((imageKernel_meas lam measurable_const hu hv).div
      (measurable_const.mul (mehler_meas hl hu hv)))
  · exact measurable_const

#print axioms factor_prod
#print axioms mehler_meas
#print axioms image_measurable
end SixBirdsBH.Replica.Gravitational.WallInverse
