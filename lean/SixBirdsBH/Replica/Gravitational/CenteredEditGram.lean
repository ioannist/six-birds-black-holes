import SixBirdsBH.Replica.Gravitational.CenteredEditLink

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.CenteredEdit
open Matrix Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Matrix BigOperators Matrix.Norms.L2Operator
set_option maxHeartbeats 960000
open SoftClock TwinRecord HardRecord BohrSpectralQuantiles BohrBeyEquilibrium BohrThermalEmissionContinuumReturn BohrBeyRigidity
variable {l a C β lo hi Φ M K L q g Ω T F S : ℝ} {D : ℕ}
variable {W : Type*} [MeasurableSpace W]

open SourceLimit
variable {n : ℕ → ℕ} {δ ε η r : ℝ} {k m : ℕ}

open MarkedLimit
variable {P Q G U V : ℝ} {X Y Z : Coupling D}


variable {s : Setup} {F G H J : RV}

def cov (s : Setup) (F G : RV) (d : ℕ) := exactCenteredCovC (μ s d) (F d) (G d)

theorem gram_self (s : Setup) (F : RV) (d : ℕ) :
    cov s F F d = ((∫ w, ‖center (μ s d) (F d) w‖^2 ∂μ s d:ℝ):ℂ) := by
  rw [←integral_complex_ofReal]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  change center (μ s d) (F d) w * star (center (μ s d) (F d) w) = _
  rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq]

theorem bounded_diag {z : ℂ}
    (h : Tendsto (fun j => cov s F F (n j)) atTop (𝓝 z)) :
    ∃ B, ∀ j, (∫ w, ‖center (μ s (n j)) (F (n j)) w‖^2 ∂μ s (n j)) ≤ B := by
  obtain ⟨B,hB⟩ := h.norm.bddAbove_range
  refine ⟨B,fun j => ?_⟩
  have he : ‖cov s F F (n j)‖ ≤ B := hB ⟨j,rfl⟩
  rw [gram_self,Complex.norm_real,Real.norm_of_nonneg
    (integral_nonneg (fun _ => sq_nonneg _))] at he
  exact he

theorem Link.pair_bounded (hx : Link s F G) (hy : Link s H J)
    (hn : Tendsto n atTop atTop) (hd : ∀ i, 2 ≤ n i)
    (ha : ∃ A, ∀ i, (∫ w, ‖center (μ s (n i)) (F (n i)) w‖^2 ∂μ s (n i)) ≤ A)
    (hb : ∃ B, ∀ i, (∫ w, ‖center (μ s (n i)) (H (n i)) w‖^2 ∂μ s (n i)) ≤ B) :
    Tendsto (fun i => cov s G J (n i) - cov s F H (n i)) atTop (𝓝 0) := by
  obtain ⟨A,hA⟩ := ha
  obtain ⟨B,hB⟩ := hb
  have ht := exactCenteredCovC_tendsto_zero (Ω:=fun _ => World)
    (fun i => μ s (n i)) (fun i => F (n i)) (fun i => H (n i))
    (fun i => residual s F G (n i)) (fun i => residual s H J (n i))
    (fun i => correction s F G (n i)) (fun i => correction s H J (n i))
    (fun i => hx.left _ (hd i)) (fun i => hy.left _ (hd i))
    (fun i => hx.lp _ (hd i)) (fun i => hy.lp _ (hd i))
    (show (0:ℝ) ≤ max 0 (max A B) from le_max_left _ _)
    (fun i => (hA i).trans ((le_max_left _ _).trans (le_max_right _ _)))
    (fun i => (hB i).trans ((le_max_right _ _).trans (le_max_right _ _)))
    (hx.near.comp hn) (hy.near.comp hn)
  simpa only [link_eq] using ht

theorem Link.pair (hx : Link s F G) (hy : Link s H J)
    (hn : Tendsto n atTop atTop) (hd : ∀ i, 2 ≤ n i)
    {z z' : ℂ} (ha : Tendsto (fun i => cov s F F (n i)) atTop (𝓝 z))
    (hb : Tendsto (fun i => cov s H H (n i)) atTop (𝓝 z')) :
    Tendsto (fun i => cov s G J (n i) - cov s F H (n i)) atTop (𝓝 0) :=
  hx.pair_bounded hy hn hd (bounded_diag ha) (bounded_diag hb)

#print axioms Link.pair_bounded
#print axioms cov
#print axioms gram_self
#print axioms bounded_diag
#print axioms Link.pair
end SixBirdsBH.Replica.Gravitational.CenteredEdit
