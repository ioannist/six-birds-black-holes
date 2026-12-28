import SixBirdsBH.Replica.Gravitational.WallWidthSource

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

theorem compare_draw (hΦ : 0 < p.Φ) (hΩ : 0 < p.Ω) (hS : 0 ≤ S)
    (hp : BareBound lam p A R m) (hY : ∀ i, |Y i| ≤ chamber lam)
    (h : PairBudget hl b₀ P S d)
    (hj : 0 < j) (hjd : j ≤ d) (hK : size C ≤ d) (hL : 0 ≤ L)
    (hw : X ∉ bad hl d → WidthOn lam p Y L) (hc : chartCore s Q j M) :
    |rateA hl h₀ p P X Y s Q - affineFirst p lam (sourceImage lam b₀) X Y| ≤
      billing A R m * (100*grain d S^2) ∧
    |rateQ hl h₀ p P X Y s Q - rateC p Y s Q lam / (d:ℝ) -
        affineSecond p lam (sourceImage lam b₀) X Y| ≤
      twiceBill d M (billing A R m) p.Ω (diameter L j d) (size C) (grain d S) +
        rareConstant lam p M (billing A R m) * fee hl X ∧
    |rateC p Y s Q lam| ≤ size C * (billing A R m * (1+M)) := by
  have he := on_every_branch hl h₀ p hΦ hY h hΩ hS hp hc.2 hc.1 hj hjd hK hL hw
  refine ⟨he.1,?_,trace_bound hl p hΦ h.dim hY hΩ hp hc.2 (rankEquiv s)⟩
  rw [sub_right_comm]
  exact he.2.trans (add_le_add le_rfl (rare_le_fee hl p X M (billing A R m)))

#print axioms compare_draw
end SixBirdsBH.Replica.Gravitational.WallInverse
