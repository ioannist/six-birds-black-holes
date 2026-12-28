import SixBirdsBH.Replica.Gravitational.WallWidthCharge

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

open Joint
variable {M Ω D r δ T : ℝ} (hM : 0 ≤ M) (hB : 0 ≤ B) (ho : 0 < Ω)

open Matrix SoftClock SixBirdsBH.Replica.Scrambling
open scoped Matrix Matrix.Norms.L2Operator
local instance {I : Type*} : MeasurableSpace (Matrix I I ℂ) := borel _
local instance {I : Type*} : BorelSpace (Matrix I I ℂ) := ⟨rfl⟩
variable [Fintype C] [DecidableEq C] [∀ k, Fintype (E k)] [∀ k, DecidableEq (E k)]
variable {Q : Matrix (Σ u, E u) (Σ u, E u) ℂ} {P : ℕ → ℝ → ℝ → ℝ}
variable (hY : ∀ i, |Y i| ≤ chamber lam) (h : PairBudget hl b₀ P S d)
variable (hΩ : 0 < p.Ω) (hS : 0 ≤ S) (hp : BareBound lam p A R m)

def rareCharge (hl : 0 < lam) (p : Tags) (M B : ℝ) (X : Fin d → ℝ) :=
  (bad hl d).indicator (fun _ => scaleCost M (B*8705) p.Ω (totalSpan p lam) 1) X

include hΩ hS hΦ hp

theorem on_every_branch (hQ : Core Q d M) (hσ : Aligned σ j) (hj : 0 < j) (hjd : j ≤ d)
    (hK : size C ≤ d) (hL : 0 ≤ L)
    (hw : X ∉ bad hl d → WidthOn lam p Y L) :
    |weightedFirst hl h₀ X Y p σ hY h Q -
      affineFirst p lam (sourceImage lam b₀) X Y| ≤ billing A R m * (100*grain d S^2) ∧
    |weightedSecond hl h₀ X Y p σ hY h Q -
      affineSecond p lam (sourceImage lam b₀) X Y - weightedTrace Y p σ Q lam / (d:ℝ)| ≤
        twiceBill d M (billing A R m) p.Ω (diameter L j d) (size C) (grain d S) +
          rareCharge hl p M (billing A R m) X := by
  have hh : 0 ≤ diameter L j d := by unfold diameter; positivity
  unfold rareCharge
  by_cases hb : X ∈ bad hl d
  · rw [indicator_of_mem hb]
    have he := conditional_tag_bounds hl h₀ X Y p hΩ σ hY h Q hS hQ hp
      (span_nn hl p hΦ) (chamber_mesh hl p hΦ hY σ)
    exact ⟨he.1,he.2.trans (twice_bad ((sq_nonneg _).trans hQ.norm) hp.nn_bill hΩ hK
      (by unfold size;positivity) (by exact_mod_cast h.dim) (span_nn hl p hΦ) hh)⟩
  · rw [indicator_of_notMem hb,add_zero]
    exact conditional_tag_bounds hl h₀ X Y p hΩ σ hY h Q hS hQ hp hh
      (Aligned.mesh p hσ (hw hb) hj hjd)

#print axioms rareCharge
#print axioms on_every_branch
end SixBirdsBH.Replica.Gravitational.WallInverse
