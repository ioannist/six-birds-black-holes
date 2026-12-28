import SixBirdsBH.Replica.Gravitational.WallWidthBranch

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

include hΩ hp hY hl hΦ hd in
theorem trace_bound (hQ : Core Q d M) (σ : (Σ k, E k) ≃ Fin d) :
    |weightedTrace Y p σ Q lam| ≤ size C * (billing A R m * (1+M)) := by
  have hw := price_window Y p hΩ σ hd hY hp (span_nn hl p hΦ)
    (chamber_mesh hl p hΦ hY σ)
  have he := connected_shift hQ (G := fun _ _ _ _ _ _ => 0)
    (F := chartTriple Y p σ lam) hp.nn_bill (by
      intro v i u w j k
      rw [sub_zero,chartTriple,filterWeight,physical,abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (response_pair hw _ _)).trans
        (hw.weight _ _ _ _ _ _))
  have hz : Joint.gamma (fun _ _ _ _ _ _ => 0) Q d = 0 := by
    simp [Joint.gamma,weightMean]
  rw [hz,sub_zero] at he
  exact he

def rareConstant (lam : ℝ) (p : Tags) (M B : ℝ) :=
  |scaleCost M (B*8705) p.Ω (totalSpan p lam) 1| / (4*wall lam)^2

theorem rare_le_fee (X : Fin d → ℝ) (M B : ℝ) :
    rareCharge hl p M B X ≤ rareConstant lam p M B * fee hl X := by
  have := wall_pos hl
  unfold rareCharge rareConstant fee
  by_cases hb : X ∈ bad hl d
  · rw [indicator_of_mem hb,indicator_of_mem hb,mul_add,div_mul_cancel₀ _ (by positivity)]
    exact (le_abs_self _).trans (le_add_of_nonneg_left (by positivity))
  · rw [indicator_of_notMem hb,indicator_of_notMem hb]
    positivity

#print axioms trace_bound
#print axioms rareConstant
#print axioms rare_le_fee
end SixBirdsBH.Replica.Gravitational.WallInverse
