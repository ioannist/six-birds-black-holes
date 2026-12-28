import SixBirdsBH.Replica.Gravitational.WallFeaturePanel
import SixBirdsBH.Replica.Gravitational.WallGaussianReturn

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.WallInverse
open Filter MeasureTheory MeasureTheory.Measure Set Real
open scoped ENNReal Topology Interval
set_option maxHeartbeats 650000

variable {lam b₀ B b x y t K M : ℝ} {n : ℕ}
variable {W : Type*} [MeasurableSpace W]
variable (hl : 0 < lam) (h₀ : 0 < b₀) (hB : 0 < B) (hb : b ∈ Icc b₀ B)

open SoftClock

open ProbabilityTheory
open scoped NNReal
variable {I : Type*} [Fintype I] [DecidableEq I]

variable {d : ℕ} {S : ℝ} {P : ℕ → ℝ → ℝ → ℝ}

variable (h : PairBudget hl b₀ P S d)
variable (X Y : Fin d → ℝ) (hY : ∀ i, |Y i| ≤ chamber lam)
variable {C : Type*} {E : C → Type*} (σ : (Σ u, E u) ≃ Fin d)

open Joint Matrix SixBirdsBH.Replica.Scrambling
open scoped Matrix Matrix.Norms.L2Operator
local instance {I : Type*} : MeasurableSpace (Matrix I I ℂ) := borel _
local instance {I : Type*} : BorelSpace (Matrix I I ℂ) := ⟨rfl⟩
variable [Fintype C] [DecidableEq C] [∀ u, Fintype (E u)] [∀ u, DecidableEq (E u)]
variable {Q : Matrix (Σ u, E u) (Σ u, E u) ℂ} {δ Ω : ℝ} {χ ψ : ℝ → ℝ}
variable {e : ∀ u, E u → ℝ} {G : ∀ v, E v → ∀ u w, E u → E w → ℝ}

/-- Both conditional estimates at the original degree, using one evaluation
of the full channel and the literal signed winding on the raw wall draw. -/
theorem native_fields (hS : 0 ≤ S) (hq : Core Q d M)
    (F : ∀ u v, E u → E v → ℝ) (hf : ∀ u v i j, |F u v i j| ≤ B)
    (hz : ∀ v j, F v v j j = 0) (hw : Window e G Ω δ B χ ψ) :
    let A := nativePanel hl h₀ h X Y hY σ
    let ν := (iid (Fin d × Fin d)).prod (joint E)
    Integrable (oneGrid A F Q) ν ∧
    Integrable (fun s => Joint.twice (filterWeight e (observedPair A G s.1) Ω χ ψ) Q s.2 / (d:ℝ)) ν ∧
    |(∫ s, oneGrid A F Q s / (d:ℝ) ∂ν) - oneAffine A F / d| ≤ B*(100*grain d S^2) ∧
    |(∫ s, Joint.twice (filterWeight e (observedPair A G s.1) Ω χ ψ) Q s.2 / (d:ℝ) ∂ν) -
      uncorrelated (filterWeight e (linearPair A G) Ω χ ψ) d / (d:ℝ) -
      Joint.gamma (filterWeight e G Ω χ ψ) Q d / d| ≤ twiceBill d M B Ω δ (size C) (grain d S) := by
  intro A ν
  exact ⟨(one_integral A F Q).1,(collapse_twice A Q e G Ω χ ψ).1,
    field_once hq A F hf hz,field_twice hq A hw (by unfold grain bohrLatentScale;positivity)⟩

#print axioms native_fields
end SixBirdsBH.Replica.Gravitational.WallInverse
