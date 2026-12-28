import SixBirdsBH.Replica.Gravitational.WallFeatureMarginal
import SixBirdsBH.Replica.Gravitational.WallGaussianEdge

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

def nativeLocations (Y : Fin d → ℝ) (i : Fin d × Fin d) : ℝ × ℝ :=
  (Y i.1,Y i.2)

include hY in
theorem location_gram (i j : Fin d × Fin d) :
    inner ℝ (sampleVector hl h₀ (nativeLocations Y) i) (sampleVector hl h₀ (nativeLocations Y) j) =
      ∫ p, rawProbe lam (Y i.1) (Y i.2) p * rawProbe lam (Y j.1) (Y j.2) p ∂channelLaw lam b₀ :=
  sample_gram hl h₀ _ (fun k => ⟨hY k.1,hY k.2⟩) i j

def nativeEdge (i j : Fin d) : Edge (iid (Fin d × Fin d)) d (grain d S) where
  wind := wind lam (sourceImage lam b₀) X (Y i) (Y j)
  polynomial := P (pairHead d) (Y i) (Y j)
  variance := sampleVariance hl h₀ (nativeLocations Y) (i,j)
  field := fun z => sampleField hl h₀ (nativeLocations Y) z (i,j)
  spec := PairBudget.probe_law hl h₀ h X (nativeLocations Y) (i,j) ⟨hY i,hY j⟩

def nativePanel : Panel E (iid (Fin d × Fin d)) d (grain d S) :=
  fun u v i j => nativeEdge hl h₀ h X Y hY (σ ⟨u,i⟩) (σ ⟨v,j⟩)

theorem panel_wind (u v : C) (i : E u) (j : E v) :
    (nativePanel hl h₀ h X Y hY σ u v i j).wind =
      wind lam (sourceImage lam b₀) X (Y (σ ⟨u,i⟩)) (Y (σ ⟨v,j⟩)) := rfl

#print axioms nativeLocations
#print axioms location_gram
#print axioms nativeEdge
#print axioms nativePanel
#print axioms panel_wind
end SixBirdsBH.Replica.Gravitational.WallInverse
