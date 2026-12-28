import SixBirdsBH.Replica.Gravitational.WallGaussianDecay

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.WallInverse
open Filter MeasureTheory MeasureTheory.Measure Set Real
open scoped ENNReal Topology Interval
set_option maxHeartbeats 650000

open Joint
variable {c L M B Ω S : ℝ} {T : Type*} {l : Filter T} {A J d K : T → ℝ}

open Matrix SixBirdsBH.Replica.Scrambling
open scoped Matrix Matrix.Norms.L2Operator
local instance {I : Type*} : MeasurableSpace (Matrix I I ℂ) := borel _
local instance {I : Type*} : BorelSpace (Matrix I I ℂ) := ⟨rfl⟩
variable {C W : T → Type*} [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)]
variable {E : ∀ i, C i → Type*} [∀ i u, Fintype (E i u)] [∀ i u, DecidableEq (E i u)]
variable [∀ i, MeasurableSpace (W i)] {μ : ∀ i, Measure (W i)} [∀ i, IsProbabilityMeasure (μ i)]
variable {Q : ∀ i, Matrix (Σ u, E i u) (Σ u, E i u) ℂ}
variable {e : ∀ i u, E i u → ℝ} {G : ∀ i v, E i v → ∀ u w, E i u → E i w → ℝ}
variable {P : ∀ i u v, E i u → E i v → ℝ} {χ ψ : ℝ → ℝ}

/-- Conditional cost at the required inverse-dimension scale on both
physical grids. The same field and reference chart enter both. -/
theorem conditional_fields
    (sch : Schedule l c L A J d (fun i => size (C i)))
    (Y : ∀ i, Panel (E i) (μ i) (A i) (radiusPair (A i) S))
    (hS : 0 ≤ S)
    (hq : ∀ᶠ i in l, Core (Q i) (A i) M)
    (hp : ∀ᶠ i in l, (∀ u v j k, |P i u v j k| ≤ B) ∧ (∀ v j, P i v v j j = 0))
    (hw : ∀ᶠ i in l, Window (e i) (G i) Ω (d i) B χ ψ) :
    Tendsto (fun i => A i *
      ((∫ s, oneGrid (Y i) (P i) (Q i) s / A i ∂(μ i).prod (joint (E i))) -
        oneAffine (Y i) (P i) / A i)) l (𝓝 0) ∧
    Tendsto (fun i => A i *
      ((∫ s, twice (filterWeight (e i) (observedPair (Y i) (G i) s.1) Ω χ ψ) (Q i) s.2 /
        A i ∂(μ i).prod (joint (E i))) -
        uncorrelated (filterWeight (e i) (linearPair (Y i) (G i)) Ω χ ψ) (A i)/A i -
        gamma (filterWeight (e i) (G i) Ω χ ψ) (Q i) (A i)/A i)) l (𝓝 0) := by
  obtain ⟨h₁,h₂⟩ := fields_decay sch hS B M Ω
  refine ⟨scaled_limit sch ?_ h₁,scaled_limit sch ?_ h₂⟩
  · filter_upwards [hq,hp] with i h t
    exact field_once h (Y i) (P i) t.1 t.2
  · filter_upwards [hq,hw] with i h t
    have hd := h.positive
    exact field_twice h (Y i) t (by unfold radiusPair; positivity)

#print axioms conditional_fields
end SixBirdsBH.Replica.Gravitational.WallInverse
