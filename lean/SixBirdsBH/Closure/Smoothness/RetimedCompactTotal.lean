import SixBirdsBH.Closure.Smoothness.RetimedCoframeCost

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.NarrowStation
set_option maxHeartbeats 1050000
open scoped Matrix Kronecker Topology
open Filter
namespace Source
variable {A : Type*} [Ring A] [Algebra ℂ A]
variable {P F G Z : A}

open SixBirdsBH.Singularity.MatchedSource SixBirdsBH.Singularity.MatchedSource.Sphere
open SixBirdsBH.Singularity.MatchedHistory SixBirdsBH.Singularity.MatchedHistoryCoframeAndStock
open Retimed SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Replica.Scrambling
variable {I J R : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype R] [DecidableEq R]
namespace Scale
variable {W D M a c γ C r k z H ℓ : ℝ} {T : Form} {N : ℕ}

namespace Pieces
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The asserted bounds are on raw physical components at the
    specified rates. The factor q has the actual age and is
    not discarded when comparing at a fixed point. -/
def CompactPoint (E I J R : Type) [AddCommGroup E] [Module ℝ E]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype R] [DecidableEq R]
    (e : Fin 8 → Envelope) (G K c k ℓ m B : ℝ) : Prop :=
  ∀ (g j A : Form) (p q κ : ℝ), 0 < q →
    (∀ x y, |g x y| ≤ |G|) → (∀ x y, |j x y| ≤ |K|) →
    (∀ v, q*c*dotProduct v v ≤ test (kinetic g A p) v) →
    ∀ a : Pieces E, (∀ i x y, |(κ • a.terms i) x y| ≤
      q*(share 7 c/amplify G K+(e i).raw k ℓ m B)) →
    ∀ (s : Fin 8 → FactorizedCQStep I J) (x y : Fin 4),
      Positive (kinetic g (remainder g j A a.measured κ) p) ∧
      (∑ i, (slot (s i) (compactRead g j κ q (a.terms i) x y)).stressVal) ≤ c/2 ∧
      ∀ (b : Fin 8 → Bool) (ρ : Density (R × I)),
        ∑ i, slotUnconditionedStress (slot (s i) (compactRead g j κ q (a.terms i) x y)) (b i) ρ.matrix =
          (compactRead g j κ q a.measured x y : ℂ)

theorem compact_point {E : Type} [AddCommGroup E] [Module ℝ E]
    (e : Fin 8 → Envelope) (G K : ℝ) (hk : k ∈ Set.Ioo (0:ℝ) 1)
    (hc : 0 < c) (hl : 0 < ℓ) (hh : 0 < H) (B : ℝ → ℝ)
    (ha : ∀ᶠ m in atTop, 0 < B m ∧ m/B m ≤ H*(m/ℓ)^(1/3:ℝ)) :
    ∀ᶠ m in atTop, CompactPoint E I J R e G K c k ℓ m (B m) := by
  filter_upwards [Envelope.compact (N:=7) (I:=I) (J:=J) (R:=R)
    (fun i => (e i).boost G K) hk hc hl hh B ha] with m he
  intro g j A p q κ hq hg hj hf a h s x y
  have hh := he g j A p q κ hq hf a.terms
    (fun i => (e i).coframe_entry 7 c k ℓ m (B m) G K hg hj (h i)) s x y
  rw [a.total] at hh
  exact hh
end Pieces
end Scale
end Source

#print axioms Source.Scale.Pieces.CompactPoint
#print axioms Source.Scale.Pieces.compact_point
end SixBirdsBH.Closure.Smoothness.NarrowStation
