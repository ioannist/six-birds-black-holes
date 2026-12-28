import SixBirdsBH.Closure.Smoothness.RetimedPhysicalCharges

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

namespace Envelope

def cost (e : Envelope) (N : ℕ) (c k ℓ m B : ℝ) :=
  share N c + e.raw k ℓ m B

theorem nonneg (e : Envelope) (N : ℕ) (k ℓ : ℝ) (hc : 0 < c) (hm : 0 < M)
    {B : ℝ} (hb : 0 < B) : 0 ≤ e.cost N c k ℓ M B := by
  have := e.hm
  have := e.hh
  unfold cost raw share L
  positivity

/-- Select the member for the full input list before specifying any
    point or mask. The prices contain the actual dimensional factors. -/
theorem sum (e : Fin (N+1) → Envelope) (hk : k ∈ Set.Ioo (0:ℝ) 1)
    (hc : 0 < c) (hl : 0 < ℓ) (hh : 0 < H) (B : ℝ → ℝ)
    (ha : ∀ᶠ m in atTop, 0 < B m ∧ m/B m ≤ H*(m/ℓ)^(1/3:ℝ)) :
    ∀ᶠ m in atTop, let u := fun i => (e i).cost N c k ℓ m (B m)
    (∀ i, 0 ≤ u i) ∧ (∑ i, u i) ≤ c/64 := by
  obtain ⟨hb,hw⟩ := width hl hh B ha
  let v := fun i => ((e i).bill hk hb).price N c ℓ (fun t => t/B t)
  have ht : ∀ i, Tendsto (v i) atTop (𝓝 (share N c)) :=
    fun i => ((e i).bill hk hb).limit c N hl hb _ hw
  filter_upwards [late ht (shares hc N),ha,hw,eventually_gt_atTop 0] with m he hs hr hm
  refine ⟨fun i => (e i).nonneg N k ℓ hc hm hs.1, le_trans ?_ he⟩
  apply Finset.sum_le_sum
  intro i _
  exact (e i).convert hk hm hb B hs.1 hr.2 le_rfl

theorem compact (e : Fin (N+1) → Envelope) (hk : k ∈ Set.Ioo (0:ℝ) 1)
    (hc : 0 < c) (hl : 0 < ℓ) (hh : 0 < H) (B : ℝ → ℝ)
    (ha : ∀ᶠ m in atTop, 0 < B m ∧ m/B m ≤ H*(m/ℓ)^(1/3:ℝ)) :
    ∀ᶠ m in atTop, ∀ (g j A : Form) (p q κ : ℝ), 0 < q →
      (∀ v, q*c*dotProduct v v ≤ test (kinetic g A p) v) →
      ∀ T : Fin (N+1) → Form,
      (∀ i x y, |rev g j (κ • T i) x y| ≤ q*((e i).cost N c k ℓ m (B m)/4)) →
      ∀ (s : Fin (N+1) → FactorizedCQStep I J) (x y : Fin 4),
        Positive (kinetic g (remainder g j A (∑ i, T i) κ) p) ∧
        (∑ i, (slot (s i) (compactRead g j κ q (T i) x y)).stressVal) ≤ c/2 ∧
        ∀ (b : Fin (N+1) → Bool) (ρ : Density (R × I)),
          ∑ i, slotUnconditionedStress (slot (s i) (compactRead g j κ q (T i) x y)) (b i) ρ.matrix =
            (compactRead g j κ q (∑ i, T i) x y : ℂ) := by
  filter_upwards [sum e hk hc hl hh B ha] with m h
  intro g j A p q κ hq hg T ht s x y
  exact compact_raw hc hq hg T _ h.1 ht (h.2.trans (by linarith)) s x y
end Envelope
end Scale
end Source

#print axioms Source.Scale.Envelope.cost
#print axioms Source.Scale.Envelope.nonneg
#print axioms Source.Scale.Envelope.sum
#print axioms Source.Scale.Envelope.compact
end SixBirdsBH.Closure.Smoothness.NarrowStation
