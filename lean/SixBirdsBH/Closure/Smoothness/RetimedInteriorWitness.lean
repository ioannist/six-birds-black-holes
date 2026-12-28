import SixBirdsBH.Closure.Smoothness.RetimedCommonTensor
import SixBirdsBH.Closure.Smoothness.RetimedReleasedReserve

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.NarrowStation
set_option maxHeartbeats 1050000
open scoped Matrix Kronecker Topology
open Filter
namespace Source
variable {A : Type*} [Ring A] [Algebra ℂ A]
variable {P F G Z : A}

open SixBirdsQGGR SixBirdsBH.Evaporation WholeRadiationChart
open TaggedRadiationContact OccupiedContact
open scoped Matrix.Norms.Operator
set_option synthInstance.maxSize 1500
variable {R I J : Type} [Fintype R] [DecidableEq R] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J]
variable {D S : Type}
namespace Live

open SixBirdsBH.Singularity.MatchedSource SixBirdsBH.Singularity.MatchedSource.Sphere
open SixBirdsBH.Singularity.MatchedHistory SixBirdsBH.Singularity.MatchedHistoryCoframeAndStock
open Retimed Scale
variable {E : Type} [AddCommGroup E] [Module ℝ E] {Λ Ω Y : Type}
    {l : Filter Λ} [NeBot l] {G K c k B ℓ M : ℝ} {e : Fin 8 → Envelope}

/-- The output of one stress observation carries its actual
raw total and its upper bound, on every internal mask and
every normalized physical input including the reference. -/
def Observed (R : Type) [Fintype R] [DecidableEq R]
    (slots : Fin 8 → MatchedStressSlot I) (budget value : ℝ) : Prop :=
  (∑ i, (slots i).stressVal) ≤ budget ∧
  ∀ (active : Fin 8 → Bool) (ρ : Density (R × I)),
    ∑ i, slotUnconditionedStress (slots i) (active i) ρ.matrix = (value:ℂ)

namespace HistoryAt
variable (h : HistoryAt Y Ω Λ E l) (y : Y)

def compactSlots (s : Fin 8 → FactorizedCQStep I J) (g j : Form) (κ q : ℝ)
    (u v : Fin 4) (i : Fin 8) :=
  slot (s i) (compactRead g j κ q ((h.model y).terms i) u v)

def Inside (I J R : Type) [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype R] [DecidableEq R] (g j A : Form) (p q κ c : ℝ) :=
  ∀ w : Ω, ∀ (s : Fin 8 → FactorizedCQStep I J) (u v : Fin 4),
    Positive (kinetic g (remainder g j A (h.known w y) κ) p) ∧
    Observed R (h.compactSlots y s g j κ q u v) (c/2)
      (compactRead g j κ q (h.known w y) u v)

theorem inside (law : Pieces.CompactPoint E I J R e G K c k ℓ M B)
    (g j A : Form) (p q κ : ℝ) (hq : 0 < q)
    (hg : ∀ x y, |g x y| ≤ |G|) (hj : ∀ x y, |j x y| ≤ |K|)
    (hf : ∀ v, q*c*dotProduct v v ≤ test (kinetic g A p) v)
    (hc : ∀ i x z, |(κ • (h.model y).terms i) x z| ≤
      q*(share 7 c/amplify G K+(e i).raw k ℓ M B)) :
    h.Inside y I J R g j A p q κ c := by
  intro w s u v
  rw [h.identify]
  exact law g j A p q κ hq hg hj hf (h.model y) hc s u v

theorem released {a u v w d : ℝ} {t : Late.Loaded u v w d a k} {suffix : Constants}
    (law : Late.Released t E I J R suffix G K c ℓ M B)
    (g j A : Form) (p q κ : ℝ) (hq : 0 < q) (hi : j*g = 1)
    (hg : ∀ x y, |g x y| ≤ |G|) (hj : ∀ x y, |j x y| ≤ |K|)
    (hf : ∀ v, q*c*dotProduct v v ≤ test (kinetic g A p) v)
    (age U L₀ : ℝ) (hy : 1 ≤ age) (hu : 0 < U) (hl : 0 ≤ L₀)
    (hY : 1 ≤ q*U*age^t.σ) (hw : (1+8*|K| * |G|)*U*L₀ ≤ |suffix.width 1|)
    (hL : ∀ i w, |rev g j (κ • (h.model y).terms 1) i w| ≤
      L₀*Scale.L ℓ M^suffix.logs 1*(M^2/B^4) * min 1 ((M/B)^d*age^(-t.p)))
    (rest : ∀ i, i ≠ 1 → ∀ x z, |(κ • (h.model y).terms i) x z| ≤
      q*(share 7 c/amplify G K+(suffix.use (innerList true) i).raw k ℓ M B)) :
    h.Inside y I J R g j A p q κ c := by
  intro z s i r
  rw [h.identify]
  exact law g j A p q κ hq hi hg hj hf (h.model y) age U L₀ hy hu hl hY hw hL rest s i r
end HistoryAt
end Live
end Source

#print axioms Source.Live.Observed
#print axioms Source.Live.HistoryAt.compactSlots
#print axioms Source.Live.HistoryAt.Inside
#print axioms Source.Live.HistoryAt.inside
#print axioms Source.Live.HistoryAt.released
end SixBirdsBH.Closure.Smoothness.NarrowStation
