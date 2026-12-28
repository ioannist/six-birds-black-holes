import SixBirdsBH.Closure.Smoothness.JTTracking
import SixBirdsBH.Closure.Smoothness.JTProtocol
import SixBirdsBH.Closure.Smoothness.JTRetirement

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.JTCollector
open scoped Matrix Kronecker Matrix.Norms.L2Operator InnerProductSpace
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Replica.Scrambling
open SixBirdsBH.Access SixBirdsBH.Recovery
open Filter
open scoped Topology
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1300000
variable {F R J : Type} [Fintype F] [DecidableEq F] [Fintype R] [DecidableEq R]
    [Fintype J] [DecidableEq J] {n m : ℕ} {d η τ t r : ℝ}
open ProtectedSlots OccupiedNativeInlet OccupiedBank OccupiedContact
open OccupiedRecordReturn ProtectedRecovery CompletedFlaggedBell
open NormalRecordPrices NormalRecordExtension NormalRecordRestriction
open SixBirdsBH.Closure.Approximate.SelectedEarlyEstimate
open ProtectedChartReturn HeldDiary
variable {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

open FinitePlan Retirement

/-- All functions with an s argument may use the complete finite
design. Threshold, compact difference and vacuum prices may *also*
depend on the selected common stiffness. None reads a decoder or a
future state. N here is the warm moment bound, j the number of fields. -/
theorem one_choice (P : Rules) (n : ℕ) (N : ℝ)
    (a δ K M p R : (ℕ → ℕ) → ℝ)
    (hd : ∀ s, 0 < δ s) (hp : ∀ s, 0 < p s)
    (threshold change vacuum : (ℕ → ℕ) → ℝ → ℝ) :
    ∃ (s : ℕ → ℕ) (L : ℝ) (j : ℕ),
      Fits P s n (margin N) ∧
      (∑ i ∈ Finset.range n, cost P s i) < signal N / 16 ∧
      Safe L (a s) (min (δ s) (margin N/16)) (K s) (M s) (p s) (R s) ∧
      threshold s L < (j:ℝ) ∧ 0 < j ∧
      240*Real.pi*(change s L/2+vacuum s L) < (j:ℝ) ∧
      ∀ κ B Φ : ℝ, 0 < κ → 1/10 ≤ B →
        κ * ((j/(24*Real.pi))*B - change s L/2 - vacuum s L) ≤ Φ → 0 < Φ := by
  obtain ⟨s,hs⟩ := fixed P n N
  have hm := (settings N).1
  obtain ⟨L,j,hl,hj⟩ := member (a s) (min (δ s) (margin N/16)) (K s) (M s) (p s) (R s)
    (lt_min (hd s) (by positivity)) (hp s) (threshold s) (change s) (vacuum s)
  refine ⟨s,L,j,hs,?_,hl,hj⟩
  linarith [total hm hs,(settings N).2.2.1]

open scoped ComplexOrder MatrixOrder CStarAlgebra
variable {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
open Sectors
variable {e : Occ Unit → G}
variable {basis0 : Full Unit R → G} (h : Orthonormal ℂ basis0)
variable {σ : Density (Side Unit R)}
variable {μ : Tests Unit G →ₗ[ℂ] ℂ}
open ThreeRealizations PhysicalRealizationGeometry
variable (B : Mat Pair →⋆ₐ[ℂ] A) (ref : Mat Qubit →⋆ₐ[ℂ] A)
    (ω ν : A →ₚ[ℂ] ℂ)
variable {N : ℝ} {P : Rules} {s : ℕ → ℕ}

/-- Only the displacement is charged to selected memory. All
other controls are charged before the restriction, using a single
choice of settings for all normal radiation readouts. -/
theorem simultaneous (hs : Fits P s n (margin N))
    (p : Passage G H K N σ (originalState basis0 σ) (fun u => (μ u).re))
    (f r : Word Unit)
    (hν : Exhaust (localBit B) ref bitRead ν h μ f r)
    (z : Trial H P s n (fun x => (ν x).re) (fun x => (ω x).re))
    (hω : ω 1 = 1) (hBR : ∀ X Y, Commute (B X) (ref Y))
    (region : Set A)
    (locality : ∀ X y, Commute parity X → y ∈ region → Commute (B X) y)
    (outside : ∀ X y, y ∈ region → Commute (ref X) y)
    (M pH : ℝ) (hm : 0 < M) :
    63999/64000 ≤ cstarHeldMemoryBellOverlap ω (B.comp physical) ref ∧
    ∀ C : Bit →CP A, C 1 = 1 → (∀ y, C y ∈ region) →
      cstarDecoderBellOverlap ω ref (liftDecoder C) ≤ 32001/64000 := by
  have ht := common h B ref ω ν p f r hν (trial (settings N).1 hs z)
    hω hBR region locality outside M pH hm
  exact ⟨ht.1,fun C hu hg => (ht.2 C hu hg).2.2.2.2⟩

#print axioms one_choice
#print axioms simultaneous
end SixBirdsBH.Closure.Smoothness.JTCollector
