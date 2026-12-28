import SixBirdsBH.Closure.Smoothness.RetimedJointExponents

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

/-- Select the clock for both the ordinary-to-sharp overlap and
    the rank companion, then take the physical width once, before
    either mask or any choice of coframe position. -/
theorem installed {E : Type} [AddCommGroup E] [Module ℝ E]
    {u v w : ℝ} (front suffix band late : Constants) (G K : ℝ)
    (hak : a < k) (hk : k < 1/2) (t : Late.Window u v w a k)
    (hc : 0 < c) (hl : 0 < ℓ) {b d : ℝ} (hb : 0 < b) (hd : 0 < d)
    (B : ℝ → ℝ) (hw : ∀ᶠ m in atTop, b*m^(2/3:ℝ) ≤ B m ∧ B m ≤ d*m^(2/3:ℝ)) :
    ∀ᶠ m in atTop, (0 < B m ∧ 1 ≤ m/B m) ∧
      (∀ y : ℝ, 1 ≤ y →
       m^2/(B m)^4*Real.sqrt (B m/m)*(y^(-8:ℝ)/y^(-4-t.σ)) ≤
         (m/B m)^Piece.active.power k/m^2) ∧
      Pieces.CompactPoint E I J R (front.use (innerList false)) G K c k ℓ m (B m) ∧
      Pieces.CompactPoint E I J R (suffix.use (innerList true)) G K c k ℓ m (B m) ∧
      Pieces.ExteriorPoint E I J R (band.use (outerList .rank)) c k ℓ m (B m) ∧
      Pieces.ExteriorPoint E I J R
        (late.use (outerList (.late _ (Late.room t.s (t.slow.trans hak) hk t.band)))) c k ℓ m (B m) := by
  have he := physical_width hb hd hl B hw
  have ht := four_regions (E:=E) (I:=I) (J:=J) (R:=R) front suffix band late G K
    t.s (t.slow.trans hak) hk t.band hc hl
    (by positivity : 0 < ℓ^(1/3:ℝ)/b) B (he.mono fun _ h => ⟨h.1,h.2.2⟩)
  filter_upwards [ht,he,eventually_gt_atTop 0] with m h hm hp
  exact ⟨⟨hm.1,hm.2.1⟩,fun y hy => sound_cost (t.slow.trans (hak.trans hk))
    hy hp hm.1 hm.2.1 k,h⟩
end Scale
end Source

#print axioms Source.Scale.installed
end SixBirdsBH.Closure.Smoothness.NarrowStation
