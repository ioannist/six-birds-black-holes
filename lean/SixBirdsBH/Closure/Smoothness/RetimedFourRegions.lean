import SixBirdsBH.Closure.Smoothness.RetimedExteriorTotal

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

/-- Fixed chart constants, independent of the member, the point
    and the mask. Only their magnitudes enter the comparison. -/
structure Constants where
  logs : Fin 8 → ℝ
  baseRate : Fin 8 → ℝ
  width : Fin 8 → ℝ

def Constants.use (a : Constants) (v : Fin 8 → Piece) : Fin 8 → Envelope :=
  schedule v a.logs (fun i => |a.baseRate i|) (fun i => |a.width i|)
    (fun _ => abs_nonneg _) (fun _ => abs_nonneg _)

theorem Constants.entry (a : Constants) (v : Fin 8 → Piece) (i : Fin 8) (k ℓ m B : ℝ) :
    (a.use v i).raw k ℓ m B =
    (|a.baseRate i| + |a.width i| * (m/B)^(v i).power k)*L ℓ m^a.logs i/m^2 :=
  rfl

/-- All four kinds of source estimates use the same eventual M.
    The input is pointwise on the actual eight raw contributions.
    The output has the common measured sum and the literal bilinear
    contraction, including the original subtraction. -/
theorem four_regions {E : Type} [AddCommGroup E] [Module ℝ E]
    (front suffix band late : Constants) (G K : ℝ) {σ p : ℝ}
    (hs : 0 < σ) (hsk : σ < k) (hk : k < 1/2) (hp : Late.window k σ p)
    (hc : 0 < c) (hl : 0 < ℓ) (hh : 0 < H) (B : ℝ → ℝ)
    (ha : ∀ᶠ m in atTop, 0 < B m ∧ m/B m ≤ H*(m/ℓ)^(1/3:ℝ)) :
    ∀ᶠ m in atTop,
      Pieces.CompactPoint E I J R (front.use (innerList false)) G K c k ℓ m (B m) ∧
      Pieces.CompactPoint E I J R (suffix.use (innerList true)) G K c k ℓ m (B m) ∧
      Pieces.ExteriorPoint E I J R (band.use (outerList .rank)) c k ℓ m (B m) ∧
      Pieces.ExteriorPoint E I J R
        (late.use (outerList (.late _ (Late.room hs hsk hk hp)))) c k ℓ m (B m) := by
  have hw : k ∈ Set.Ioo (0:ℝ) 1 := ⟨hs.trans hsk,by linarith⟩
  refine Filter.Eventually.and ?_ (Filter.Eventually.and ?_ (Filter.Eventually.and ?_ ?_))
  · exact Pieces.compact_point _ G K hw hc hl hh B ha
  · exact Pieces.compact_point _ G K hw hc hl hh B ha
  · exact Pieces.exterior_point _ hw hc hl hh B ha
  · exact Pieces.exterior_point _ hw hc hl hh B ha
end Scale
end Source

#print axioms Source.Scale.Constants.use
#print axioms Source.Scale.Constants.entry
#print axioms Source.Scale.four_regions
end SixBirdsBH.Closure.Smoothness.NarrowStation
