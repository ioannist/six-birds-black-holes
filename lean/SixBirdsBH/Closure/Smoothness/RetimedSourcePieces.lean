import SixBirdsBH.Closure.Smoothness.RetimedLatePowers
import SixBirdsBH.Closure.Smoothness.RetimedActualExterior
import SixBirdsBH.Closure.Smoothness.RetimedSwitched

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

/-- The order fixes the subtraction and the changed mates in the
    two switches. Use direct sums of all source rows for E. -/
structure Pieces (E : Type*) [AddCommGroup E] [Module ℝ E] where
  C : E →ₗ[ℝ] E →ₗ[ℝ] Form
  D : E →ₗ[ℝ] E →ₗ[ℝ] Form
  x : E
  y : E
  z : E
  w : E
  X : E
  Y : E
  Z : E
  U : E
  f : E
  g : E
  homogeneous : Form
  subtraction : Form
  fixed : Form
  material : Form
  acoustic : Form

namespace Pieces
variable {E : Type*} [AddCommGroup E] [Module ℝ E] (a : Pieces E)

def measured : Form :=
  (a.homogeneous-a.subtraction)+a.C (a.X+a.f) (a.Y+a.g)+a.D a.Z a.U+
    a.fixed+a.material+a.acoustic

def terms : Fin 8 → Form :=
  ![a.homogeneous-a.subtraction,
    a.C a.x a.y+a.D a.z a.w,
    Source.switched a.C a.x a.y a.X a.Y,
    Source.switched a.D a.z a.w a.Z a.U,
    a.C a.f a.Y+a.C a.X a.g+a.C a.f a.g,
    a.fixed,a.material,a.acoustic]

theorem total : (∑ i, a.terms i) = a.measured := by
  simp only [terms,measured,Fin.sum_univ_succ,Fin.sum_univ_zero,
    Matrix.cons_val_zero,Matrix.cons_val_succ,add_zero]
  rw [← Source.rank a.C a.x a.y,← Source.fields a.D a.z a.w a.Z a.U]
  abel

theorem raw (κ : ℝ) : ∑ i, κ • a.terms i = κ • a.measured := by
  rw [raw_total,a.total]

theorem reversed (g j : Form) (κ q : ℝ) :
    ∑ i, compactRead g j κ q (a.terms i) = compactRead g j κ q a.measured := by
  rw [compact_total,a.total]
end Pieces

/-- Component zero has the homogeneous part. Component four is the installed
    finite F/D change. The two real rows are handled on their true
    compact supports and their sound region. The material and acoustic
    rows keep a fourth power even on the exterior. -/
def outerList (rank : Piece) : Fin 8 → Piece :=
  ![.absolute,.affine,.smoothSwitch,.smoothSwitch,rank,.absolute,.active,.active]

def innerList (aged : Bool) : Fin 8 → Piece :=
  let t := if aged then Piece.aged else Piece.active
  ![.absolute,.active,.compactSwitch,.active,t,.absolute,.active,t]

def schedule (v : Fin 8 → Piece) (logpower low high : Fin 8 → ℝ)
    (hl : ∀ i, 0 ≤ low i) (hh : ∀ i, 0 ≤ high i) (i : Fin 8) : Envelope :=
  ⟨v i,logpower i,low i,high i,hl i,hh i⟩

theorem late_schedule {p σ : ℝ} (hs : 0 < σ) (hl : σ < k) (hk : k < 1/2)
    (h : Late.window k σ p) :
    (outerList (.late _ (Late.room hs hl hk h)) 4).power k = Late.top k σ p ∧
    (outerList .rank 4).power k = (11+k)/2 ∧
    (innerList false 4).power k = 4 ∧ (innerList true 4).power k = 7/2 :=
  ⟨rfl,rfl,rfl,rfl⟩
end Scale
end Source

#print axioms Source.Scale.Pieces.measured
#print axioms Source.Scale.Pieces.terms
#print axioms Source.Scale.Pieces.total
#print axioms Source.Scale.Pieces.raw
#print axioms Source.Scale.Pieces.reversed
#print axioms Source.Scale.outerList
#print axioms Source.Scale.innerList
#print axioms Source.Scale.schedule
#print axioms Source.Scale.late_schedule
end SixBirdsBH.Closure.Smoothness.NarrowStation
