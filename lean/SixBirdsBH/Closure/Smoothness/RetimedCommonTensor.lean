import SixBirdsBH.Closure.Smoothness.RetimedTwoSlotLimit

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

open SixBirdsBH.Singularity.MatchedSource Scale
variable {E : Type} [AddCommGroup E] [Module ℝ E] {Λ W : Type} {L : Filter Λ}
    {X : Type*}

structure HistoryAt (X W Λ E : Type) [AddCommGroup E] [Module ℝ E] (L : Filter Λ) where
  mask : Λ → X → Exposure W
  model : X → Pieces E
  ref : W
  graph : ∀ x u i j, Tendsto (fun n =>
    primitive ((mask n x).chart ref) u i j) L (𝓝 (primitive (model x) u i j))

namespace HistoryAt
variable {Y : Type} (a : HistoryAt Y W Λ E L)

theorem term (x : Y) (w : W) (u : Fin 8) (i j : Fin 4) :
    Tendsto (fun n => ((a.mask n x).chart w).terms u i j) L
      (𝓝 ((a.model x).terms u i j)) := by
  simp_rw [fun n => ((a.mask n x).masks w a.ref).1,primitive_return]
  exact combine_limit (fun n z => primitive ((a.mask n x).chart a.ref) z i j) _
    (fun z => a.graph x z i j) u

theorem bill (x : Y) (w : W) (i j : Fin 4) :
    Tendsto (fun n => (a.mask n x).price w i j) L (𝓝 ((a.model x).measured i j)) := by
  simp_rw [fun n => ((a.mask n x).masks w w).2.1, ← Pieces.total, Matrix.sum_apply]
  exact tendsto_finset_sum _ (fun k _ => a.term x w k i j)

/-- Full field insertion, taken on the unconditioned *output*
of each chronological experiment. This definition has no access
to the model, primitive limits, or a proposed equality. -/
def known (w : W) (x : Y) : Form := fun i j =>
  limUnder L (fun n => (a.mask n x).price w i j)

variable [NeBot L]

theorem identify (w : W) (x : Y) :
    a.known w x = (a.model x).measured := by
  ext i j
  exact (a.bill x w i j).limUnder_eq

theorem common (v w : W) : a.known v = a.known w := by
  funext x
  rw [a.identify,a.identify]

theorem all_components (w : W) (x : Y) :
    (∑ i, (a.model x).terms i) = a.known w x := by rw [Pieces.total,a.identify]
end HistoryAt
end Live
end Source

#print axioms Source.Live.HistoryAt
#print axioms Source.Live.HistoryAt.term
#print axioms Source.Live.HistoryAt.bill
#print axioms Source.Live.HistoryAt.known
#print axioms Source.Live.HistoryAt.identify
#print axioms Source.Live.HistoryAt.common
#print axioms Source.Live.HistoryAt.all_components
end SixBirdsBH.Closure.Smoothness.NarrowStation
