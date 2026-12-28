import SixBirdsBH.Closure.Smoothness.RetimedPhysicalCharts

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.NarrowStation.OnMember
open scoped Matrix Kronecker Topology ComplexOrder
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Replica.Scrambling
open SixBirdsBH.Access SixBirdsBH.Recovery SixBirdsBH.Instruments
open ProtectedReader ProtectedReader.Narrow Retimed
open Source Source.Live
open Filter Set
set_option synthInstance.maxSize 2300
set_option maxHeartbeats 2100000
variable {F R J C I Z : Type} [Fintype F] [DecidableEq F] [Fintype R] [DecidableEq R]
    [Fintype J] [DecidableEq J] [Fintype C] [DecidableEq C] [Fintype I] [DecidableEq I]
    [Fintype Z] [DecidableEq Z]

variable {E H 𝒜 : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [AddCommGroup H] [Module ℝ H] [Ring 𝒜] [Algebra ℂ 𝒜]
variable {O : Type} [Fintype O] [DecidableEq O]

def Travel.controls (e : Travel E) : Prop :=
  (∀ u, ‖foldStageFwd e.stages u‖ ≤ (e.stages.map SymplecticStage.bound).prod * ‖u‖) ∧
  (∀ u v, e.B (foldStageFwd e.stages u) v = e.B u (foldStageDual e.stages v)) ∧
  ∀ v, ‖foldStageDual e.stages v‖ ≤
    (e.hi / e.lo) * (e.stages.map SymplecticStage.bound).prod * ‖v‖

def image (j : Z ↪ O) : CMatrix O Z := basisEncoding j

theorem image_unit (j : Z ↪ O) : (image j)ᴴ * image j = 1 :=
  basisEncoding_isometry j j.injective

namespace Cut
variable (p : Cut R C Z) (j : Z ↪ O)
def price := (1/2:ℝ) * ∑ i, traceNorm
  (enlarge (image j) (p.blocks.get i) - enlarge (image j) (p.ideal i))

def complete : Prop :=
  (∀ i, (enlarge (image j) (p.blocks.get i)).trace = (p.blocks.get i).trace) ∧
  (∀ i (A : CMatrix (R × C) (R × C)),
    Matrix.trace ((A ⊗ₖ (1 : CMatrix O O)) * enlarge (image j) (p.blocks.get i)) =
    Matrix.trace ((A ⊗ₖ (1 : CMatrix Z Z)) * (p.blocks.get i))) ∧
  p.price j = p.distance ∧
  ∀ i (T : CMatrix ((R × C) × Z) ((R × C) × Z)),
    Matrix.trace (enlarge (image j) T * enlarge (image j) (p.blocks.get i)) =
      Matrix.trace (T * p.blocks.get i)

theorem transport (e : Travel E) : e.controls ∧ p.complete j := by
  let tests : p.Outcome → CMatrix ((R × C) × Z) ((R × C) × Z) :=
    fun _ => 1
  obtain ⟨hb,ht,hr,_,he,_⟩ :=
    retimed_symplectic_energy_and_zero_error_terminal_transport
      e.B e.lo e.hi e.positive e.nonneg e.bound e.partner e.stages
      (image j) (image_unit j) (fun i => p.blocks.get i)
      p.ideal tests p.distance le_rfl
  exact ⟨hb,ht,hr,he,fun _ _ => correlator _ (image_unit j) _ _⟩
end Cut

#print axioms Travel.controls
#print axioms image
#print axioms image_unit
#print axioms Cut.price
#print axioms Cut.complete
#print axioms Cut.transport
end SixBirdsBH.Closure.Smoothness.NarrowStation.OnMember
