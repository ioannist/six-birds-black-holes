import SixBirdsBH.Replica.Gravitational.QuenchedDiagonal

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.Quenched
open SixBirdsBH.Evaporation Matrix Filter MeasureTheory
open scoped BigOperators Matrix Topology ComplexConjugate Matrix.Norms.L2Operator
open SoftClock TwinRecord HardRecord BohrSpectralQuantiles SourceLimit Fermion BohrThermalEmissionContinuumReturn
set_option maxHeartbeats 560000
variable {n m k d D : ℕ} {l a b c r : ℝ} {h : 0 < l}


open scoped ENNReal
attribute [local instance] nonzero_dim
variable {N p : ℕ → ℕ} {F : ∀ i, Fin 2 → Mat (N i)}
variable {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]
variable [StarRing B]
variable (hl : 0 < l) (H : Frozen N p (mixed l) F) (V : Vacuum l B)

def together := (continuousPart hl H).prod V.spectrum

theorem coordinate : together hl H V (position l) = gen hl H V 0 := by
  apply Prod.ext
  · refine lp.ext <| funext fun j => ?_
    change evalAt hl (slot H j) (position l) = clipped l (slot H j) 0
    simp only [evalAt,Probe.eval,position,ContinuousMap.coe_mk,Sslot,clipped,if_pos,diag]
    congr 1
    funext i
    rw [point_eq hl (reference_unit hl _)]
  · rfl

theorem member (i : Fin 2) : gen hl H V i ∈ jointly (gen hl H V) :=
  Subalgebra.le_topologicalClosure _ (Algebra.subset_adjoin (Set.mem_range_self i))

theorem calculus (f : SingleTest l) : together hl H V f ∈ jointly (gen hl H V) := by
  have hc : Continuous (together hl H V) := (continuous_section hl H).prodMk V.bounded
  have hm : together hl H V (position l) ∈ jointly (gen hl H V) :=
    coordinate hl H V ▸ member hl H V 0
  induction f using ContinuousMap.induction_on_of_compact with
  | const r =>
    change together hl H V (algebraMap ℝ (SingleTest l) r) ∈ _
    rw [AlgHomClass.commutes]
    exact Subalgebra.algebraMap_mem _ _
  | id => exact hm
  | star_id =>
    change together hl H V (star (position l)) ∈ _
    rwa [star_trivial]
  | add f g hf hg => rw [map_add]; exact add_mem hf hg
  | mul f g hf hg => rw [map_mul]; exact mul_mem hf hg
  | frequently f hf =>
    exact (Subalgebra.isClosed_topologicalClosure _).mem_of_frequently_of_tendsto
      hf (hc.tendsto f)

#print axioms coordinate
#print axioms member
#print axioms calculus
end SixBirdsBH.Replica.Gravitational.Quenched
