import SixBirdsBH.Replica.Gravitational.EditedAlgebra

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.MarkedLimit.Edited
open Matrix Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Matrix BigOperators Matrix.Norms.L2Operator
set_option maxHeartbeats 960000
open SoftClock TwinRecord HardRecord BohrSpectralQuantiles BohrBeyEquilibrium BohrThermalEmissionContinuumReturn BohrBeyRigidity
variable {l a C β lo hi Φ M K L q g Ω T F S : ℝ} {D : ℕ}
variable {W : Type*} [MeasurableSpace W]

open SourceLimit
variable {n : ℕ → ℕ} {δ ε η r : ℝ} {k m : ℕ}
variable {H : Type*} [MetricSpace H] [CompactSpace H]
open RecordKernel
variable {R : ℝ} {j : ℕ}


theorem distinguish (R : ℝ) (k : ℕ) : (probes R k).SeparatesPoints := by
  intro x y he
  by_cases hx : x.1 = y.1
  · have hh : x.2 ≠ y.2 := fun h => he (Prod.ext hx h)
    let θ : C(History R k,ℝ) := ⟨(dist · x.2), (LipschitzWith.dist_left _).continuous⟩
    refine ⟨_,⟨probe 0 θ, show Span _ from Span.atom le_rfl
      (f:=θ) (LipschitzWith.dist_left _), rfl⟩,?_⟩
    simp [probe,θ,dist_ne_zero.mpr hh.symm,ne_comm,hh]
  refine ⟨_,⟨probe 1 (ContinuousMap.const (History R k) (1:ℝ)),show Span _ from
    Span.atom zero_le_one (f:=ContinuousMap.const _ _) (LipschitzWith.const _),rfl⟩,?_⟩
  simpa [probe,Real.exp_eq_exp] using (show x.1.val ≠ y.1.val from fun h => hx (Subtype.ext h))

theorem approximate (f : C(Memory R k,ℝ)) (hε : 0 < ε) :
    ∃ g, Span g ∧ ‖g-f‖ < ε := by
  obtain ⟨g, hg⟩ := ContinuousMap.exists_mem_subalgebra_near_continuousMap_of_separatesPoints
    (probes R k) (distinguish R k) f ε hε
  exact ⟨_,g.property,hg⟩

#print axioms distinguish
#print axioms approximate
end SixBirdsBH.Replica.Gravitational.MarkedLimit.Edited
