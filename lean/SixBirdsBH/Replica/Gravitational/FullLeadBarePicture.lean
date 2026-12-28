import SixBirdsBH.Replica.Gravitational.FullLeadColumnMap

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.FullLead
open SixBirdsQGGR SixBirdsBH.Replica.Scrambling Filter Set
open scoped Matrix Matrix.Norms.L2Operator Topology InnerProductSpace
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1300000
variable {Λ I R E G : Type} [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    {l : Filter Λ}

open MeasureTheory FourierTransform SchwartzMap
open scoped SchwartzMap Real ComplexConjugate ContDiff

namespace Flow
variable {d : Gap} (p : Flow d E G)
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
open ContinuousLinearMap (adjoint)

/-- H is the positive-frequency atom and field. E also has the
uncoupled negative line. Time in the two groups is microscopic.
The interaction-picture propagator on the positive subspace
is obtained by undoing free motion on the outgoing leg. -/
structure Bare (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] where
  enter : Code Atom →ₗᵢ[ℂ] H
  attach : H →ₗᵢ[ℂ] E
  group : ℝ → ℝ → H ≃ₗᵢ[ℂ] H
  free : ℝ → E ≃ₗᵢ[ℂ] E
  onVac : ∀ i, attach (enter (basisVector i)) = p.vac i
  frame : ∀ r > 0, ∀ T x,
    p.V r T 0 (attach x) = (free (T/r^2)).symm (attach (group r (T/r^2) x))

variable (a : p.Bare H)

def release (T r : ℝ) :=
  (adjoint a.attach.toContinuousLinearMap).comp
    (a.free (T/r^2)).toLinearIsometry.toContinuousLinearMap

theorem release_small (T r : ℝ) : ‖p.release a T r‖ ≤ 1 := by
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  rw [adjoint.norm_map]
  exact mul_le_one₀ a.attach.norm_toContinuousLinearMap_le (norm_nonneg _)
    (a.free _).toLinearIsometry.norm_toContinuousLinearMap_le

theorem reattached (x : H) :
    (adjoint a.attach.toContinuousLinearMap) (a.attach x) = x := by
  apply ext_inner_right ℂ
  intro y
  rw [ContinuousLinearMap.adjoint_inner_left]
  exact a.attach.inner_map_map _ _

def physical (T r : ℝ) := (a.group r (T/r^2)).toLinearIsometry.comp a.enter

theorem identify (T : ℝ) {r : ℝ} (hr : 0 < r) :
    (p.release a T r).comp (assemble (p.exactColumn T r)) =
      (p.physical a T r).toContinuousLinearMap := by
  have he (i : Atom) :
      p.release a T r (p.exactColumn T r i) = p.physical a T r (basisVector i) := by
    rw [exactColumn,← a.onVac,a.frame r hr]
    change (adjoint a.attach.toContinuousLinearMap)
      ((a.free _) ((a.free _).symm _)) = _
    rw [LinearIsometryEquiv.apply_symm_apply,p.reattached]
    rfl
  ext x
  rw [ContinuousLinearMap.comp_apply,action,map_sum]
  conv_rhs => rw [← expandCode x,map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul,map_smul,he]; rfl
end Flow

#print axioms Flow.Bare
#print axioms Flow.release_small
#print axioms Flow.reattached
#print axioms Flow.identify
end SixBirdsBH.Replica.Gravitational.FullLead
