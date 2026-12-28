import SixBirdsBH.Closure.Smoothness.JTStripDecoder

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

namespace Tracking
open ContinuousLinearMap
variable [CompleteSpace G] [CompleteSpace H]
local notation "adj" => ContinuousLinearMap.adjoint (𝕜 := ℂ)
variable (f v h : G →L[ℂ] H)

/-- h is the restriction of the free generator to the columns f.
No boundedness of the full free generator is used. -/
def defect := Complex.I • v - h
def correction (Y : G →L[ℂ] H) : H →L[ℂ] H :=
  Y.comp (adj f) + f.comp (adj Y) - (f.comp ((adj f).comp Y)).comp (adj f)

theorem compression (tangent : (adj v).comp f + (adj f).comp v = 0)
    (free : (adj h).comp f = (adj f).comp h) :
    (adj (defect v h)).comp f = (adj f).comp (defect v h) := by
  have ha := eq_neg_of_add_eq_zero_left tangent
  simp [defect,map_smulₛₗ,ContinuousLinearMap.sub_comp,ContinuousLinearMap.comp_sub,
    ContinuousLinearMap.smul_comp,ContinuousLinearMap.comp_smul,ha,free]

theorem closed (Y : G →L[ℂ] H)
    (hc : (adj Y).comp f = (adj f).comp Y) :
    adj (correction f Y) = correction f Y := by
  simp only [correction,map_add,map_sub,adjoint_comp,adjoint_adjoint,comp_assoc,hc]
  rw [add_comm]


theorem moves (iso : (adj f).comp f = 1)
    (tangent : (adj v).comp f + (adj f).comp v = 0)
    (free : (adj h).comp f = (adj f).comp h) :
    adj (correction f (defect v h)) = correction f (defect v h) ∧
    h + (correction f (defect v h)).comp f = Complex.I • v := by
  have hc := compression f v h tangent free
  refine ⟨closed f _ hc, ?_⟩
  simp only [correction,sub_comp,add_comp,comp_assoc,hc,iso,one_def,comp_id]
  simp [defect]

/-- Factorisation through two copies of the column space. -/
theorem two_ranges (Y : G →L[ℂ] H) (x : H) :
    ∃ a b : G, correction f Y x = f a + Y b := by
  refine ⟨adj Y x - adj f (Y (adj f x)),adj f x,?_⟩
  simp only [correction,sub_apply,add_apply,comp_apply,map_sub]
  abel

theorem size (hf : ‖f‖ ≤ 1) :
    ‖correction f (defect v h)‖ ≤ 3 * (‖v‖ + ‖h‖) := by
  let Y := defect v h
  have hn : ‖Y‖ ≤ ‖v‖ + ‖h‖ := by
    refine (norm_sub_le _ _).trans ?_
    simp [norm_smul]
  have hr (U : G →L[ℂ] H) : ‖U.comp (adj f)‖ ≤ ‖U‖ := by
    refine (opNorm_comp_le _ _).trans ?_
    rw [adjoint.norm_map]
    exact mul_le_of_le_one_right (norm_nonneg _) hf
  have hl : ‖f.comp (adj Y)‖ ≤ ‖Y‖ := by
    refine (opNorm_comp_le _ _).trans ?_
    rw [adjoint.norm_map]
    exact mul_le_of_le_one_left (norm_nonneg _) hf
  have hc : ‖f.comp ((adj f).comp Y)‖ ≤ ‖Y‖ := by
    refine (opNorm_comp_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hf).trans ?_)
    refine (opNorm_comp_le _ _).trans ?_
    rw [adjoint.norm_map]
    exact mul_le_of_le_one_left (norm_nonneg _) hf
  refine (norm_sub_le _ _).trans ((add_le_add
    ((norm_add_le _ _).trans (add_le_add (hr Y) hl)) ((hr _).trans hc)).trans ?_)
  linarith
end Tracking

#print axioms Tracking.defect
#print axioms Tracking.correction
#print axioms Tracking.compression
#print axioms Tracking.closed
#print axioms Tracking.moves
#print axioms Tracking.two_ranges
#print axioms Tracking.size
end SixBirdsBH.Closure.Smoothness.JTCollector
