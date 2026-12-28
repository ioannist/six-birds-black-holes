import SixBirdsBH.Singularity.MatchedSourceGluedProfile

noncomputable section
namespace SixBirdsBH.Singularity.MatchedSource
open scoped Matrix BigOperators Topology
open MatchedHistory MatchedHistoryCoframeAndStock Filter Set
set_option maxHeartbeats 1300000

namespace Weyl
namespace Calendar
variable (p : Calendar)
open MeasureTheory
theorem prim_nonpos {v : ℝ} (hv : p.v₀ ≤ v) {f : ℝ → ℝ}
    (h : ∀ z, p.v₀ ≤ z → f z ≤ 0) : p.prim f v ≤ 0 := by
  rw [prim,intervalIntegral.integral_of_le hv]
  exact integral_nonpos_of_ae ((ae_restrict_mem measurableSet_Ioc).mono fun _ hz => h _ hz.1.le)

theorem signs {v : ℝ} (hv : p.v₀ ≤ v) :
    p.c v ≤ 0 ∧ p.d v ≤ 0 := by
  have ha (t : ℝ) (ht : p.v₀ ≤ t) : p.a t ≤ 0 :=
    p.prim_nonpos ht (fun x _ => neg_nonpos.mpr (p.sign x))
  refine ⟨p.prim_nonpos hv ha,p.prim_nonpos hv (fun t ht => p.prim_nonpos ht ?_)⟩
  intro z hz
  have hh : 0 ≤ p.ν z := by
    rcases hz.eq_or_lt with he|he
    · rw [p.left he.ge]
    · exact (p.positive he).le
  linarith [ha z hz]

def envelope (v : ℝ) := |p.a v|+|p.c v|+|p.b v|+|p.d v|+|p.H v|+|p.ν v|
theorem uniform (K : ℝ) : ∃ N ≥ K, ∀ v ∈ p.clock, |p.a v| ≤ N ∧ |p.c v| ≤ N ∧
    |p.b v| ≤ N ∧ |p.d v| ≤ N ∧ |p.H v| ≤ N ∧ |p.ν v| ≤ N := by
  have he : Continuous p.envelope := ((((p.ca.abs.add p.cc.abs).add p.cb.abs).add
    p.cd.abs).add p.cont.abs).add p.cont_rate.abs
  obtain ⟨M,hM⟩ := (show IsCompact p.clock from isCompact_Icc).bddAbove_image he.continuousOn
  refine ⟨max K M,le_max_left _ _,?_⟩
  intro v hv
  have h : p.envelope v ≤ max K M := (hM (mem_image_of_mem _ hv)).trans (le_max_right _ _)
  unfold envelope at h
  have := abs_nonneg (p.a v)
  have := abs_nonneg (p.c v)
  have := abs_nonneg (p.b v)
  have := abs_nonneg (p.d v)
  have := abs_nonneg (p.H v)
  have := abs_nonneg (p.ν v)
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith

end Calendar
end Weyl

#print axioms Weyl.Calendar.prim_nonpos
#print axioms Weyl.Calendar.signs
#print axioms Weyl.Calendar.uniform
end SixBirdsBH.Singularity.MatchedSource
