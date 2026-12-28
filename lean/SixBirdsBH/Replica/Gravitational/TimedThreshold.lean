import SixBirdsBH.Replica.Gravitational.TimedPathComparison

noncomputable section
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology
namespace SixBirdsBH.Replica.Gravitational.TimedDrops
set_option maxHeartbeats 1300000

namespace Run

variable (A : Run)

def hit := {w : World | ∃ i, A.x i w < A.q}

theorem hit_meas : MeasurableSet A.hit := by
  have he : A.hit = ⋃ i, {w | A.x i w < A.q} := by ext w; simp [hit]
  rw [he]
  have hm (i : ℕ) : Measurable (A.x i) := by
    unfold x
    fun_prop
  exact MeasurableSet.iUnion fun i => measurableSet_lt (hm i) measurable_const

theorem findable (w : World) : ∃ i, A.x i w < A.q ∨ (w ∉ A.hit ∧ i = 0) := by
  by_cases hh : w ∈ A.hit
  · obtain ⟨i,hi⟩ := hh
    exact ⟨i,.inl hi⟩
  · exact ⟨0,.inr ⟨hh,rfl⟩⟩

open Classical in
def index (w : World) := Nat.find (A.findable w)

theorem index_meas : Measurable A.index := by
  classical
  apply measurable_find A.findable
  intro i
  exact (measurableSet_lt (((measurable_pi_apply i).comp measurable_fst).div_const A.U)
    measurable_const).union (A.hit_meas.compl.inter (MeasurableSet.const _))

theorem below {w : World} (he : w ∈ A.hit) : A.x (A.index w) w < A.q := by
  classical
  exact (Nat.find_spec (A.findable w)).resolve_right fun h => h.1 he

theorem earlier {w : World} {i : ℕ} (he : A.x i w < A.q) : A.index w ≤ i := by
  classical
  exact Nat.find_min' (A.findable w) (.inl he)

theorem prior {w : World} (i : ℕ) (hi : i < A.index w) : A.q ≤ A.x i w :=
  le_of_not_gt fun h => (not_le_of_gt hi) (A.earlier h)

theorem select (f : ℕ → World → ℝ) (hf : ∀ i, Measurable (f i)) :
    Measurable (fun w => f (A.index w) w) := by
  intro S hs
  have he : (fun w => f (A.index w) w) ⁻¹' S = ⋃ i, A.index ⁻¹' {i} ∩ (f i ⁻¹' S) := by
    ext w
    simp only [mem_preimage,mem_singleton_iff,mem_iUnion,mem_inter_iff]
    exact ⟨fun h => ⟨A.index w,rfl,h⟩,fun ⟨i,hi,h⟩ => hi ▸ h⟩
  rw [he]
  exact MeasurableSet.iUnion fun i =>
    (A.index_meas (measurableSet_singleton i)).inter (hf i hs)

/-- Scaled time of the first strictly subthreshold trial on paths that hit.
The value away from hit is immaterial to both exit and stopped deviation. -/
def stamp (w : World) := A.scale*time (A.index w) w
def exitBy (s : ℝ) := A.hit ∩ {w | A.stamp w ≤ s}
open Classical in
def clamp (s : ℝ) (w : World) := if w ∈ A.exitBy s then A.stamp w else s
def deviation (s : ℝ) (w : World) :=
  emissionHeightAt A.g A.U w s - coolingHeight a s
open Classical in
def halted (s : ℝ) (w : World) := if w ∈ A.exitBy s then
  A.x (A.index w) w - coolingHeight a (A.stamp w) else A.deviation s w

theorem stamp_pos (w : World) : 0 ≤ A.stamp w := mul_nonneg A.scale_pos.le (time_nonneg _ _)

theorem stamp_meas : Measurable A.stamp := by
  apply Measurable.const_mul
  apply A.select time
  intro i
  exact (time_meas i).mono (known_le i) le_rfl

theorem exit_meas (s : ℝ) : MeasurableSet (A.exitBy s) :=
  A.hit_meas.inter (measurableSet_le A.stamp_meas measurable_const)

theorem exit_mono : Monotone A.exitBy := fun _ _ h _ hw => ⟨hw.1,le_trans hw.2 h⟩

theorem deviation_meas (s : ℝ) : Measurable (A.deviation s) :=
  (measurable_emission_height_at A.g A.U s).sub measurable_const

theorem halted_meas (s : ℝ) : Measurable (A.halted s) := by
  have hx : Measurable (fun w => A.x (A.index w) w) :=
    A.select A.x (fun i => ((measurable_pi_apply i).comp measurable_fst).div_const _)
  have hy : Measurable (fun w => coolingHeight a (A.stamp w)) := by
    unfold coolingHeight
    have := A.stamp_meas
    fun_prop
  exact Measurable.ite (A.exit_meas s) (hx.sub hy) (A.deviation_meas s)

end Run

#print axioms Run.hit_meas
#print axioms Run.findable
#print axioms Run.index_meas
#print axioms Run.below
#print axioms Run.earlier
#print axioms Run.prior
#print axioms Run.select
#print axioms Run.stamp_pos
#print axioms Run.stamp_meas
#print axioms Run.exit_meas
#print axioms Run.exit_mono
#print axioms Run.deviation_meas
#print axioms Run.halted_meas
end SixBirdsBH.Replica.Gravitational.TimedDrops
