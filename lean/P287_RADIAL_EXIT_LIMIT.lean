import P287_RADIAL_EXIT_MESH
import Mathlib.Topology.Algebra.Order.Field

/-! SOURCE-ONLY / UNCHECKED fourth-leaf candidate. A positive spatial mesh
sequence tending to zero is supplied independently of r0/kappa; the exact
operational last-round rate already proved in MESH supplies the squeeze.
No geometric recognition or evaporating-family convergence is asserted. -/
noncomputable section
namespace SixBirdsBH.Research.RadialExit
open Filter Topology

theorem last_target_tendsto (r₀ κ : ℝ) (hr : 0<r₀) (hκ : 0<κ)
    (δ : ℕ→ℝ) (hδ : ∀ n,0<δ n) (hz : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun n=>lastGeometricTime r₀ (δ n) κ) atTop (𝓝 (r₀/κ)) := by
  have hlo : Tendsto (fun n=>r₀/κ-δ n/κ) atTop (𝓝 (r₀/κ)) := by
    simpa using (tendsto_const_nhds.sub (hz.div_const κ))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hlo tendsto_const_nhds
  · intro n
    have h:=normalized_last_target_rate r₀ (δ n) κ hr (hδ n) hκ
    dsimp[affineStep]at h
    linarith[h.2]
  · intro n
    exact le_of_lt (sub_pos.mp (normalized_last_target_rate r₀ (δ n) κ hr (hδ n) hκ).1)

theorem first_absence_tendsto (r₀ κ : ℝ) (hr : 0<r₀) (hκ : 0<κ)
    (δ : ℕ→ℝ) (hδ : ∀ n,0<δ n) (hz : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun n=>firstAbsenceTime r₀ (δ n) κ) atTop (𝓝 (r₀/κ)) := by
  have hhi : Tendsto (fun n=>r₀/κ+δ n/κ) atTop (𝓝 (r₀/κ)) := by
    simpa using (tendsto_const_nhds.add (hz.div_const κ))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hhi
  · intro n
    exact sub_nonneg.mp (normalized_first_absence_rate r₀ (δ n) κ hr (hδ n) hκ).1
  · intro n
    have h:=normalized_first_absence_rate r₀ (δ n) κ hr (hδ n) hκ
    dsimp[affineStep]at h
    linarith[h.2]

/-- The limiting real timestamps are attached to the actual lastWholeTarget
for EVERY sequence member, not an independently supplied time trace. -/
theorem actual_H9_sequence_return (r₀ κ : ℝ) (hr : 0<r₀) (hκ : 0<κ)
    (δ : ℕ→ℝ) (hδ : ∀ n,0<δ n) (hz : Tendsto δ atTop (𝓝 0)) :
    (∀ n,SixBirdsBH.Singularity.lastWholeTarget
      (run (cellCount r₀ (δ n)) (cell_count_positive r₀ (δ n) hr (hδ n)))
      Cap.area geometricTarget geometric_target_nonempty=some (cellCount r₀ (δ n)-1)) ∧
    Tendsto (fun n=>lastGeometricTime r₀ (δ n) κ) atTop (𝓝 (r₀/κ)) :=
  ⟨fun _=>last_geometric_target _ _,last_target_tendsto r₀ κ hr hκ δ hδ hz⟩

/-- The timestamp is read from the ACTUAL option-valued lastWholeTarget.
The default is harmless because actual_H9_calibrated_last proves some(N-1). -/
def actualLastTime (r₀ δ κ : ℝ) (hr : 0<r₀) (hδ : 0<δ) : ℝ :=
  (((SixBirdsBH.Singularity.lastWholeTarget
    (run (cellCount r₀ δ) (cell_count_positive r₀ δ hr hδ))
    Cap.area geometricTarget geometric_target_nonempty).getD 0 : ℕ) : ℝ)*affineStep δ κ

theorem actual_last_time_eq_formula (r₀ δ κ : ℝ) (hr : 0<r₀) (hδ : 0<δ) :
    actualLastTime r₀ δ κ hr hδ=lastGeometricTime r₀ δ κ := by
  unfold actualLastTime
  rw[last_geometric_target]
  rfl

theorem actual_last_time_tendsto (r₀ κ : ℝ) (hr : 0<r₀) (hκ : 0<κ)
    (δ : ℕ→ℝ) (hδ : ∀ n,0<δ n) (hz : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun n=>actualLastTime r₀ (δ n) κ hr (hδ n)) atTop (𝓝 (r₀/κ)) := by
  simp_rw[actual_last_time_eq_formula]
  exact last_target_tendsto r₀ κ hr hκ δ hδ hz

#print axioms last_target_tendsto
#print axioms first_absence_tendsto
#print axioms actual_H9_sequence_return
#print axioms actual_last_time_eq_formula
#print axioms actual_last_time_tendsto
end SixBirdsBH.Research.RadialExit
