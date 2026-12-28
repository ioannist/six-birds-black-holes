import P287_RADIAL_EXIT_OPERATIONAL
import Mathlib.Algebra.Order.Floor.Ring

/-! SOURCE-ONLY / UNCHECKED. Mesh count comes from radial intervals of fixed
width delta; the affine step delta/kappa is returned from the radial geodesic
derivation in the route note. No desired endpoint is a lifetime-field premise. -/
noncomputable section
namespace SixBirdsBH.Research.RadialExit

def cellCount (r₀ δ : ℝ) : ℕ := Nat.ceil (r₀/δ)
def affineStep (δ κ : ℝ) : ℝ := δ/κ
def lastGeometricTime (r₀ δ κ : ℝ) : ℝ := ((cellCount r₀ δ-1 : ℕ) : ℝ)*affineStep δ κ
def firstAbsenceTime (r₀ δ κ : ℝ) : ℝ := (cellCount r₀ δ : ℝ)*affineStep δ κ

theorem cell_count_positive (r₀ δ : ℝ) (hr : 0<r₀) (hδ : 0<δ) : 0<cellCount r₀ δ :=
  Nat.ceil_pos.mpr (div_pos hr hδ)

/-- Exact radial mesh coverage: last positive sample, then first cell boundary
at or past zero. This is derived BEFORE comparison to any affine exit time. -/
theorem radial_mesh_bounds (r₀ δ : ℝ) (hr : 0<r₀) (hδ : 0<δ) :
    ((cellCount r₀ δ-1 : ℕ) : ℝ)*δ<r₀ ∧ r₀≤(cellCount r₀ δ : ℝ)*δ := by
  have hN:=cell_count_positive r₀ δ hr hδ
  have hc:=(Nat.ceil_eq_iff (Nat.ne_of_gt hN)).mp (show Nat.ceil (r₀/δ)=cellCount r₀ δ from rfl)
  exact ⟨(lt_div_iff₀ hδ).mp hc.1,(div_le_iff₀ hδ).mp hc.2⟩

/-- Every whole-target last sample remains inside r>0 and approaches the
affine singular-boundary/focusing-bound value from below, with rate delta/k. -/
theorem normalized_last_target_rate (r₀ δ κ : ℝ) (hr : 0<r₀) (hδ : 0<δ) (hκ : 0<κ) :
    0<r₀/κ-lastGeometricTime r₀ δ κ ∧
      r₀/κ-lastGeometricTime r₀ δ κ≤affineStep δ κ := by
  have bounds:=radial_mesh_bounds r₀ δ hr hδ
  have hN:1≤cellCount r₀ δ:=cell_count_positive r₀ δ hr hδ
  have hn : (cellCount r₀ δ : ℝ)=((cellCount r₀ δ-1 : ℕ) : ℝ)+1 := by
    exact_mod_cast (Nat.sub_add_cancel hN).symm
  have lo:0<r₀-((cellCount r₀ δ-1 : ℕ) : ℝ)*δ := by linarith[bounds.1]
  have hi:r₀-((cellCount r₀ δ-1 : ℕ) : ℝ)*δ≤δ := by nlinarith[bounds.2]
  have h:=And.intro (div_pos lo hκ) ((div_le_div_iff_of_pos_right hκ).mpr hi)
  simpa[lastGeometricTime,affineStep,mul_div_assoc,sub_div]using h

theorem normalized_first_absence_rate (r₀ δ κ : ℝ) (hr : 0<r₀) (hδ : 0<δ) (hκ : 0<κ) :
    0≤firstAbsenceTime r₀ δ κ-r₀/κ ∧
      firstAbsenceTime r₀ δ κ-r₀/κ<affineStep δ κ := by
  have bounds:=radial_mesh_bounds r₀ δ hr hδ
  have hN:1≤cellCount r₀ δ:=cell_count_positive r₀ δ hr hδ
  have hn : (cellCount r₀ δ : ℝ)=((cellCount r₀ δ-1 : ℕ) : ℝ)+1 := by
    exact_mod_cast (Nat.sub_add_cancel hN).symm
  have lo:0≤(cellCount r₀ δ : ℝ)*δ-r₀ := by linarith[bounds.2]
  have hi:(cellCount r₀ δ : ℝ)*δ-r₀<δ := by nlinarith[bounds.1]
  have h:=And.intro (div_nonneg lo (le_of_lt hκ)) ((div_lt_div_iff_of_pos_right hκ).mpr hi)
  simpa[firstAbsenceTime,affineStep,mul_div_assoc,sub_div]using h

/-- The rate theorem consumes the ACTUAL H9 lastWholeTarget of the concrete
cell operational run, not a supplied last-round equation. -/
theorem actual_H9_calibrated_last (r₀ δ κ : ℝ) (hr : 0<r₀) (hδ : 0<δ) (hκ : 0<κ) :
    SixBirdsBH.Singularity.lastWholeTarget
      (run (cellCount r₀ δ) (cell_count_positive r₀ δ hr hδ)) Cap.area geometricTarget
        geometric_target_nonempty=some (cellCount r₀ δ-1) ∧
      0<r₀/κ-lastGeometricTime r₀ δ κ ∧
      r₀/κ-lastGeometricTime r₀ δ κ≤affineStep δ κ :=
  ⟨last_geometric_target _ _,normalized_last_target_rate r₀ δ κ hr hδ hκ⟩

#print axioms radial_mesh_bounds
#print axioms normalized_last_target_rate
#print axioms normalized_first_absence_rate
#print axioms actual_H9_calibrated_last
end SixBirdsBH.Research.RadialExit
