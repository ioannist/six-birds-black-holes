import SixBirdsBH.Replica.Gravitational.CenteredEditCompression

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.CenteredEdit
open Matrix Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Matrix BigOperators Matrix.Norms.L2Operator
set_option maxHeartbeats 960000
open SoftClock TwinRecord HardRecord BohrSpectralQuantiles BohrBeyEquilibrium BohrThermalEmissionContinuumReturn BohrBeyRigidity
variable {l a C β lo hi Φ M K L q g Ω T F S : ℝ} {D : ℕ}
variable {W : Type*} [MeasurableSpace W]

open SourceLimit
variable {n : ℕ → ℕ} {δ ε η r : ℝ} {k m : ℕ}

open MarkedLimit
variable {P Q G U V : ℝ} {X Y Z : Coupling D}


abbrev World := Edited.World
abbrev μ := Edited.μ
abbrev Side := Edited.Side
abbrev Action := ∀ d : ℕ, ListOf d → Coupling d → Coupling d

variable (s : Setup)
abbrev band := RecordKernel.cap s.C₀ s.Φ
abbrev baseE := Edited.level s .base
abbrev baseB (d : ℕ) (w : World) := Bp s.h s.ha (s.R d) w.1
abbrev refE := Eref s.h s.C₀
abbrev refB (d : ℕ) := Cquant s.h (s.R d)
def width (d : ℕ) (w : World) :=
  ‖baseE s d w - refE s d‖ + ‖baseB s d w - refB s d‖ + d*plusBohrEpsilon d

def side : Bool → Edited.Side
  | false => .dark
  | true => .plus

abbrev currentE (p : Bool) := Edited.level s (side p)
abbrev currentB (p : Bool) (d : ℕ) (w : World) := (side p).B (Edited.frame s d w)

theorem eps_zero : Tendsto (fun d : ℕ => d*plusBohrEpsilon d) atTop (𝓝 0) := by
  have ht := ((tendsto_natCast_atTop_atTop (R:=ℝ)).inv_tendsto_atTop).pow 2
  rw [zero_pow (by decide : (2:ℕ) ≠ 0)] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with d hd
  change ((d:ℝ)⁻¹)^2 = d*plusBohrEpsilon d
  unfold plusBohrEpsilon
  field_simp

theorem eps_nn (d : ℕ) : 0 ≤ d*plusBohrEpsilon d := by unfold plusBohrEpsilon; positivity

theorem eps_le (hd : 1 ≤ (D:ℝ)) : D*plusBohrEpsilon D ≤ 1 := by
  have hh := one_le_pow₀ hd (n:=2)
  have he : 0 < (D:ℝ) := by linarith
  rw [plusBohrEpsilon,←div_eq_mul_inv,div_le_one (by positivity)]
  simpa only [←pow_succ',mul_one] using mul_le_mul_of_nonneg_left hh he.le

theorem small (bey : BeyTheorem24) : Small (μ s) (width s) := by
  have hu := energy_small bey s.h s.ha s.C₀
  have ht := coupling_small bey s.h s.ha s.R
  exact ((hu.add ht).fst plusBohrSplitMeasure).add (Small.deterministic eps_nn eps_zero)

theorem width_nn (d : ℕ) (w : World) : 0 ≤ width s d w :=
  add_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) (eps_nn _)

theorem band_pos : 0 < band s := by
  have h := s.pos
  have ht := s.hΦ
  unfold band RecordKernel.cap
  positivity

theorem ref_in (i : Fin D) : refE s D i ∈ Icc 0 (band s) := by
  have hl := abs_le.mp (quant_band s.h D i)
  have h := s.pos
  have ht := s.hΦ
  refine ⟨mul_nonneg h.le (sub_nonneg.mpr hl.2),?_⟩
  have he := (le_abs_self _).trans (Eref_bound s.h s.C₀ i)
  rw [abs_of_pos h,mul_comm] at he
  exact he.trans (le_add_of_nonneg_right (by positivity))

theorem dark_ref_in (i : Fin D) : darkBohrEnergy (refE s D) i ∈ Icc 0 (band s) := by
  unfold darkBohrEnergy
  split
  · exact ⟨le_rfl,(band_pos s).le⟩
  exact ref_in s i

theorem base_in {w : World} (hw : w.2 ∈ Icc 1 2) (i : Fin D) :
    baseE s D w i ∈ Icc 0 (band s) := Edited.in_range s .base hw D i

theorem current_in (p : Bool) {w : World} (hw : w.2 ∈ Icc 1 2) (i : Fin D) :
    currentE s p D w i ∈ Icc 0 (band s) := Edited.in_range s _ hw D i

#print axioms width
#print axioms side
#print axioms eps_zero
#print axioms eps_nn
#print axioms eps_le
#print axioms small
#print axioms width_nn
#print axioms band_pos
#print axioms ref_in
#print axioms dark_ref_in
#print axioms base_in
#print axioms current_in
end SixBirdsBH.Replica.Gravitational.CenteredEdit
