import Mathlib.Analysis.SpecificLimits.Basic

/-! The fixed-size amplitude contrast on four cells of two sites. -/

noncomputable section
open Filter
open scoped Topology

namespace SixBirdsBH.Singularity.FixedContrast

abbrev Sites := Fin 4 × Fin 2

def needle (p : Sites) : ℝ :=
  if p = (0, 0) then 1 else if p = (0, 1) then -1 else 0

def field (plus : Bool) (n : ℕ) (p : Sites) : ℝ :=
  1 + (if plus then 1 else -1) * ((n : ℝ) + 1)⁻¹ * needle p

def contrast (n : ℕ) (x : Sites → ℝ) : ℝ :=
  ((n : ℝ) + 1) / 2 * (x (0, 0) - x (0, 1))

theorem contrast_field (plus : Bool) (n : ℕ) :
    contrast n (field plus n) = if plus then 1 else -1 := by
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  have hsites : ((0, 1) : Sites) ≠ (0, 0) := by decide
  cases plus <;> simp only [contrast, field, needle, hsites, if_true, if_false, Bool.false_eq_true] <;>
    field_simp <;> ring

theorem fields_tendsto_ones (plus : Bool) :
    Tendsto (field plus) atTop (𝓝 (fun _ => 1)) := by
  have hr : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_mono (fun n => by linarith) tendsto_natCast_atTop_atTop
  have hδ : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp hr
  apply tendsto_pi_nhds.2
  intro p
  simpa only [field, mul_zero, zero_mul, add_zero] using
    tendsto_const_nhds.add ((hδ.const_mul (if plus then 1 else -1)).mul_const (needle p))

theorem constant_two_contrast (n : ℕ) : contrast n (fun _ => 2) = 0 := by
  simp [contrast]

theorem no_contrast_from_limit (n : ℕ) :
    ¬ ∃ decode : (Sites → ℝ) → ℝ,
      ∀ plus : Bool, decode (fun _ => 1) = contrast n (field plus n) := by
  rintro ⟨decode, h⟩
  have hp := h true
  have hm := h false
  rw [contrast_field] at hp hm
  norm_num at hp hm
  linarith

end SixBirdsBH.Singularity.FixedContrast
