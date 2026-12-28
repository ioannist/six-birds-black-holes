import SixBirdsBH.Replica.Gravitational.WallLatentPrice

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.WallInverse
open Filter MeasureTheory MeasureTheory.Measure Set Real
open scoped ENNReal Topology Interval
set_option maxHeartbeats 650000

open BohrThermalEmissionContinuumReturn BohrBeyEquilibrium
variable {lam : ℝ} {f g : ℝ → ℝ}

open BohrSpectralQuantiles
variable {D : ℕ} {a b C K : ℝ} (hl : 0 < lam) (hd : 0 < D)

variable {X : Fin D → ℝ}

variable {V v : ℝ → ℝ}

open BohrBeyRigidity

variable (bey : BeyTheorem24)


variable {b₀ : ℝ} (hb₀ : 0 < b₀) (m : ℕ)


def amplitude (lam b₀ x : ℝ) (m : ℕ) :=
  bohrAnnularModeAmplitude lam b₀ m * bohrWardMode lam m x

def level (lam : ℝ) (m : ℕ) := (m+1:ℝ)^2*bohrWardModeClipPrice lam m

def control (lam b₀ : ℝ) (U : ℕ → ℝ) :=
  Summable U ∧ ∀ m x, |x| ≤ wall lam → |amplitude lam b₀ x m| * level lam m ≤ U m

theorem level_pos (hl : 0 < lam) : 0 < level lam m := by
  have := clip_price_pos hl m
  unfold level; positivity

include hl hb₀ in
theorem control_exists : ∃ U, control lam b₀ U := by
  obtain ⟨R,C₀,C₁,CL,hr,hC₀,hC₁,hCL,hL,hφ⟩ := bohr_ward_native_envelopes hl
  let B₀ (m : ℕ) := C₀*exp (lam/2*(m+1 : ℝ))
  have hs := bohr_annular_spatial_price_summable hl hb₀ (bohrWardModeClipPrice lam)
    B₀ 2 0 (C₂ := C₀) hCL hL (fun m =>
      ⟨by unfold B₀; positivity, by simp only [pow_zero,mul_one]; exact le_rfl⟩)
  refine ⟨_,hs,?_⟩
  intro m x hx
  have hz : x ∈ Ioo (-R) R := abs_lt.mp (hx.trans_lt hr)
  unfold amplitude level
  rw [abs_mul]
  have hu := (hφ m x hz).2.1
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hu (abs_nonneg (bohrAnnularModeAmplitude lam b₀ m)))
    (level_pos m hl).le).trans_eq ?_
  unfold B₀ level
  ring

def modeValue (lam b₀ x : ℝ) (m : ℕ) (X : Fin D → ℝ) :=
  amplitude lam b₀ x m * clipped lam m X

def shiftField (lam b₀ : ℝ) (X : Fin D → ℝ) (x : ℝ) :=
  bohrLatentCorrection D (bohrAnnularModeAmplitude lam b₀) (bohrWardModeClipPrice lam)
    (modes lam X) (bohrWardMode lam) x

theorem field_eq (lam b₀ x : ℝ) (X : Fin D → ℝ) :
    shiftField lam b₀ X x = (D:ℝ)⁻¹ * ∑' m, modeValue lam b₀ x m X := by
  rw [←tsum_mul_left]
  refine tsum_congr fun m => ?_
  unfold modeValue amplitude clipped threshold
  ring

#print axioms amplitude
#print axioms level
#print axioms control
#print axioms level_pos
#print axioms control_exists
#print axioms modeValue
#print axioms shiftField
#print axioms field_eq
end SixBirdsBH.Replica.Gravitational.WallInverse
