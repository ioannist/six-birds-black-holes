import SixBirdsBH.Replica.Gravitational.LaunchWeights
import SixBirdsBH.Replica.Gravitational.LaunchWord

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.Launch
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Access
open SixBirdsBH.Replica.Gravitational.LogicalEmission NativePurityCone
open SixBirdsBH.Limits.NativeWordSource SixBirdsBH.Limits.NativeMomentNorms
open Filter Set
open scoped Matrix Kronecker Topology
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1300000
variable {N : ℕ} {ε : ℝ}

open scoped InnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {I : Type*} [Fintype I]

def ray (v : H) := (‖v‖:ℂ)⁻¹ • v
def coord (v z : H) := ⟪ray v, z⟫_ℂ

theorem unit_ray (v : H) (hv : v ≠ 0) : ‖ray v‖ = 1 := by
  rw [ray,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

theorem coord_scale (v : H) (a : ℂ) : coord v (a • v) = a * ‖v‖ := by
  by_cases hv : v = 0
  · simp [hv, coord]
  have hm : (‖v‖:ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hv
  rw [coord,ray,inner_smul_right,inner_smul_left,inner_self_eq_norm_sq_to_K,
      map_inv₀,Complex.conj_ofReal]
  change a * ((‖v‖:ℂ)⁻¹ * (‖v‖:ℂ)^2) = _
  field_simp

theorem no_loss (v : H) (a : ℂ) : coord v (a • v) • ray v = a • v := by
  by_cases hv : v = 0
  · simp [hv,ray]
  have hm : (‖v‖:ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hv
  rw [coord_scale,ray,smul_smul,mul_assoc,mul_inv_cancel₀ hm,mul_one]

/-- Matrix of coordinates in the actual occupied ray. This is
computed from the columns of the propagated input, including
both off-diagonal entries of every pair. -/
def readColumn (v : H) (w : I → I → H) : CMatrix I I := fun a i => coord v (w i a)

theorem read_all (v : H) (F : CMatrix I I) (w : I → I → H)
    (hw : ∀ i a, w i a = F a i • v) :
    readColumn v w = (‖v‖:ℂ) • F ∧ ∀ i a, readColumn v w a i • ray v = w i a := by
  constructor
  · ext a i
    change coord v (w i a) = (‖v‖:ℂ) * F a i
    rw [hw, coord_scale, mul_comm]
  · intro i a
    unfold readColumn
    rw [hw,no_loss]

theorem dyad (v : H) (F : CMatrix I I) (w : I → I → H)
    (hw : ∀ i a, w i a = F a i • v) (X : CMatrix I I) :
    readColumn v w * X * (readColumn v w)ᴴ =
      ((‖v‖^2 : ℝ):ℂ) • (F*X*Fᴴ) := by
  rw [(read_all v F w hw).1, Matrix.conjTranspose_smul, Complex.star_def,
    Complex.conj_ofReal,Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_mul,
    smul_smul, Complex.ofReal_pow,pow_two]

#print axioms ray
#print axioms coord
#print axioms unit_ray
#print axioms coord_scale
#print axioms no_loss
#print axioms readColumn
#print axioms read_all
#print axioms dyad
end SixBirdsBH.Replica.Gravitational.Launch
