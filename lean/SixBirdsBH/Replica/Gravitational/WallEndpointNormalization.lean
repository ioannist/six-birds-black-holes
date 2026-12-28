import SixBirdsBH.Replica.Gravitational.WallEndpointImagePrice

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.WallInverse
open Filter MeasureTheory MeasureTheory.Measure Set Real
open scoped ENNReal Topology Interval
set_option maxHeartbeats 650000

variable {x y t s z a b u v lam L K : ℝ}
open BohrThermalEmissionContinuumReturn
variable (hl : 0 < lam)

variable {F G : ℝ → ℝ → ℝ} {M : ℝ} {W : Type*} [MeasurableSpace W]

variable {b₀ d : ℝ} (hb₀ : 0 < b₀) (hb : b₀ ≤ b)

def leg (lam : ℝ) :=
  diskScale lam * selectedBohrCouplingScale (canonicalHeatQ lam)^2
def nativeGamma (lam x y : ℝ) := leg lam * bohrMehlerKernel lam x y
def kernelInverse (lam x y : ℝ) := (leg lam * patchK lam (window lam) x y)⁻¹

include hl

theorem leg_pos : 0 < leg lam := by
  have ha := disk_pos hl
  have hq : 1 - canonicalHeatQ lam > 0 :=
    sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr hl))
  have he : -Real.log (canonicalHeatQ lam) = lam := by
    rw [canonicalHeatQ,Real.log_exp,neg_neg]
  unfold leg selectedBohrCouplingScale
  rw [he]
  positivity

theorem patch_pos (x y : ℝ) : 0 < patchK lam (window lam) x y := by
  have hh : |(0:ℝ)| ≤ window lam := by
    rw [abs_zero]; exact ((wall_pos hl).trans (window_large hl)).le
  have hb := bohr_mehler_kernel_pos (x := 0) (y := 0) hl (by simp) (by simp)
  rw [← patch_matches hl hh hh] at hb
  unfold patchK at hb ⊢
  have ht := (lt_div_iff₀ (exp_pos _)).mp hb
  rw [zero_mul] at ht
  exact div_pos ht (exp_pos _)

theorem inverse_exact (hx : |x| ≤ chamber lam) (hy : |y| ≤ chamber lam) :
    kernelInverse lam x y = (nativeGamma lam x y)⁻¹ := by
  unfold kernelInverse nativeGamma
  rw [patch_matches hl (hx.trans (chamber_fits _)) (hy.trans (chamber_fits _))]

theorem gamma_positive (hx : |x| ≤ chamber lam) (hy : |y| ≤ chamber lam) :
    0 < nativeGamma lam x y := by
  unfold nativeGamma
  rw [←patch_matches hl (hx.trans (chamber_fits _)) (hy.trans (chamber_fits _))]
  exact mul_pos (leg_pos hl) (patch_pos hl _ _)

theorem inverse_smooth : Smooth (kernelInverse lam) := by
  have hh := patch_smooth hl
  exact (contDiff_const.mul hh).inv (fun x => (mul_pos (leg_pos hl) (patch_pos hl x.1 x.2)).ne')

theorem inverse_bound : ∃ K : ℝ, PairLip (chamber lam) K (kernelInverse lam) := by
  obtain ⟨K,hK⟩ := (inverse_smooth hl).price (chamber lam)
  exact ⟨K,hK.pair_lip⟩

#print axioms leg
#print axioms nativeGamma
#print axioms kernelInverse
#print axioms leg_pos
#print axioms patch_pos
#print axioms inverse_exact
#print axioms gamma_positive
#print axioms inverse_smooth
#print axioms inverse_bound
end SixBirdsBH.Replica.Gravitational.WallInverse
