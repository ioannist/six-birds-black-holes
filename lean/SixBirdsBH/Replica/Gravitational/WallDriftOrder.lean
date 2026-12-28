import SixBirdsBH.Replica.Gravitational.WallDriftJoint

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

variable {P Q : ℕ → ℝ} {R T : ℝ}


theorem ordered_draw (lam : ℝ) (D : ℕ) : ∀ᵐ X ∂law lam D, StrictMono X := by
  let S := bohrOrderedSpectrum D (-wall lam) (wall lam)
  have he : ∀ᵐ X ∂(volume.restrict S), StrictMono X :=
    (ae_restrict_mem (bohrOrderedSpectrum_measurable D _ _)).mono fun _ hx => hx.1
  apply ae_smul_measure
  rw [ae_iff] at he ⊢
  exact withDensity_absolutelyContinuous _ _ he

include hl

theorem drift_lip (h : ∀ x, |x| ≤ wall lam → |torusSlope lam P D x| ≤ (D:ℝ)^(1/4:ℝ)) :
    Lip (wall lam) ((D:ℝ)^(1/4:ℝ)) (torusDrift lam P D) := by
  intro x hx y hy
  exact (convex_Icc (-wall lam) (wall lam)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := torusDrift lam P D) (f' := torusSlope lam P D)
    (fun z hz => (drift_deriv hl P D (abs_le.mpr hz)).hasDerivWithinAt)
    (fun z hz => h _ (abs_le.mpr hz)) (abs_le.mp hy) (abs_le.mp hx)

include hb₀ in
theorem displaced_ordered (hp : safeGrowth P) :
    ∀ᶠ d : ℕ in atTop, ∀ᵐ X ∂law lam d, StrictMono (displaced lam b₀ (torusDrift lam P) d X) := by
  obtain ⟨S,hS⟩ := spatial_exists hl hb₀
  filter_upwards [eventually_gt_atTop (0:ℕ),drift_joint hl hp,
    (grain_tends S).eventually_le_const (by norm_num : (0:ℝ) < 1/2)] with d hd hj hg
  have hn := grain_nn hS.1 d
  have hq : ((d:ℝ)⁻¹)^2*(d:ℝ)^(1/4:ℝ) ≤ grain d S^2 :=
    (le_abs_self _).trans (correction_price hS.1 d (le_of_eq (abs_of_pos (by positivity))))
  have hk := drift_lip hl (P := P) (D := d) (fun x hx => (hj x hx).2)
  filter_upwards [inside lam d,ordered_draw lam d] with X hx hX
  intro i j hij
  have hs : shiftField lam b₀ X (X i) - shiftField lam b₀ X (X j) ≤
      grain d S * |X i-X j| :=
    (le_abs_self _).trans ((hS.2 d hd X).2 _ (hx i) _ (hx j))
  have hu := (le_abs_self _).trans (hk _ (hx i) _ (hx j))
  have he : ((d:ℝ)⁻¹)^2*(torusDrift lam P d (X i) - torusDrift lam P d (X j)) ≤
      grain d S^2*|X i-X j| := (mul_le_mul_of_nonneg_left hu (sq_nonneg ((d:ℝ)⁻¹))).trans
    (by rw [←mul_assoc];exact mul_le_mul_of_nonneg_right hq (abs_nonneg _))
  have hh := hX hij
  rw [abs_of_neg (sub_neg.mpr hh)] at hs he
  have hsmall : grain d S + grain d S^2 < 1 := by nlinarith
  unfold displaced
  nlinarith [mul_lt_mul_of_pos_right hsmall (sub_pos.mpr hh)]

#print axioms ordered_draw
#print axioms drift_lip
#print axioms displaced_ordered
end SixBirdsBH.Replica.Gravitational.WallInverse
