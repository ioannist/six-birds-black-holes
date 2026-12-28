import SixBirdsBH.Replica.Gravitational.WallDriftHead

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


def torusDrift (lam : ℝ) (P : ℕ → ℝ) (D : ℕ) (x : ℝ) :=
  ∑ m ∈ Finset.range (slowHead D), P m * bohrWardMode lam m x

def torusSlope (lam : ℝ) (P : ℕ → ℝ) (D : ℕ) (x : ℝ) :=
  ∑ m ∈ Finset.range (slowHead D), P m * deriv (bohrWardMode lam m) x

include hl

theorem drift_measurable (P : ℕ → ℝ) (D : ℕ) : Measurable (torusDrift lam P D) :=
  Finset.measurable_sum _ fun m _ => measurable_const.mul (mode_measurable hl m)

theorem drift_deriv (P : ℕ → ℝ) (D : ℕ) {x : ℝ} (hx : |x| ≤ wall lam) :
    HasDerivAt (torusDrift lam P D) (torusSlope lam P D x) x := by
  obtain ⟨R,C₀,C₁,CL,hr,hC₀,hC₁,hCL,hL,hφ⟩ := bohr_ward_native_envelopes hl
  have he : x ∈ Ioo (-R) R := abs_lt.mp (hx.trans_lt hr)
  exact HasDerivAt.fun_sum fun m _ => ((hφ m x he).1.const_mul (P m))

theorem drift_joint (hp : safeGrowth P) :
    ∀ᶠ D in atTop, ∀ x, |x| ≤ wall lam →
      |torusDrift lam P D x| ≤ (D:ℝ)^(1/4:ℝ) ∧ |torusSlope lam P D x| ≤ (D:ℝ)^(1/4:ℝ) := by
  obtain ⟨R,C₀,C₁,CL,hr,hC₀,hC₁,hCL,hL,hφ⟩ := bohr_ward_native_envelopes hl
  obtain ⟨A,hA,hp₀⟩ := hp.mul ((growth_const C₀).mul (growth_exp (lam/2)))
  obtain ⟨B,hB,hp₁⟩ := hp.mul (((growth_const C₁).mul
    (growth_index.pow 2)).mul (growth_exp (lam/2)))
  filter_upwards [head_scale (A+1) (by linarith),head_scale (B+1) (by linarith)]
    with d ha hb
  intro x hx
  have he : x ∈ Ioo (-R) R := abs_lt.mp (hx.trans_lt hr)
  constructor
  · refine (sum_exp_price _ hA ?_).trans ha
    intro m
    refine le_trans ?_ (hp₀ m)
    rw [abs_mul,abs_mul (P m)]
    exact mul_le_mul_of_nonneg_left ((hφ m x he).2.1.trans (le_abs_self _)) (abs_nonneg _)
  · refine (sum_exp_price _ hB ?_).trans hb
    intro m
    refine le_trans ?_ (hp₁ m)
    rw [abs_mul,abs_mul (P m)]
    exact mul_le_mul_of_nonneg_left ((hφ m x he).2.2.trans (le_abs_self _)) (abs_nonneg _)

theorem drift_small (hp : safeGrowth P) : driftSmall lam (torusDrift lam P) :=
  (drift_joint hl hp).mono fun d h => ⟨drift_measurable hl P d,fun x hx => (h x hx).1⟩

#print axioms torusDrift
#print axioms torusSlope
#print axioms drift_measurable
#print axioms drift_deriv
#print axioms drift_joint
#print axioms drift_small
end SixBirdsBH.Replica.Gravitational.WallInverse
