import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Affine energy and velocity on the matched retirement geometry
(2253)–(2255). The radial component may have either sign and the
causal cone includes an arbitrary angular velocity. -/

open Set

namespace SixBirdsBH.Singularity

private theorem late_cone_product {z zeta : ℝ} (hz : z ∈ Icc (-1 : ℝ) 1)
    (hζ : zeta ∈ Icc (0 : ℝ) 1) : 0 ≤ 1 - zeta*z ∧ |z*(z-zeta)| ≤ 1-zeta*z := by
  have hAbsZ : |z| ≤ 1 := abs_le.mpr hz
  have hZsq : 0 ≤ 1 - z^2 := by
    rw [← sq_abs]
    nlinarith only [(sq_le_sq₀ (abs_nonneg z) (by norm_num : (0 : ℝ) ≤ 1)).2 hAbsZ]
  have hζsq : 0 ≤ 1 - zeta^2 := by
    nlinarith only [(sq_le_sq₀ hζ.1 (by norm_num : (0 : ℝ) ≤ 1)).2 hζ.2]
  have hclock : 0 ≤ 1-zeta*z := by
    nlinarith only [mul_le_mul_of_nonneg_left hz.2 hζ.1, hζ.2]
  have hDiff : |z-zeta| ≤ 1-zeta*z := by
    apply (sq_le_sq₀ (abs_nonneg _) hclock).1
    rw [sq_abs]
    nlinarith only [mul_nonneg hZsq hζsq]
  refine ⟨hclock, ?_⟩
  rw [abs_mul]
  exact (mul_le_mul hAbsZ hDiff (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

/-- In the exact late Euler identity the logarithmic energy bound has
no division by the factor `1-zeta*z`. The bound therefore applies
also on the constant-retarded-time radial generator. -/
theorem late_geodesic_log_energy_rate {N e z zeta logNRate logCRate : ℝ}
    (hN : 0 < N) (he : 0 < e) (hz : z ∈ Icc (-1 : ℝ) 1) (hζ : zeta ∈ Icc (0 : ℝ) 1) :
    0 ≤ e*(1-zeta*z)/N ∧
      |e^2*((1-zeta*z)*logNRate + (1/2)*z*(z-zeta)*logCRate)/(N*e)| ≤
        (|logNRate| + |logCRate|/2)*(e*(1-zeta*z)/N) := by
  obtain ⟨hclock, hprod⟩ := late_cone_product hz hζ
  refine ⟨div_nonneg (mul_nonneg he.le hclock) hN.le, ?_⟩
  have hRate : |(1-zeta*z)*logNRate + (1/2)*z*(z-zeta)*logCRate| ≤
      (1-zeta*z)*(|logNRate| + |logCRate|/2) := by
    refine (abs_add_le ..).trans ?_
    simp only [abs_mul, abs_of_nonneg hclock, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/2)]
    rw [abs_mul] at hprod
    nlinarith only [mul_le_mul_of_nonneg_right hprod (abs_nonneg logCRate)]
  rw [show e^2*((1-zeta*z)*logNRate + (1/2)*z*(z-zeta)*logCRate)/(N*e) =
      e/N*((1-zeta*z)*logNRate + (1/2)*z*(z-zeta)*logCRate) by field_simp]
  rw [abs_mul, abs_of_nonneg (div_nonneg he.le hN.le)]
  exact (mul_le_mul_of_nonneg_left hRate (div_nonneg he.le hN.le)).trans_eq (by ring)

/-- The geodesic energy is bounded by the single loss budget of the
original retarded schedule, independently of the number of core
visits. This uses the exact Euler rate and retarded-clock derivative
with the same radial and angular causal constraint. -/
theorem late_geodesic_all_visits_energy_bound {start stop K : ℝ} (hinterval : start ≤ stop)
    {u N e z zeta logNRate logCRate energy q lam dq dlam : ℝ → ℝ}
    (hN : ∀ s ∈ Icc start stop, 0 < N s) (he : ∀ s ∈ Icc start stop, 0 < e s)
    (hz : ∀ s ∈ Icc start stop, z s ∈ Icc (-1 : ℝ) 1)
    (hζ : ∀ s ∈ Icc start stop, zeta s ∈ Icc (0 : ℝ) 1)
    (henergy : ∀ s ∈ Icc start stop, energy s = N s*e s)
    (hEuler : ∀ s ∈ Icc start stop,
      HasDerivAt energy ((e s)^2*((1-zeta s*z s)*logNRate s
        + (1/2)*z s*(z s-zeta s)*logCRate s)) s)
    (hClock : ∀ s ∈ Icc start stop, HasDerivAt u (e s*(1-zeta s*z s)/N s) s)
    (hq : ∀ v, HasDerivAt q (dq v) v) (hlam : ∀ v, HasDerivAt lam (dlam v) v)
    (hRate : ∀ s ∈ Icc start stop, |logNRate s|+|logCRate s|/2 ≤ K*(-(dq (u s)+dlam (u s)))) :
    u start ≤ u stop ∧ energy stop ≤
      energy start * Real.exp (K*(q (u start)+lam (u start) - (q (u stop)+lam (u stop)))) := by
  have hPos (s : ℝ) (hs : s ∈ Icc start stop) : 0 < energy s := by
    rw [henergy s hs]
    exact mul_pos (hN s hs) (he s hs)
  let uRate := fun s => e s*(1-zeta s*z s)/N s
  let logRate := fun s => (e s)^2*((1-zeta s*z s)*logNRate s
    + (1/2)*z s*(z s-zeta s)*logCRate s)/energy s
  let budget := fun s => Real.log (energy s) + K*(q (u s)+lam (u s))
  have hPoint (s : ℝ) (hs : s ∈ Icc start stop) :
      0 ≤ uRate s ∧ |logRate s| ≤ (|logNRate s| + |logCRate s|/2)*uRate s := by
    dsimp only [uRate, logRate]
    rw [henergy s hs]
    exact late_geodesic_log_energy_rate (hN s hs) (he s hs) (hz s hs) (hζ s hs)
  have hBudgetDerivative (s : ℝ) (hs : s ∈ Icc start stop) :
      HasDerivAt budget (logRate s + K*((dq (u s)+dlam (u s))*uRate s)) s := by
    have hqComp := (hq (u s)).comp s (hClock s hs)
    have hlamComp := (hlam (u s)).comp s (hClock s hs)
    convert ((hEuler s hs).log (hPos s hs).ne').add ((hqComp.add hlamComp).const_mul K) using 1
    dsimp only [logRate, uRate]
    ring
  have hBudgetAntitone : AntitoneOn budget (Icc start stop) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (fun s hs => (hBudgetDerivative s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hBudgetDerivative s (interior_subset hs)).hasDerivWithinAt) ?_
    intro s hs
    have h := interior_subset hs
    have hPoint' := hPoint s h
    have hBound := mul_le_mul_of_nonneg_right (hRate s h) hPoint'.1
    nlinarith only [(le_abs_self (logRate s)).trans (hPoint'.2.trans hBound)]
  have hClockMono : MonotoneOn u (Icc start stop) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun s hs => (hClock s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hClock s (interior_subset hs)).hasDerivWithinAt)
      (fun s hs => (hPoint s (interior_subset hs)).1)
  have hs : start ∈ Icc start stop := ⟨le_rfl, hinterval⟩
  have ht : stop ∈ Icc start stop := ⟨hinterval, le_rfl⟩
  refine ⟨hClockMono hs ht hinterval, ?_⟩
  have hLog := hBudgetAntitone hs ht hinterval
  dsimp only [budget] at hLog
  have hExp := Real.exp_le_exp.mpr (show Real.log (energy stop) ≤ Real.log (energy start) +
      K*(q (u start)+lam (u start) - (q (u stop)+lam (u stop))) by linarith)
  rwa [Real.exp_add, Real.exp_log (hPos _ hs), Real.exp_log (hPos _ ht)] at hExp

/-- The late energy controls ordinary time and the full Cartesian
spatial velocity, including the angular contribution. Here `angularSq`
is the areal angular speed squared. The polar formula extends at the
regular axis in Cartesian coordinates. -/
theorem late_geodesic_coordinate_velocity_bound
    {N C D Nmin Dmax e energy tDot rDot angularSq : ℝ}
    (hNmin : 0 < Nmin) (hN : Nmin ≤ N) (hC : C ∈ Ioc (0 : ℝ) 1)
    (hD : |D| ≤ Dmax) (he : 0 < e) (henergy : energy = N*e)
    (hTime : tDot = e/N-D*rDot) (hAngular : 0 ≤ angularSq)
    (hCausal : rDot^2/C + angularSq ≤ e^2) :
    rDot^2+angularSq ≤ (energy/Nmin)^2 ∧
      |tDot| ≤ (Nmin⁻¹ + Dmax)*(energy/Nmin) := by
  have hN0 : 0 < N := hNmin.trans_le hN
  have hCar : rDot^2+angularSq ≤ e^2 := by
    have hrad : rDot^2 ≤ rDot^2/C :=
      (le_div_iff₀ hC.1).2 (mul_le_of_le_one_right (sq_nonneg _) hC.2)
    linarith only [hrad, hCausal]
  have hR : |rDot| ≤ e := by
    apply (sq_le_sq₀ (abs_nonneg _) he.le).1
    rw [sq_abs]
    linarith only [hCar, hAngular]
  have hE : e ≤ energy/Nmin := (le_div_iff₀ hNmin).2 (by
    rw [henergy, mul_comm N]
    exact mul_le_mul_of_nonneg_left hN he.le)
  have hDmax : 0 ≤ Dmax := (abs_nonneg _).trans hD
  refine ⟨hCar.trans ((sq_le_sq₀ he.le (he.le.trans hE)).2 hE), ?_⟩
  rw [hTime]
  calc
    |e/N-D*rDot| ≤ |e/N| + |D*rDot| := abs_sub _ _
    _ = e*N⁻¹ + |D| * |rDot| := by
      rw [abs_of_nonneg (div_nonneg he.le hN0.le), abs_mul, div_eq_mul_inv]
    _ ≤ e*Nmin⁻¹ + Dmax*e := add_le_add
      (mul_le_mul_of_nonneg_left (inv_anti₀ hNmin hN) he.le)
      (mul_le_mul hD hR (abs_nonneg _) hDmax)
    _ = (Nmin⁻¹+Dmax)*e := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hE (by positivity)

#print axioms late_geodesic_log_energy_rate
#print axioms late_geodesic_all_visits_energy_bound
#print axioms late_geodesic_coordinate_velocity_bound

end SixBirdsBH.Singularity
