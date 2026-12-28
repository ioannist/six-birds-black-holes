import SixBirdsBH.Singularity.Calibration.Base

/-! The actual stationary scalar Schwarzschild potential and its radial
integrability bill, matched to the accepted EF inverse metric. These local
proofs do not construct Jost solutions: the Volterra construction and its
physical scattering identification are supplied separately and must be audited
before this algebra is consumed as a physical greybody result. -/
noncomputable section

namespace SixBirdsBH.SoftHair.Greybody.Radial

open Filter Topology
open SixBirdsBH.Singularity.Calibration

def angular (ell : ℕ) : ℝ := (ell : ℝ)*((ell+1 : ℕ) : ℝ)

def weight (M : ℝ) (ell : ℕ) (r : ℝ) : ℝ :=
  angular ell/r^2+2*M/r^3

def potential (M : ℝ) (ell : ℕ) (r : ℝ) : ℝ :=
  lapse M r*weight M ell r

/-- Integral of V dr* above radius r, since dr*/dr=1/lapse. -/
def tail (M : ℝ) (ell : ℕ) (r : ℝ) : ℝ :=
  angular ell/r+M/r^2

theorem angular_nonneg (ell : ℕ) : 0 ≤ angular ell := by
  unfold angular
  positivity

theorem exterior_radius_pos {M r : ℝ} (hM : 0 < M) (hr : 2*M < r) : 0 < r := by
  linarith

theorem exterior_lapse_pos {M r : ℝ} (hM : 0 < M) (hr : 2*M < r) : 0 < lapse M r := by
  have hp := exterior_radius_pos hM hr
  unfold lapse
  exact sub_pos.mpr ((div_lt_one hp).mpr hr)

theorem weight_pos {M r : ℝ} (ell : ℕ) (hM : 0 < M) (hr : 0 < r) :
    0 < weight M ell r := by
  unfold weight
  exact add_pos_of_nonneg_of_pos (div_nonneg (angular_nonneg ell) (sq_nonneg r))
    (div_pos (by positivity) (pow_pos hr 3))

theorem potential_pos {M r : ℝ} (ell : ℕ) (hM : 0 < M) (hr : 2*M < r) :
    0 < potential M ell r :=
  mul_pos (exterior_lapse_pos hM hr) (weight_pos ell hM (exterior_radius_pos hM hr))

/-- The radial factor is the actual inverse-metric rr coefficient. -/
theorem potential_metric (M : ℝ) (ell : ℕ) (x : Coord) :
    potential M ell (x 1) = inverseMetric M x 1 1*weight M ell (x 1) := rfl

theorem potential_tortoise_density {M r : ℝ} (ell : ℕ)
    (hM : 0 < M) (hr : 2*M < r) :
    potential M ell r/lapse M r = weight M ell r := by
  unfold potential
  exact mul_div_cancel_left₀ _ (ne_of_gt (exterior_lapse_pos hM hr))

/-- Exact primitive, with no desired scattering coefficient as an input. -/
theorem tail_hasDerivAt (M : ℝ) (ell : ℕ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (tail M ell) (-weight M ell r) r := by
  have h1 := (hasDerivAt_const r (angular ell)).div (hasDerivAt_id r) hr
  have h2 := (hasDerivAt_const r M).div ((hasDerivAt_id r).pow 2) (pow_ne_zero 2 hr)
  convert h1.add h2 using 1 <;> dsimp [tail,weight] <;> field_simp <;> ring

theorem tail_pos {M r : ℝ} (ell : ℕ) (hM : 0 < M) (hr : 0 < r) :
    0 < tail M ell r := by
  unfold tail
  exact add_pos_of_nonneg_of_pos (div_nonneg (angular_nonneg ell) hr.le)
    (div_pos hM (pow_pos hr 2))

theorem tail_at_horizon {M : ℝ} (ell : ℕ) (hM : 0 < M) :
    tail M ell (2*M) = angular ell/(2*M)+1/(4*M) := by
  unfold tail
  field_simp
  <;> ring

theorem tail_limit (M : ℝ) (ell : ℕ) :
    Tendsto (tail M ell) atTop (𝓝 0) := by
  have hi : Tendsto (fun r : ℝ => r⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  change Tendsto (fun r : ℝ => angular ell/r+M/r^2) atTop (𝓝 0)
  simpa [div_eq_mul_inv,inv_pow] using
    (hi.const_mul (angular ell)).add ((hi.pow 2).const_mul M)

theorem scalar_potential_control : potential 1 0 4 = 1/64 := by
  norm_num [potential,weight,angular,lapse]

def transmission (a : ℂ) : ℂ := a⁻¹
def reflection (a b : ℂ) : ℂ := b/a
def gamma (a : ℂ) : ℝ := Complex.normSq (transmission a)

/-- This premise is earned by the actual real-potential Jost Wronskian in
the source construction; the present lemma alone does not establish it. -/
theorem incident_nonzero {a b : ℂ}
    (hflux : Complex.normSq a-Complex.normSq b=1) : a ≠ 0 := by
  intro ha
  simp only [ha,Complex.normSq_zero,zero_sub] at hflux
  have hb := Complex.normSq_nonneg b
  linarith

theorem gamma_inverse (a : ℂ) : gamma a = 1/Complex.normSq a := by
  simp [gamma,transmission,one_div]

theorem gamma_pos {a b : ℂ}
    (hflux : Complex.normSq a-Complex.normSq b=1) : 0 < gamma a := by
  exact Complex.normSq_pos.mpr (inv_ne_zero (incident_nonzero hflux))

theorem gamma_le_one {a b : ℂ}
    (hflux : Complex.normSq a-Complex.normSq b=1) : gamma a ≤ 1 := by
  have ha : 1 ≤ Complex.normSq a := by linarith [Complex.normSq_nonneg b]
  rw [gamma_inverse]
  exact (div_le_iff₀ (lt_of_lt_of_le zero_lt_one ha)).mpr (by simpa using ha)

theorem flux_conservation {a b : ℂ}
    (hflux : Complex.normSq a-Complex.normSq b=1) :
    gamma a+Complex.normSq (reflection a b)=1 := by
  have ha : Complex.normSq a ≠ 0 := Complex.normSq_eq_zero.not.mpr (incident_nonzero hflux)
  rw [gamma_inverse,reflection,Complex.normSq_div,← add_div]
  exact (div_eq_one_iff_eq ha).mpr (by linarith)

#print axioms angular
#print axioms weight
#print axioms potential
#print axioms tail
#print axioms angular_nonneg
#print axioms exterior_radius_pos
#print axioms exterior_lapse_pos
#print axioms weight_pos
#print axioms potential_pos
#print axioms potential_metric
#print axioms potential_tortoise_density
#print axioms tail_hasDerivAt
#print axioms tail_pos
#print axioms tail_at_horizon
#print axioms tail_limit
#print axioms scalar_potential_control
#print axioms transmission
#print axioms reflection
#print axioms gamma
#print axioms incident_nonzero
#print axioms gamma_inverse
#print axioms gamma_pos
#print axioms gamma_le_one
#print axioms flux_conservation

end SixBirdsBH.SoftHair.Greybody.Radial
