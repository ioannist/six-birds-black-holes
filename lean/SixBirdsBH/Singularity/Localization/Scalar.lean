import Mathlib

/-! Scalar control for the ACTUAL route diagonal dispersion. This does not
assume a localization or capacity bound; its matrix/source return is separate. -/
noncomputable section
namespace SixBirdsBH.Singularity.Localization.ScalarBounds

def routeDispersion (K : ℝ) : ℝ :=
  (2*(K⁻¹)^2+(K⁻¹)^4*(1-K⁻¹)/2)/(K+(K⁻¹)^2)^2

theorem dispersion_nonnegative (K : ℝ) (hK : 4≤K) : 0≤routeDispersion K := by
  have hk : 0<K := by linarith
  have hi : K⁻¹≤1 := by
    have h : (1 : ℝ)/K≤1 := (div_le_one hk).2 (by linarith)
    simpa only [one_div] using h
  have hh : 0≤1-K⁻¹ := sub_nonneg.mpr hi
  unfold routeDispersion
  positivity

theorem twice_dispersion_formula (K : ℝ) (hK : 0<K) :
    2*routeDispersion K=(4*K^3+K-1)/(K*(K^3+1)^2) := by
  have hk : K≠0 := ne_of_gt hK
  have hs : K+K⁻¹^2≠0 := ne_of_gt (by positivity : 0<K+K⁻¹^2)
  have hp : K^3+1≠0 := ne_of_gt (by positivity : 0<K^3+1)
  unfold routeDispersion
  field_simp [hk,hs,hp]
  <;> ring

theorem twice_dispersion_upper (K : ℝ) (hK : 4≤K) :
    2*routeDispersion K≤9/K^4 := by
  have hk : 0<K := by linarith
  rw [twice_dispersion_formula K hk]
  apply (div_le_div_iff₀ (by positivity : 0<K*(K^3+1)^2) (by positivity : 0<K^4)).2
  have hf : 0≤5*K^2-1 := by nlinarith
  have hh := mul_nonneg (pow_nonneg (le_of_lt hk) 5) hf
  nlinarith [pow_nonneg (le_of_lt hk) 4]

theorem route_sqrt_dispersion_upper (K : ℝ) (hK : 4≤K) :
    Real.sqrt 2*Real.sqrt (routeDispersion K)≤3/K^2 := by
  have hk : 0<K := by linarith
  have hq := dispersion_nonnegative K hK
  have hs : (Real.sqrt 2*Real.sqrt (routeDispersion K))^2=2*routeDispersion K := by
    rw [mul_pow,Real.sq_sqrt (by norm_num : (0 : ℝ)≤2),Real.sq_sqrt hq]
  have hb : (3/K^2 : ℝ)^2=9/K^4 := by ring
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [hs,hb]
  exact twice_dispersion_upper K hK

theorem route_capacity_strict_bound (K : ℝ) (hK : 4≤K) :
    1/K+Real.sqrt 2*Real.sqrt (routeDispersion K)≤7/16 := by
  have hk : 0<K := by linarith
  have h1 : (1 : ℝ)/K≤1/4 := (div_le_iff₀ hk).2 (by linarith)
  have h2 : (3 : ℝ)/K^2≤3/16 := (div_le_iff₀ (by positivity : 0<K^2)).2 (by nlinarith)
  have hs := route_sqrt_dispersion_upper K hK
  linarith

theorem route_capacity_vanishing_bound (K : ℝ) (hK : 4≤K) :
    1/K+Real.sqrt 2*Real.sqrt (routeDispersion K)≤4/K := by
  have hk : 0<K := by linarith
  have h3 : (3 : ℝ)/K^2≤3/K :=
    (div_le_div_iff₀ (by positivity : 0<K^2) hk).2 (by nlinarith)
  have hs := route_sqrt_dispersion_upper K hK
  have he : (1/K+3/K : ℝ)=4/K := by ring
  linarith

end SixBirdsBH.Singularity.Localization.ScalarBounds
