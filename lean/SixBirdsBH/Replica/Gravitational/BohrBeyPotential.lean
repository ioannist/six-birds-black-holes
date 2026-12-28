import SixBirdsBH.Replica.Gravitational.BohrGlobalPartition
import SixBirdsBH.Replica.Gravitational.BohrBandEquilibrium

/-! The two growth and curvature conditions of BEY (2.3)–(2.4) for the actual global continuation. -/
noncomputable section
namespace SixBirdsBH.Replica.Gravitational.BohrBeyPotential
open Asymptotics Filter Set BohrThermalEmissionContinuumReturn
open scoped Topology Asymptotics

private def jet (v : ℕ → ℝ) (c y : ℝ) := (∑ j ∈ Finset.range 5, v j*y^j) + c*y^6

private theorem jet_second (v : ℕ → ℝ) (c y : ℝ) :
    iteratedDeriv 2 (jet v c) y = 2*v 2 + 6*v 3*y + 12*v 4*y^2 + 30*c*y^4 := by
  unfold jet
  rw [iteratedDeriv_fun_add (by fun_prop) (by fun_prop),iteratedDeriv_fun_sum (by intro j _; fun_prop)]
  simp_rw [iteratedDeriv_const_mul_field,iteratedDeriv_pow]
  norm_num [Finset.sum_range_succ,Nat.descFactorial]
  ring

private theorem eventually_convex_jet (v : ℕ → ℝ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ y : ℝ in atTop, 0 ≤ iteratedDeriv 2 (jet v c) y := by
  let K := |2*v 2| + |6*v 3| + |12*v 4|
  filter_upwards [eventually_ge_atTop (max 1 (K/(30*c)))] with y hy
  have h1 := (le_max_left 1 (K/(30*c))).trans hy
  have hK := (div_le_iff₀ (by positivity : 0 < 30*c)).mp ((le_max_right 1 _).trans hy)
  have hy0 : 0 ≤ y := by linarith
  have hyy : y ≤ y^2 := by nlinarith [mul_nonneg hy0 (sub_nonneg.mpr h1)]
  have he : K*y^2 ≤ 30*c*y^4 := by
    calc _ ≤ (y*(30*c))*y^2 := mul_le_mul_of_nonneg_right hK (sq_nonneg _)
         _ ≤ _ := by nlinarith [mul_nonneg (by positivity : 0 ≤ 30*c*y^2) (sub_nonneg.mpr hyy)]
  have hb₀ : |2*v 2| ≤ |2*v 2| * y^2 := le_mul_of_one_le_right (abs_nonneg _) (h1.trans hyy)
  have hb₁ := mul_le_mul_of_nonneg_left hyy (abs_nonneg (6*v 3))
  rw [jet_second]
  dsimp [K] at he
  nlinarith [neg_abs_le (2*v 2),mul_le_mul_of_nonneg_right (neg_abs_le (6*v 3)) hy0,
    mul_le_mul_of_nonneg_right (neg_abs_le (12*v 4)) (sq_nonneg y)]

/-- The selected potential has a globally bounded negative part of its
second derivative and exceeds 3 log(1+|x|) outside a compact set. -/
theorem bey_conditions {lam c : ℝ} (hl : 0 < lam) (hc : 0 < c) :
    let V := bohrC4GlobalPotential (canonicalHeatQ lam) c
    (∃ W : ℝ, 0 ≤ W ∧ ∀ x, -2*W ≤ iteratedDeriv 2 V x) ∧
    (∃ R : ℝ, ∀ x, R < |x| → 3*Real.log (1+|x|) < V x) := by
  intro V
  let q := canonicalHeatQ lam
  let b := bohrRawWallScale q * bohrRawWallFactor q
  let v (k : ℕ) := iteratedDeriv k (bohrRawPotential q) b / (k.factorial:ℝ)
  obtain ⟨hC4,hev,_,_,_,_⟩ := bohr_c4_global_potential_properties hl hc
  have ht := eventually_convex_jet v hc
  obtain ⟨B,hB⟩ := eventually_atTop.1 ht
  have htail (x : ℝ) (hx : b < x) (hBx : B ≤ x-b) : 0 ≤ iteratedDeriv 2 V x := by
    have hg : V =ᶠ[𝓝 x] (fun y => jet v c (y-b)) := by
      filter_upwards [lt_mem_nhds hx] with y hy
      change (if b < y then _ else _) = _
      rw [if_pos hy]
      rfl
    rw [hg.iteratedDeriv_eq 2,iteratedDeriv_comp_sub_const]
    exact hB _ hBx
  have heven (x : ℝ) : iteratedDeriv 2 V (-x) = iteratedDeriv 2 V x := by
    have h := iteratedDeriv_comp_neg 2 V x
    rw [show (fun y => V (-y)) = V from funext hev] at h
    simpa using h.symm
  let R := |b| + |B| + 1
  have hL : Continuous (iteratedDeriv 2 V) := hC4.continuous_iteratedDeriv (m:=2) (by norm_num)
  obtain ⟨L,hL⟩ := (isCompact_Icc (a:= -R) (b:=R)).exists_bound_of_continuousOn hL.continuousOn
  constructor
  · refine ⟨|L|,abs_nonneg _,?_⟩
    intro x
    by_cases h : |x| ≤ R
    · have h' := hL x (abs_le.mp h)
      rw [Real.norm_eq_abs] at h'
      linarith [neg_abs_le (iteratedDeriv 2 V x),le_abs_self L,abs_nonneg L]
    · have ht' : 0 ≤ iteratedDeriv 2 V |x| := htail _ (by dsimp [R] at h; linarith [le_abs_self b,abs_nonneg B])
          (by dsimp [R] at h; linarith [le_abs_self b,le_abs_self B])
      have hh : 0 ≤ iteratedDeriv 2 V x := by
        rcases le_or_gt 0 x with hx|hx
        · rwa [abs_of_nonneg hx] at ht'
        · rwa [abs_of_neg hx,heven] at ht'
      linarith [abs_nonneg L]
  · obtain ⟨M,hM⟩ := selected_quadratic_lower hl hc
    refine ⟨|M|+2,?_⟩
    intro x hx
    have hlog := Real.log_le_sub_one_of_pos (by positivity : 0 < 1+|x|)
    have hsq := sq_abs x
    have h₁ : 2 < |x| := by linarith [abs_nonneg M]
    nlinarith [hM x,le_abs_self M,mul_nonneg (abs_nonneg x) (sub_nonneg.mpr h₁.le)]


/-- Both original, unscaled edges have the same strictly positive
square-root coefficient and a first-order relative error as in (2.5). -/
theorem bey_raw_edge_shape {lam : ℝ} (hl : 0 < lam) :
    let a := bohrRawRadius lam
    let C := bohrRawQEdgeCoefficient lam
    0 < C ∧ ∃ R : ℝ → ℝ,
      (fun h => R h - 1) =O[𝓝 (0:ℝ)] (fun h => h) ∧
      ∀ h ∈ Icc 0 (2*a),
        bohrRawQDensity lam (a-h) = C * Real.sqrt h * R h ∧
        bohrRawQDensity lam (-a+h) = C * Real.sqrt h * R h := by
  intro a C
  have ha : 0 < a := (bohr_raw_radius_lt_wall hl).1
  have haP : 0 < bohrRawQProfile lam a :=
    bohr_raw_q_profile_positive hl (by rw [abs_of_pos ha])
  have hC : 0 < C := div_pos (mul_pos haP (Real.sqrt_pos_of_pos (by positivity))) (by positivity)
  let R (h : ℝ) := bohrRawQProfile lam (a-h) * Real.sqrt (2*a-h) / (2*Real.pi*C)
  have he : 2*Real.pi*C = bohrRawQProfile lam a * Real.sqrt (2*a) := by
    change 2*Real.pi * (bohrRawQProfile lam a * Real.sqrt (2*a) / (2*Real.pi)) = _
    field_simp
  have hr : R 0 = 1 := by
    simp only [R,sub_zero,he]
    exact div_self (mul_pos haP (Real.sqrt_pos_of_pos (by positivity))).ne'
  have hd : DifferentiableAt ℝ R 0 := by
    have hu : DifferentiableAt ℝ (fun h : ℝ => a-h) 0 := by fun_prop
    have hv : DifferentiableAt ℝ (fun h : ℝ => 2*a-h) 0 := by fun_prop
    have hne : 2*a-(0:ℝ) ≠ 0 := by simp [ha.ne']
    exact (((bohr_raw_q_profile_differentiable hl _).comp 0 hu).mul
      (hv.hasDerivAt.sqrt hne).differentiableAt).div_const _
  refine ⟨hC,R,by simpa only [hr,sub_zero] using hd.isBigO_sub,?_⟩
  intro h hh
  have hv : bohrRawQDensity lam (a-h) = C*Real.sqrt h*R h := by
    unfold bohrRawQDensity
    change bohrRawQProfile lam (a-h) * Real.sqrt (a^2-(a-h)^2) / (2*Real.pi) = _
    rw [show a^2-(a-h)^2 = h*(2*a-h) by ring,Real.sqrt_mul hh.1]
    dsimp only [R]
    field_simp [Real.pi_ne_zero,hC.ne']
  exact ⟨hv,by rw [show -a+h = -(a-h) by ring,bohr_raw_q_density_even,hv]⟩


/-- A single positive continuation coefficient gives the variational
condition and both BEY growth conditions on the same global law. -/
theorem selected_bey_potential {lam : ℝ} (hl : 0 < lam) :
    let a := bohrRawRadius lam
    let q := canonicalHeatQ lam
    ∃ c : ℝ, 0 < c ∧
      let V := bohrC4GlobalPotential q c
      ContDiff ℝ 4 V ∧
      (∃ W : ℝ, 0 ≤ W ∧ ∀ x, -2*W ≤ iteratedDeriv 2 V x) ∧
      (∃ R : ℝ, ∀ x, R < |x| → 3*Real.log (1+|x|) < V x) ∧
      (∀ x ∈ Icc (-a) a, 2 * BohrExteriorEquilibrium.logPotential lam x - V x = 2*Real.log (a/2)) ∧
      (∀ x, a < |x| → 2 * BohrExteriorEquilibrium.logPotential lam x - V x < 2*Real.log (a/2)) := by
  intro a q
  obtain ⟨c,hc,heq,hs⟩ := BohrBandEquilibrium.global_variational_equilibrium hl
  obtain ⟨hderiv,hgrowth⟩ := bey_conditions hl hc
  exact ⟨c,hc,(bohr_c4_global_potential_properties hl hc).1,hderiv,hgrowth,heq,hs⟩

#print axioms selected_bey_potential
#print axioms bey_conditions
#print axioms bey_raw_edge_shape
end SixBirdsBH.Replica.Gravitational.BohrBeyPotential
