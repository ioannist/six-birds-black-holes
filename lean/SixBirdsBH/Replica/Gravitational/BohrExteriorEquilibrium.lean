import SixBirdsBH.Replica.Gravitational.BohrThermalEmissionContinuumReturn

/-! Continuation of the hard-wall variational inequality to the very
Taylor-plus-sextic potential used in the public edge package. -/
noncomputable section
namespace SixBirdsBH.Replica.Gravitational.BohrExteriorEquilibrium
open Filter MeasureTheory Set BohrThermalEmissionContinuumReturn
open scoped Topology

def logPotential (lam x : ℝ) :=
  ∫ y : ℝ, Real.log |x-y| * bohrRawQDensity lam y

private theorem density_cont {lam : ℝ} (hl : 0 < lam) : Continuous (bohrRawQDensity lam) := by
  unfold bohrRawQDensity
  exact ((bohr_raw_q_profile_smooth hl).continuous.mul
    (Real.continuous_sqrt.comp (continuous_const.sub (continuous_id.pow 2)))).div_const _

theorem log_even (lam x : ℝ) : logPotential lam (-x) = logPotential lam x := by
  unfold logPotential
  rw [← integral_neg_eq_self (fun y : ℝ => Real.log |(-x)-y| * bohrRawQDensity lam y)]
  simp_rw [bohr_raw_q_density_even,show ∀ y : ℝ, -x - -y = -(x-y) by intro y; ring,abs_neg]

private theorem supported {lam : ℝ} (hl : 0 < lam) (x : ℝ) :
    (∫ y in Icc (-bohrRawRadius lam) (bohrRawRadius lam),
      Real.log |x-y| * bohrRawQDensity lam y) = logPotential lam x := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro y hy
  have h : bohrRawRadius lam ≤ |y| := le_of_not_ge (fun he => hy (abs_le.mp he))
  rw [(bohr_raw_q_density_support hl).2 h,mul_zero]

/-- At every distance t outside the wall the *actual* integrated logarithmic
potential grows at most linearly, at a price fixed on the original support. -/
theorem exterior_log_price {lam b : ℝ} (hl : 0 < lam) (hb : bohrRawRadius lam < b) :
    ∃ K : ℝ, ∀ t : ℝ, 0 ≤ t → logPotential lam (b+t) ≤ logPotential lam b + K*t := by
  let a := bohrRawRadius lam
  let S := Icc (-a) a
  let dens := bohrRawQDensity lam
  have hc : Continuous dens := density_cont hl
  have hd : IntegrableOn dens S := hc.continuousOn.integrableOn_compact isCompact_Icc
  have hlog (u : ℝ) (hu : a < u) : IntegrableOn (fun y => Real.log |u-y| * dens y) S := by
    have hne (y : ℝ) (hy : y ∈ S) : |u-y| ≠ 0 :=
      abs_ne_zero.mpr (sub_ne_zero.mpr (ne_of_gt (hy.2.trans_lt hu)))
    have hh : ContinuousOn (fun y : ℝ => Real.log |u-y| * dens y) S :=
      (((continuous_const.sub continuous_id).abs.continuousOn.log hne).mul hc.continuousOn)
    exact hh.integrableOn_compact isCompact_Icc
  refine ⟨(∫ y in S, dens y)/(b-a),fun t ht => ?_⟩
  rw [← supported hl (b+t), ← supported hl b]
  have rhs : (∫ y in S, Real.log |b-y| * dens y + (t/(b-a))*dens y) =
      (∫ y in S, Real.log |b-y| * dens y) + ((∫ y in S, dens y)/(b-a))*t := by
    rw [integral_add (hlog b hb) (hd.const_mul _),integral_const_mul]; ring
  rw [← rhs]
  refine setIntegral_mono_on (hlog _ (by dsimp [a] at *; linarith))
    ((hlog _ hb).add (hd.const_mul _)) measurableSet_Icc (fun y hy => ?_)
  have hby : 0 < b-y := by have := hy.2; dsimp [S,a] at *; linarith
  have hbt : 0 < b+t-y := by linarith
  have hba : 0 < b-a := sub_pos.mpr hb
  have hdens : 0 ≤ dens y := by
    rcases lt_or_ge |y| a with h|h
    · exact ((bohr_raw_q_density_support hl).1.mpr h).le
    · exact ((bohr_raw_q_density_support hl).2 h).ge
  have hratio := Real.log_le_sub_one_of_pos (div_pos hbt hby)
  rw [Real.log_div hbt.ne' hby.ne'] at hratio
  have hrat : (b+t-y)/(b-y)-1 = t/(b-y) := by field_simp; ring
  rw [hrat] at hratio
  have hsmall : t/(b-y) ≤ t/(b-a) :=
    div_le_div_of_nonneg_left ht hba (by linarith [hy.2])
  rw [abs_of_pos hby, abs_of_pos hbt, ← add_mul]
  exact mul_le_mul_of_nonneg_right (by linarith) hdens

private theorem sextic_dominates (k : ℕ → ℝ) (v K : ℝ) (hv : v < k 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, 0 ≤ t →
      v + K*t < (∑ j ∈ Finset.range 5, k j*t^j) + c*t^6 := by
  let P := fun t : ℝ => ∑ j ∈ Finset.range 5, k j*t^j
  have hP : Continuous P := by dsimp [P]; fun_prop
  have h0 : v + K*0 < P 0 := by simpa [P,Finset.sum_range_succ] using hv
  have he : ∀ᶠ t : ℝ in 𝓝 0, v + K*t < P t :=
    (continuous_const.add (continuous_const.mul continuous_id)).continuousAt.eventually_lt hP.continuousAt h0
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp he
  let q := max 1 ε⁻¹
  let M := ∑ j ∈ Finset.range 5, |k j|
  let c := (1+|v|+|K|+M)*q^6
  have hq : 1 ≤ q := le_max_left _ _
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨c,hc,fun t ht => ?_⟩
  by_cases h : t < ε
  · have hin : t ∈ Metric.ball 0 ε := by simpa [Metric.mem_ball, Real.dist_eq, abs_of_nonneg ht] using h
    exact (hball hin).trans_le (le_add_of_nonneg_right (mul_nonneg hc.le (pow_nonneg ht 6)))
  · have hεt := le_of_not_gt h
    have hu : 1 ≤ q*t := by
      calc 1 = ε⁻¹*ε := (inv_mul_cancel₀ hε.ne').symm
           _ ≤ q*t := mul_le_mul (le_max_right _ _) hεt hε.le (by linarith)
    have htu : t ≤ q*t := by simpa using mul_le_mul_of_nonneg_right hq ht
    let B := (q*t)^6
    have h1 : 1 ≤ B := one_le_pow₀ hu
    have hpower (j : ℕ) (hj : j ≤ 6) : t^j ≤ B :=
      (pow_le_pow_left₀ ht htu _).trans (pow_le_pow_right₀ hu hj)
    have hsum : |P t| ≤ M*B := by
      dsimp [P,M]; rw [Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
      rw [abs_mul,abs_of_nonneg (pow_nonneg ht _)]
      exact mul_le_mul_of_nonneg_left (hpower j (by have := Finset.mem_range.mp hj; omega)) (abs_nonneg _)
    have hv' := (le_abs_self v).trans (le_mul_of_one_le_right (abs_nonneg v) h1)
    have hK : K*t ≤ |K| * B := mul_le_mul (le_abs_self _) (by simpa using hpower 1 (by decide)) ht (abs_nonneg _)
    have hcB : c*t^6 = (1+|v|+|K|+M)*B := by dsimp [c,B]; ring
    change v + K*t < P t + c*t^6
    rw [hcB]
    linarith [neg_abs_le (P t)]

/-- The precise equilibrium field of the edge package for some positive
sextic coefficient. Its only equilibrium input is on the original hard wall. -/
theorem one_cut_from_hard_wall {lam ℓ : ℝ} (hl : 0 < lam) :
    let a := bohrRawRadius lam
    let q := canonicalHeatQ lam
    let b := bohrRawWallScale q * bohrRawWallFactor q
    (∀ x ∈ Icc (-a) a, 2 * logPotential lam x - bohrRawPotential q x = ℓ) →
    (∀ x ∈ Icc (-b) b, a < |x| → 2 * logPotential lam x - bohrRawPotential q x < ℓ) →
    ∃ c : ℝ, 0 < c ∧
      (∀ x ∈ Icc (-a) a, 2 * logPotential lam x - bohrC4GlobalPotential q c x = ℓ) ∧
      (∀ x : ℝ, a < |x| → 2 * logPotential lam x - bohrC4GlobalPotential q c x < ℓ) := by
  intro a q b hinside hwall
  obtain ⟨ha,hab,_⟩ := bohr_raw_radius_lt_wall hl
  have hb : 0 < b := ha.trans hab
  obtain ⟨K,hK⟩ := exterior_log_price hl hab
  let k := fun j => iteratedDeriv j (bohrRawPotential q) b / (j.factorial : ℝ)
  have hk : 2*logPotential lam b - ℓ < k 0 := by
    have hh := hwall b ⟨by linarith,le_rfl⟩ (by rwa [abs_of_pos hb])
    have hzero : k 0 = bohrRawPotential q b := by simp [k]
    rw [hzero]; linarith
  obtain ⟨c,hc,hlarge⟩ := sextic_dominates k _ (2*K) hk
  obtain ⟨_,heven,hon,hsupp,_,_⟩ := bohr_c4_global_potential_properties hl hc
  refine ⟨c,hc,fun x hx => ?_,fun x hx => ?_⟩
  · rw [hsupp hx]; exact hinside x hx
  · by_cases hw : |x| ≤ b
    · rw [hon (abs_le.mp hw)]
      exact hwall x (abs_le.mp hw) hx
    · have hxb := lt_of_not_ge hw
      have pos (u : ℝ) (hu : b < u) :
          2* logPotential lam u - bohrC4GlobalPotential q c u < ℓ := by
        have hpot : bohrC4GlobalPotential q c u =
            (∑ j ∈ Finset.range 5, k j*(u-b)^j) + c*(u-b)^6 := by
          simp [bohrC4GlobalPotential, k, b, q, hu]
        have hlog := hK (u-b) (sub_nonneg.mpr hu.le)
        rw [show b + (u-b) = u by ring] at hlog
        have hpoly := hlarge (u-b) (sub_nonneg.mpr hu.le)
        rw [hpot]; linarith
      rcases le_or_gt 0 x with h|h
      · exact pos x (by simpa [abs_of_nonneg h] using hxb)
      · have hh := pos (-x) (by simpa [abs_of_neg h] using hxb)
        rw [log_even,show bohrC4GlobalPotential q c (-x) = bohrC4GlobalPotential q c x from heven x] at hh
        exact hh

#print axioms exterior_log_price
#print axioms one_cut_from_hard_wall

end SixBirdsBH.Replica.Gravitational.BohrExteriorEquilibrium
