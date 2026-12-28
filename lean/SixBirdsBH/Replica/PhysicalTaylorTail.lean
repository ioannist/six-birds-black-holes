import SixBirdsBH.Replica.PhysicalTaylorRank
import SixBirdsBH.Replica.PhysicalSYKMomentBound
import SixBirdsBH.Replica.Gravitational.BohrGaussianPrices

/-! The squared Taylor-tail bound on a compact physical time window.
Polynomials and exponentials use the same matrix draw at every time. -/
noncomputable section
open Matrix Finset MeasureTheory NormedSpace
open scoped BigOperators Matrix Matrix.Norms.Frobenius ENNReal NNReal

namespace SixBirdsBH.Replica

private def taylorMomentPrice (c2 : ℝ) (k : ℕ) : ℝ :=
  (Nat.doubleFactorial (2*k-1) : ℝ) * c2^k / (k.factorial : ℝ)^2

private theorem taylor_moment_step (c2 : ℝ) (k : ℕ) (hk : 1 ≤ k) :
    taylorMomentPrice c2 (k+1) * (k+1 : ℝ)^2 = taylorMomentPrice c2 k * (c2 * (2*k+1 : ℝ)) := by
  have hf : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  unfold taylorMomentPrice
  rw [show 2*(k+1)-1 = 2*k+1 by omega, Nat.doubleFactorial_add_one, Nat.factorial_succ,
    Nat.cast_mul, Nat.cast_mul, pow_succ]
  push_cast
  field_simp [hf]
  <;> ring

private theorem taylor_moment_half_ratio (c2 : ℝ) (hc : 0 ≤ c2) (L j : ℕ) (hL : 8*c2 ≤ L) :
    taylorMomentPrice c2 (L+1+j) ≤ taylorMomentPrice c2 (L+1) * ((1/2 : ℝ)^j)^2 := by
  induction j with
  | zero => simp
  | succ j ih =>
    let k := L+1+j
    have hs : taylorMomentPrice c2 (k+1) ≤ taylorMomentPrice c2 k * (1/2 : ℝ)^2 := by
      have hk : (L : ℝ) ≤ k := by exact_mod_cast (show L ≤ k by dsimp [k]; omega)
      have hp : (0 : ℝ) < k+1 := by positivity
      apply le_of_mul_le_mul_right _ (sq_pos_of_pos hp)
      rw [taylor_moment_step c2 k (by dsimp [k]; omega), mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by unfold taylorMomentPrice; positivity)
      nlinarith [mul_nonneg (sub_nonneg.mpr (hL.trans hk)) (show (0 : ℝ) ≤ 2*k+1 by positivity)]
    change taylorMomentPrice c2 (k+1) ≤ _
    refine hs.trans ((mul_le_mul_of_nonneg_right ih (by positivity)).trans_eq ?_)
    rw [pow_succ (1/2 : ℝ) j, mul_pow, mul_assoc]

private theorem thermal_frobenius_square {A B : Type*} [Fintype A] [Fintype B]
    (K : Matrix (A × B) (A × B) ℂ) : ‖K‖^2 = physicalTFDNormSq K := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt]
  · simp only [Real.rpow_two, Complex.sq_norm, physicalTFDNormSq]
  · positivity

private theorem thermal_power_norm {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (H : Matrix (A × B) (A × B) ℂ) (hH : H.IsHermitian) (k : ℕ) :
    ‖H^k‖^2 = ((H^(2*k)).trace).re := by
  rw [thermal_frobenius_square]
  have h := congrArg Complex.re (physical_tfd_gibbs_norm (H^k))
  rw [Complex.ofReal_re, Matrix.conjTranspose_pow, hH.eq, ← pow_add, ← two_mul] at h
  exact h.symm

private theorem thermal_complex_time_norm (β t T : ℝ) (ht : |t| ≤ T) :
    ‖Complex.ofReal (-β/2) - Complex.I*(t : ℂ)‖ ≤ Real.sqrt (β^2/4+T^2) := by
  rw [Complex.norm_def]
  apply Real.sqrt_le_sqrt
  simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im]
  nlinarith [sq_abs t, abs_nonneg t, mul_nonneg (sub_nonneg.mpr ht) (show 0 ≤ T+|t| by linarith [abs_nonneg t])]

private theorem thermal_amplitude_tail {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (H : Matrix (A × B) (A × B) ℂ) (z : ℂ)
    (a : ℝ) (ha : ‖z‖ ≤ a) (L : ℕ)
    (hs : Summable (fun j => (a^(L+1+j) / ((L+1+j).factorial : ℝ)) * ‖H^(L+1+j)‖)) :
    ‖exp (z • H) - ∑ k ∈ Finset.range (L+1), (z^k/(k.factorial : ℂ)) • H^k‖ ≤
      ∑' j, (a^(L+1+j) / ((L+1+j).factorial : ℝ)) * ‖H^(L+1+j)‖ := by
  let w (k : ℕ) : Matrix (A × B) (A × B) ℂ := (z^k/(k.factorial : ℂ)) • H^k
  have hw (k : ℕ) : ((k.factorial : ℂ)⁻¹) • (z • H)^k = w k := by
    rw [smul_pow, smul_smul, mul_comm, ← div_eq_mul_inv]
  have hsum : Summable w := by
    simpa only [hw] using NormedSpace.expSeries_summable' (𝕂 := ℂ) (z • H)
  have he : exp (z • H) = ∑' k, w k := by
    rw [show exp (z • H) = ∑' k : ℕ, ((k.factorial : ℂ)⁻¹) • (z • H)^k from
      congrFun (NormedSpace.exp_eq_tsum ℂ) (z • H)]
    simp_rw [hw]
  have hbound (j : ℕ) : ‖w (j+(L+1))‖ ≤
      (a^(L+1+j) / ((L+1+j).factorial : ℝ)) * ‖H^(L+1+j)‖ := by
    rw [add_comm j]
    dsimp only [w]
    rw [norm_smul, norm_div, norm_pow, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) ha _) (by positivity)) (norm_nonneg _)
  have hz : Summable (fun j => ‖w (j+(L+1))‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbound hs
  change ‖exp (z • H) - ∑ k ∈ Finset.range (L+1), w k‖ ≤ _
  rw [he, ← hsum.sum_add_tsum_nat_add (L+1), add_sub_cancel_left]
  exact (norm_tsum_le_tsum_norm hz).trans (hz.tsum_le_tsum hbound hs)

def physicalSYKUniformTail {n m : ℕ} (J Jhat : ℝ) (g : physicalSYKLabels n m → ℝ)
    (β T : ℝ) (L : ℕ) : ℝ :=
  sSup ((fun t => physicalTFDNormSq (physicalThermalAmplitude (physicalSYKHamiltonian J Jhat g) β t -
    physicalSYKTaylor J Jhat g β t L) / (2 : ℝ)^(n+m)) '' {t : ℝ | |t| ≤ T})

theorem physical_syk_taylor_error_continuous {n m : ℕ} (J Jhat β : ℝ) (L : ℕ) :
    Continuous (fun p : (physicalSYKLabels n m → ℝ) × ℝ =>
      physicalTFDNormSq (physicalThermalAmplitude (physicalSYKHamiltonian J Jhat p.1) β p.2 -
        physicalSYKTaylor J Jhat p.1 β p.2 L) / (2 : ℝ)^(n+m)) := by
  have hH : Continuous (physicalSYKHamiltonian (n := n) (m := m) J Jhat) := by
    unfold physicalSYKHamiltonian
    fun_prop
  simp_rw [← thermal_frobenius_square]
  apply Continuous.div_const
  apply Continuous.pow
  apply Continuous.norm
  apply Continuous.sub
  · unfold physicalThermalAmplitude
    exact NormedSpace.exp_continuous.comp (by fun_prop)
  · unfold physicalSYKTaylor
    fun_prop

theorem physical_syk_taylor_error_bdd {n m : ℕ} (J Jhat : ℝ) (g : physicalSYKLabels n m → ℝ)
    (β T : ℝ) (L : ℕ) :
    BddAbove ((fun t => physicalTFDNormSq (physicalThermalAmplitude (physicalSYKHamiltonian J Jhat g) β t -
      physicalSYKTaylor J Jhat g β t L) / (2 : ℝ)^(n+m)) '' {t : ℝ | |t| ≤ T}) := by
  have h : IsCompact {t : ℝ | |t| ≤ T} := by
    have he : {t : ℝ | |t| ≤ T} = Set.Icc (-T) T := by
      ext t
      change |t| ≤ T ↔ -T ≤ t ∧ t ≤ T
      exact abs_le
    rw [he]
    exact isCompact_Icc
  exact (h.image ((physical_syk_taylor_error_continuous J Jhat β L).comp
    (continuous_const.prodMk continuous_id))).bddAbove

/-- The supremum over the time window lies inside the squared-norm
expectation. The exact factorial price is retained in this bound. -/
theorem physical_syk_uniform_taylor_tail {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (J Jhat β T : ℝ) (hT : 0 ≤ T) (L : ℕ)
    (hL : 8*((J^2/32+Jhat^2/64)*(β^2/4+T^2)) ≤ L) :
    (∫⁻ g, ENNReal.ofReal (physicalSYKUniformTail J Jhat g β T L) ∂physicalSYKDraw n m) ≤
      ENNReal.ofReal (4*taylorMomentPrice ((J^2/32+Jhat^2/64)*(β^2/4+T^2)) (L+1)) := by
  let D := (2 : ℝ)^(n+m)
  let B2 := J^2/32+Jhat^2/64
  let a := Real.sqrt (β^2/4+T^2)
  let c2 := B2*(β^2/4+T^2)
  let H := physicalSYKHamiltonian (n := n) (m := m) J Jhat
  let k (j : ℕ) := L+1+j
  let b (j : ℕ) := (1/2 : ℝ)^j
  let v : ℝ≥0 := ⟨taylorMomentPrice c2 (L+1), by unfold taylorMomentPrice; dsimp [c2,B2]; positivity⟩
  let Y (j : ℕ) (g : physicalSYKLabels n m → ℝ) := (a^(k j) / ((k j).factorial : ℝ)) * ‖(H g)^(k j)‖ / Real.sqrt D
  have hD : 0 < D := by dsimp [D]; positivity
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hY (j : ℕ) : Measurable (Y j) := by
    change Measurable (fun g => _ * ‖(H g)^(k j)‖ / _)
    have hH : Continuous H := by unfold H physicalSYKHamiltonian; fun_prop
    exact (((hH.pow _).norm.measurable.const_mul _).div_const _)
  have hYn (j : ℕ) (g : physicalSYKLabels n m → ℝ) : 0 ≤ Y j g := by
    dsimp only [Y]
    positivity
  have hbudget (j : ℕ) :
      (∫⁻ g, ENNReal.ofReal ((Y j g)^2) ∂physicalSYKDraw n m) ≤ ENNReal.ofReal ((v : ℝ)*(b j)^2) := by
    let mlt := (a^(k j) / ((k j).factorial : ℝ))^2
    have hsq (g : physicalSYKLabels n m → ℝ) :
        (Y j g)^2 = mlt * (((H g)^(2*k j)).trace).re / D := by
      dsimp only [Y, mlt]
      rw [div_pow, mul_pow, thermal_power_norm _ (physical_syk_hermitian J Jhat g), Real.sq_sqrt hD.le]
    have hInt : Integrable (fun g => mlt * (((H g)^(2*k j)).trace).re / D) (physicalSYKDraw n m) :=
      ((physical_syk_trace_power_integrable J Jhat (2*k j)).const_mul mlt).div_const D
    simp_rw [hsq]
    have hpos : 0 ≤ᵐ[physicalSYKDraw n m] (fun g => mlt * (((H g)^(2*k j)).trace).re / D) := by
      filter_upwards with g
      change 0 ≤ mlt * (((H g)^(2*k j)).trace).re / D
      rw [← hsq]
      positivity
    rw [← ofReal_integral_eq_lintegral_ofReal hInt hpos]
    apply ENNReal.ofReal_le_ofReal
    simp_rw [mul_div_assoc]
    rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left (physical_syk_even_trace_moment hn hm J Jhat (k j)) (sq_nonneg _)).trans ?_
    refine le_trans (le_of_eq ?_) (taylor_moment_half_ratio c2 (by dsimp [c2,B2]; positivity) L j hL)
    dsimp only [taylorMomentPrice, mlt, c2, B2, a]
    rw [div_pow, ← pow_mul, Nat.mul_comm, pow_mul, Real.sq_sqrt (by positivity : 0 ≤ β^2/4+T^2), mul_pow]
    ring
  have hb (j : ℕ) : 0 < b j := by dsimp [b]; positivity
  have hbs : Summable b := summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hbval : (∑' j, b j) = 2 := by
    dsimp only [b]
    rw [tsum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num : (1/2 : ℝ) < 1)]
    norm_num
  obtain ⟨hae, hL2⟩ := Gravitational.weighted_series_second_moment
    (physicalSYKDraw n m) Y hY v b hb hbs hbudget
  refine (lintegral_mono_ae ?_).trans (hL2.trans_eq ?_)
  · filter_upwards [hae] with g hg
    apply ENNReal.ofReal_le_ofReal
    simp only [abs_of_nonneg (hYn _ g)] at hg ⊢
    have hs : Summable (fun j => (a^(k j) / ((k j).factorial : ℝ)) * ‖(H g)^(k j)‖) := by
      convert hg.mul_right (Real.sqrt D) using 1
      funext j
      exact (div_mul_cancel₀ _ (Real.sqrt_pos.mpr hD).ne').symm
    apply csSup_le
    · exact ⟨_, ⟨0, by simpa using hT, rfl⟩⟩
    · rintro _ ⟨t, ht, rfl⟩
      let z := Complex.ofReal (-β/2) - Complex.I*(t : ℂ)
      have h := thermal_amplitude_tail (H g) z a (thermal_complex_time_norm β t T ht) L hs
      have hsum : (∑' j, (a^(k j) / ((k j).factorial : ℝ)) * ‖(H g)^(k j)‖) =
          (∑' j, Y j g) * Real.sqrt D := by
        rw [← tsum_mul_right]
        apply tsum_congr
        intro j
        exact (div_mul_cancel₀ _ (Real.sqrt_pos.mpr hD).ne').symm
      change physicalTFDNormSq (exp (z • H g) - ∑ q ∈ Finset.range (L+1),
        (z^q/(q.factorial : ℂ)) • (H g)^q) / D ≤ _
      rw [← thermal_frobenius_square]
      apply (div_le_iff₀ hD).2
      have hsq := pow_le_pow_left₀ (norm_nonneg _) (h.trans_eq hsum) 2
      rwa [mul_pow, Real.sq_sqrt hD.le] at hsq
  · rw [hbval]
    congr 1
    dsimp [v]
    ring

#print axioms physical_syk_uniform_taylor_tail

private theorem taylor_moment_elementary_bound (c2 : ℝ) (hc : 0 ≤ c2) (k : ℕ) (hk : 0 < k) :
    taylorMomentPrice c2 k ≤ (2*(Real.exp 1)^2*c2/k)^k := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hdf : (Nat.doubleFactorial (2*k-1) : ℝ) ≤ (2*(k : ℝ))^k := by
    obtain ⟨j,rfl⟩ : ∃ j, k = j+1 := ⟨k-1, by omega⟩
    rw [show 2*(j+1)-1 = 2*j+1 by omega, Nat.doubleFactorial_eq_prod_odd, Nat.cast_prod]
    have hprod : (∏ i ∈ Finset.range j, ((2*(i+1)+1 : ℕ) : ℝ)) ≤
        ∏ _i ∈ Finset.range j, 2*((j+1 : ℕ) : ℝ) := by
      apply Finset.prod_le_prod (fun _ _ => by positivity)
      intro i hi
      have hi' := Finset.mem_range.mp hi
      exact_mod_cast (show 2*(i+1)+1 ≤ 2*(j+1) by omega)
    rw [Finset.prod_const, Finset.card_range] at hprod
    have hbase : (1 : ℝ) ≤ 2*((j+1 : ℕ) : ℝ) := by
      exact_mod_cast (show 1 ≤ 2*(j+1) by omega)
    exact hprod.trans (pow_le_pow_right₀ hbase (by omega))
  have hf : ((k.factorial : ℝ)⁻¹) ≤ Real.exp (k : ℝ) / (k : ℝ)^k := by
    apply (le_div_iff₀ (pow_pos hk' _)).2
    simpa [div_eq_mul_inv, mul_comm] using Real.pow_div_factorial_le_exp (k : ℝ) hk'.le k
  unfold taylorMomentPrice
  rw [div_eq_mul_inv, ← inv_pow]
  refine (mul_le_mul (mul_le_mul_of_nonneg_right hdf (pow_nonneg hc k))
    (pow_le_pow_left₀ (by positivity) hf 2) (by positivity) (by positivity)).trans_eq ?_
  rw [show Real.exp (k : ℝ) = Real.exp 1 ^ k by simpa using Real.exp_nat_mul 1 k,
    ← div_pow, ← pow_mul, Nat.mul_comm k, pow_mul, ← mul_pow, ← mul_pow]
  congr 1
  field_simp [hk'.ne']
  <;> ring

theorem physical_syk_uniform_taylor_tail_bound {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (J Jhat β T : ℝ) (hT : 0 ≤ T) (L : ℕ)
    (hL : 8*((J^2/32+Jhat^2/64)*(β^2/4+T^2)) ≤ L) :
    (∫⁻ g, ENNReal.ofReal (physicalSYKUniformTail J Jhat g β T L) ∂physicalSYKDraw n m) ≤
      ENNReal.ofReal (4 * (2*(Real.exp 1)^2*((J^2/32+Jhat^2/64)*(β^2/4+T^2))/(L+1))^(L+1)) := by
  refine (physical_syk_uniform_taylor_tail hn hm J Jhat β T hT L hL).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (by norm_num)))
  simpa only [Nat.cast_add, Nat.cast_one] using
    taylor_moment_elementary_bound ((J^2/32+Jhat^2/64)*(β^2/4+T^2)) (by positivity) (L+1) (by omega)

#print axioms physical_syk_uniform_taylor_tail_bound

end SixBirdsBH.Replica
