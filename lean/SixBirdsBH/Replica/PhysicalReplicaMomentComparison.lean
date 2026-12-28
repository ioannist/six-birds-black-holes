import SixBirdsBH.Replica.PhysicalReplicaCompact

/-! The normalized replica moment comparison uses the interacting Gibbs
partition function on the same draw as the numerator. -/
noncomputable section
open Matrix Finset MeasureTheory Filter
open scoped BigOperators Matrix.Norms.L2Operator NNReal ENNReal Topology

namespace SixBirdsBH.Replica

def physicalSYKReplicaGaussianMoment (n m : ℕ) (J Jhat β t : ℝ) (r : ℕ) : ℝ :=
  (Real.exp (-(physicalSYKCouplingBankVariance n m J Jhat : ℝ)*(β^2/4+t^2)))^r

def physicalSYKReplicaLimitMoment (Jhat β t : ℝ) (r : ℕ) : ℝ :=
  (Real.exp (-(Jhat^2/64)*(β^2/4+t^2)))^r

def physicalSYKReplicaSeriesPrice (V P Q S : ℝ) : ℝ :=
  let x := V*S^2/2
  P*((x^2+x)*Real.exp x) + Real.sqrt (2*Q)*S*Real.exp (2*V*S^2)

private theorem physical_replica_series_price_envelope {V B L S v N R : ℝ}
    (hV : 0 ≤ V) (hVB : V ≤ B) (hL : 0 ≤ L) (hS : 0 ≤ S) (hSL : S ≤ R*L)
    (hv : 0 ≤ v) (hN : 1 ≤ N) (hR : 0 ≤ R) :
    let a := B*L^2/2
    let C₁ := 1+8*B*L^2
    physicalSYKReplicaSeriesPrice V (64/N) (v/N^4) S ≤
      (64*(a^2+a)+Real.sqrt (2*v)*L)*(R+1)^7*Real.exp (C₁*R^2)/N := by
  let a := B*L^2/2
  let C₁ := 1+8*B*L^2
  let x := V*S^2/2
  let E := Real.exp (C₁*R^2)
  have hB := hV.trans hVB
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hN0 : 0 < N := zero_lt_one.trans_le hN
  have hR1 : 1 ≤ R+1 := by linarith
  have hsquare : S^2 ≤ R^2*L^2 := by rw [← mul_pow]; exact pow_le_pow_left₀ hS hSL 2
  have hx' : x ≤ a*R^2 := by
    dsimp [x,a]
    have h := mul_le_mul hVB hsquare (sq_nonneg S) hB
    nlinarith
  have hx2 : x^2+x ≤ (a^2+a)*(R+1)^7 := by
    have hR2 : R^2 ≤ (R+1)^7 :=
      (pow_le_pow_left₀ hR (by linarith) 2).trans (pow_le_pow_right₀ hR1 (by decide : 2 ≤ 7))
    have hR4 : R^4 ≤ (R+1)^7 :=
      (pow_le_pow_left₀ hR (by linarith) 4).trans (pow_le_pow_right₀ hR1 (by decide : 4 ≤ 7))
    have hu := pow_le_pow_left₀ hx hx' 2
    rw [mul_pow, ← pow_mul] at hu
    calc
      _ ≤ a^2*R^4 + a*R^2 := add_le_add hu hx'
      _ ≤ a^2*(R+1)^7+a*(R+1)^7 := add_le_add
        (mul_le_mul_of_nonneg_left hR4 (sq_nonneg a)) (mul_le_mul_of_nonneg_left hR2 ha)
      _ = _ := by ring
  have hExp : Real.exp x ≤ E := by
    apply Real.exp_le_exp.mpr
    refine hx'.trans ?_
    exact mul_le_mul_of_nonneg_right (by dsimp [a,C₁]; nlinarith [mul_nonneg hB (sq_nonneg L)]) (sq_nonneg R)
  have hExp' : Real.exp (2*V*S^2) ≤ E := by
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul hVB hsquare (sq_nonneg S) hB
    dsimp [C₁]
    nlinarith [mul_nonneg (mul_nonneg hB (sq_nonneg L)) (sq_nonneg R)]
  have hN2 : N ≤ N^2 := by nlinarith [mul_le_mul_of_nonneg_right hN hN0.le]
  have hσ : Real.sqrt (2*(v/N^4)) ≤ Real.sqrt (2*v)/N := by
    have he : Real.sqrt (2*(v/N^4)) = Real.sqrt (2*v)/N^2 := by
      rw [← mul_div_assoc, Real.sqrt_div (by positivity), show N^4=(N^2)^2 by ring,
        Real.sqrt_sq (sq_nonneg N)]
    rw [he]
    exact div_le_div_of_nonneg_left (Real.sqrt_nonneg _) hN0 hN2
  have hS' : S ≤ L*(R+1)^7 := by
    have hh : R ≤ (R+1)^7 := by
      calc
        _ ≤ R+1 := by linarith
        _ = (R+1)^1 := by rw [pow_one]
        _ ≤ _ := pow_le_pow_right₀ hR1 (by decide : 1 ≤ 7)
    exact hSL.trans (by rw [mul_comm R L]; exact mul_le_mul_of_nonneg_left hh hL)
  change (64/N)*((x^2+x)*Real.exp x)+Real.sqrt (2*(v/N^4))*S*Real.exp (2*V*S^2) ≤ _
  calc
    _ ≤ (64/N)*(((a^2+a)*(R+1)^7)*E) +
        ((Real.sqrt (2*v)/N)*(L*(R+1)^7))*E := by
      apply add_le_add
      · exact mul_le_mul_of_nonneg_left (mul_le_mul hx2 hExp (Real.exp_pos _).le (by positivity)) (by positivity)
      · exact mul_le_mul (mul_le_mul hσ hS' hS (by positivity)) hExp' (Real.exp_pos _).le (by positivity)
    _ = _ := by ring

private theorem normalized_ratio_error (a A d D c : ℂ) (hA : A = c*D)
    (hd : 1 ≤ ‖d‖) (hc : ‖c‖ ≤ 1) :
    ‖a/d-c‖ ≤ ‖a-A‖ + ‖d-D‖ := by
  have hdpos : 0 < ‖d‖ := zero_lt_one.trans_le hd
  have hdn : d ≠ 0 := norm_pos_iff.mp hdpos
  have h : a/d-c = ((a-A) - c*(d-D))/d := by
    rw [hA]
    field_simp [hdn]
    ring
  rw [h,norm_div]
  refine (div_le_self (norm_nonneg _) hd).trans ?_
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul]
  exact add_le_add (le_refl _) (mul_le_of_le_one_left (norm_nonneg _) hc)

theorem physical_syk_gaussian_moment_limit_error {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (J Jhat β t T : ℝ) (ht : |t| ≤ T) (r : ℕ) :
    |physicalSYKReplicaGaussianMoment n m J Jhat β t r - physicalSYKReplicaLimitMoment Jhat β t r| ≤
      2*(r : ℝ)*(Jhat^2/64)*(β^2/4+T^2) / ((2 * min n m : ℕ) : ℝ) := by
  let b := Jhat^2/64
  let bN := (physicalSYKCouplingBankVariance n m J Jhat : ℝ)
  let N := ((2*min n m : ℕ) : ℝ)
  let a := 1/((2*n : ℕ) : ℝ)
  let c := 1/((2*m : ℕ) : ℝ)
  let q := β^2/4+t^2
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hbN : 0 ≤ bN := (physicalSYKCouplingBankVariance n m J Jhat).coe_nonneg
  have hN : 0 < N := by
    dsimp [N]
    exact_mod_cast Nat.mul_pos (by decide : 0 < 2) (lt_min hn hm)
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hq' : q ≤ β^2/4+T^2 := by
    dsimp [q]
    have h := pow_le_pow_left₀ (abs_nonneg t) ht 2
    rw [sq_abs] at h
    linarith
  have hbank : bN = b*(1-a)*(1-c) := by
    have h₀ : bN = physicalSYKInteractionVariance n m Jhat := by
      simp [bN,physicalSYKCouplingBankVariance,physicalSYKInteractionVariance,physicalSYKNonnegativeVariance,
        physicalSYKVariance]
    rw [h₀,physical_syk_interaction_variance n m hn hm]
  have ha0 : 0 ≤ a := by dsimp [a]; positivity
  have hc0 : 0 ≤ c := by dsimp [c]; positivity
  have haN : a ≤ 1/N := by
    apply one_div_le_one_div_of_le hN
    dsimp [N]
    exact_mod_cast Nat.mul_le_mul_left 2 (min_le_left n m)
  have hcN : c ≤ 1/N := by
    apply one_div_le_one_div_of_le hN
    dsimp [N]
    exact_mod_cast Nat.mul_le_mul_left 2 (min_le_right n m)
  have hN1 : 1 ≤ N := by
    dsimp [N]
    exact_mod_cast Nat.succ_le_of_lt (Nat.mul_pos (by decide : 0 < 2) (lt_min hn hm))
  have hNinv : 1/N ≤ 1 := (div_le_iff₀ hN).2 (by simpa using hN1)
  have hgap : 0 ≤ b-bN ∧ b-bN ≤ 2*b/N := by
    rw [hbank, show b-b*(1-a)*(1-c) = b*(a+c-a*c) by ring]
    refine ⟨mul_nonneg hb ?_,?_⟩
    · have h := mul_le_of_le_one_right ha0 (hcN.trans hNinv)
      linarith
    · have h : a+c-a*c ≤ 2/N := by
        linarith [mul_nonneg ha0 hc0, show 2/N = 1/N+1/N by ring]
      exact (mul_le_mul_of_nonneg_left h hb).trans_eq (by ring)
  let u := bN*q*(r : ℝ)
  let v := b*q*(r : ℝ)
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have huv : u ≤ v := by
    dsimp [u,v]
    gcongr
    linarith [hgap.1]
  have hExp : Real.exp (-v) ≤ Real.exp (-u) := Real.exp_le_exp.mpr (neg_le_neg huv)
  have hdiff : Real.exp (-u)-Real.exp (-v) ≤ v-u := by
    have he : Real.exp (-u)-Real.exp (-v) = Real.exp (-u)*(1-Real.exp (-(v-u))) := by
      rw [mul_sub,mul_one,← Real.exp_add,show -u + -(v-u) = -v by ring]
    rw [he]
    refine (mul_le_of_le_one_left ?_ (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu))).trans ?_
    · exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
    · linarith [Real.add_one_le_exp (-(v-u))]
  have hfinite : physicalSYKReplicaGaussianMoment n m J Jhat β t r = Real.exp (-u) := by
    unfold physicalSYKReplicaGaussianMoment
    rw [← Real.exp_nat_mul]
    congr 1
    dsimp [u,bN,q]
    ring
  have hinfty : physicalSYKReplicaLimitMoment Jhat β t r = Real.exp (-v) := by
    unfold physicalSYKReplicaLimitMoment
    rw [← Real.exp_nat_mul]
    congr 1
    dsimp [v,b,q]
    ring
  rw [hfinite,hinfty,abs_of_nonneg (sub_nonneg.mpr hExp)]
  refine hdiff.trans ?_
  change b*q*(r : ℝ)-bN*q*(r : ℝ) ≤ 2*(r : ℝ)*b*(β^2/4+T^2)/N
  rw [show b*q*(r : ℝ)-bN*q*(r : ℝ) = (b-bN)*q*(r : ℝ) by ring]
  have hbN₂ : 0 ≤ 2*b/N := div_nonneg (mul_nonneg (by norm_num) hb) hN.le
  have hr : 0 ≤ (r : ℝ) := Nat.cast_nonneg _
  refine (mul_le_mul_of_nonneg_right (mul_le_mul hgap.2 hq' hq hbN₂) hr).trans_eq ?_
  ring

set_option maxHeartbeats 1600000 in
/-- The literal thermal replica moment, uniformly across a compact time
interval and for every replica count at least two. -/
theorem physical_syk_compact_thermal_moment_comparison {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (J Jhat Q : ℝ) (hQ : 0 ≤ Q)
    (hvariance : ∀ i : physicalSYKLabels n m, physicalSYKVariance J Jhat i ≤ Q)
    (β T : ℝ) (hβ : 0 ≤ β) (hT : 0 ≤ T) (s : ℕ) :
    let μ := physicalSYKDraw n m
    let V := ∑ b : physicalSYKLabels n m, physicalSYKVariance J Jhat b
    let P := 64 / ((2 * min n m : ℕ) : ℝ)
    let r := s+2
    let err (g : physicalSYKLabels n m → ℝ) := ⨆ t : Set.Icc (-T) T,
      ‖(((physicalSYKThermalDensity J Jhat g β t).matrix)^r).trace -
        (physicalSYKReplicaLimitMoment Jhat β t r : ℂ)‖
    Integrable err μ ∧ (∫ g, err g ∂μ) ≤
      physicalSYKReplicaSeriesPrice V P Q ((r : ℝ)*(β+2*T)) +
        physicalSYKReplicaSeriesPrice V P Q ((r : ℝ)*β) +
        2*(r : ℝ)*(Jhat^2/64)*(β^2/4+T^2) / ((2 * min n m : ℕ) : ℝ) := by
  classical
  let r := s+2
  let μ := physicalSYKDraw n m
  letI : IsProbabilityMeasure μ := by
    dsimp [μ, physicalSYKDraw]
    infer_instance
  let K := Set.Icc (-T) T
  letI : Nonempty K := ⟨⟨0,neg_nonpos.mpr hT,hT⟩⟩
  let b1 := physicalSYKFirstBankVariance n m J Jhat
  let b2 := physicalSYKSecondBankVariance n m J Jhat
  let bV := physicalSYKCouplingBankVariance n m J Jhat
  let f (i : Fin r) := (i,i)
  let h (i : Fin r) := (finRotate r i,i)
  let z (t : K) := Complex.ofReal (-β/2) - Complex.I*(t : ℝ)
  let Z := Complex.exp ((r : ℂ)*((b1 : ℝ)+(b2 : ℝ)+(bV : ℝ))*(β : ℂ)^2/2)
  let D := (Fintype.card (Fin r → PhysicalSYKBasis n m) : ℂ)
  let a (g : physicalSYKLabels n m → ℝ) (t : K) :=
    physicalSYKSlotExponential f h J Jhat g (z t) (star (z t)) / D
  let A (t : K) := physicalGaussianSlotExponential b1 b2 bV f h (z t) (star (z t))
  let d (g : physicalSYKLabels n m → ℝ) := (physicalSYKNormalizedGibbs J Jhat g β : ℂ)^r
  let c (t : K) := (physicalSYKReplicaGaussianMoment n m J Jhat β t r : ℂ)
  let cLimit (t : K) := (physicalSYKReplicaLimitMoment Jhat β t r : ℂ)
  let Δ := 2*(r : ℝ)*(Jhat^2/64)*(β^2/4+T^2) / ((2 * min n m : ℕ) : ℝ)
  let N (g : physicalSYKLabels n m → ℝ) := ⨆ t, ‖a g t-A t‖
  let G (g : physicalSYKLabels n m → ℝ) := ‖d g-Z‖
  let E (g : physicalSYKLabels n m → ℝ) := ⨆ t, ‖a g t / d g - cLimit t‖
  have hratio (g : physicalSYKLabels n m → ℝ) (t : K) :
      (((physicalSYKThermalDensity J Jhat g β t).matrix)^r).trace = a g t / d g := by
    simpa only [a,d,r,D,z,f,h,Nat.add_assoc] using physical_syk_normalized_cycle_ratio J Jhat g β t (s+1)
  have hc (t : K) : ‖c t‖ ≤ 1 := by
    have hv : 0 ≤ (bV : ℝ) := bV.coe_nonneg
    have he : Real.exp (-(bV : ℝ)*(β^2/4+(t : ℝ)^2)) ≤ 1 := by
      apply Real.exp_le_one_iff.mpr
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hv) (by positivity)
    have hpos : 0 ≤ physicalSYKReplicaGaussianMoment n m J Jhat β t r := by
      unfold physicalSYKReplicaGaussianMoment
      positivity
    rw [show ‖c t‖ = physicalSYKReplicaGaussianMoment n m J Jhat β t r from
      (Complex.norm_real _).trans (Real.norm_of_nonneg hpos)]
    exact pow_le_one₀ (by positivity) he
  have hA (t : K) : A t = c t * Z := by
    simpa only [A,c,Z,z,f,h,r,physicalSYKReplicaGaussianMoment,Complex.ofReal_pow,
      physical_gaussian_forward_cycle] using
      physical_gaussian_slot_cycle (finRotate (s+2)) (physical_fin_rotate_nontrivial s) b1 b2 bV β t
  have hΔ (t : K) : ‖c t-cLimit t‖ ≤ Δ := by
    change ‖Complex.ofReal (physicalSYKReplicaGaussianMoment n m J Jhat β t r) -
        Complex.ofReal (physicalSYKReplicaLimitMoment Jhat β t r)‖ ≤ _
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact physical_syk_gaussian_moment_limit_error hn hm J Jhat β t T (abs_le.mpr t.property) r
  have hd (g : physicalSYKLabels n m → ℝ) : 1 ≤ ‖d g‖ := by
    have hd' := physical_syk_normalized_gibbs_ge_one J Jhat g β
    simp only [d,norm_pow,Complex.norm_real,Real.norm_of_nonneg (zero_le_one.trans hd')]
    exact one_le_pow₀ hd'
  have hz : Continuous z := by unfold z; fun_prop
  have hzT (t : K) : ‖z t‖ ≤ β/2+T := by
    have ht := abs_le.mpr t.property
    have hh := norm_sub_le (Complex.ofReal (-β/2)) (Complex.I*((t : ℝ) : ℂ))
    rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonpos (by linarith : -β/2 ≤ 0)] at hh
    exact hh.trans (by linarith)
  have hco := physical_syk_slot_compact_comparison hn hm f h J Jhat Q hQ hvariance z (star ∘ z)
    hz (continuous_star.comp hz) (β/2+T) (β/2+T) (by positivity) (by positivity) hzT
    (fun t => by simpa only [Function.comp_apply,norm_star] using hzT t)
  have hG : Integrable G μ ∧ (∫ g, G g ∂μ) ≤
      physicalSYKReplicaSeriesPrice (∑ b : physicalSYKLabels n m, physicalSYKVariance J Jhat b)
        (64 / ((2 * min n m : ℕ) : ℝ)) Q ((r : ℝ)*β) := by
    have hG' := physical_syk_slot_compact_comparison (K := Unit) hn hm f h J Jhat Q hQ hvariance
      (fun _ => -(β : ℂ)) (fun _ => 0) continuous_const continuous_const β 0 hβ le_rfl
      (fun _ => by simp [Complex.norm_real, Real.norm_of_nonneg hβ])
      (fun _ => by simp)
    dsimp only at hG'
    simpa only [ciSup_const, add_zero, physical_syk_slot_normalized_gibbs_power,
      physical_gaussian_slot_gibbs, physicalSYKReplicaSeriesPrice,G,Z,d,f,h] using hG'
  have hN : Integrable N μ ∧ (∫ g, N g ∂μ) ≤
      physicalSYKReplicaSeriesPrice (∑ b : physicalSYKLabels n m, physicalSYKVariance J Jhat b)
        (64 / ((2 * min n m : ℕ) : ℝ)) Q ((r : ℝ)*(β+2*T)) := by
    have hS : β/2+T+(β/2+T) = β+2*T := by ring
    simpa only [Function.comp_apply, physicalSYKReplicaSeriesPrice,N,a,A,D,b1,b2,bV,hS] using hco
  have ha : Continuous (fun p : (physicalSYKLabels n m → ℝ) × K => a p.1 p.2) := by
    have ht : Continuous (fun p : (physicalSYKLabels n m → ℝ) × K => (p.1,(z p.2,star (z p.2)))) :=
      continuous_fst.prodMk ((hz.comp continuous_snd).prodMk ((continuous_star.comp hz).comp continuous_snd))
    have hraw := (physical_syk_slot_exponential_continuous (n := n) (m := m) (r := r) f h J Jhat).comp ht
    simpa only [a,Function.comp_apply] using hraw.div_const D
  have hAc : Continuous A := by
    have hcomp := (physical_gaussian_slot_exponential_continuous b1 b2 bV f h).comp
        (hz.prodMk (continuous_star.comp hz))
    simpa only [A,Function.comp_apply] using hcomp
  have hdc : Continuous d := by
    letI : NormedAlgebra ℚ (Matrix (PhysicalSYKBasis n m) (PhysicalSYKBasis n m) ℂ) :=
      NormedAlgebra.restrictScalars ℚ ℂ _
    unfold d physicalSYKNormalizedGibbs physicalThermalAmplitude physicalSYKHamiltonian physicalTFDNormSq
    fun_prop
  have hcc : Continuous cLimit := by unfold cLimit physicalSYKReplicaLimitMoment; fun_prop
  have hEc : Continuous (fun p : (physicalSYKLabels n m → ℝ) × K => ‖a p.1 p.2 / d p.1 - cLimit p.2‖) := by
    apply Continuous.norm
    exact (ha.div (hdc.comp continuous_fst) (fun p => norm_pos_iff.mp (zero_lt_one.trans_le (hd p.1)))).sub
      (hcc.comp continuous_snd)
  have hEmeas : Measurable E := by
    apply LowerSemicontinuous.measurable
    exact lowerSemicontinuous_ciSup
      (fun g => (isCompact_range (hEc.comp (continuous_const.prodMk continuous_id))).bddAbove)
      (fun t => (hEc.comp (continuous_id.prodMk continuous_const)).lowerSemicontinuous)
  have hE (g : physicalSYKLabels n m → ℝ) : E g ≤ N g + G g + Δ := by
    have hbx : BddAbove (Set.range (fun t => ‖a g t-A t‖)) :=
      (isCompact_range (((ha.comp (continuous_const.prodMk continuous_id)).sub hAc).norm)).bddAbove
    apply ciSup_le
    intro t
    calc
      ‖a g t / d g - cLimit t‖ ≤ ‖a g t / d g - c t‖ + ‖c t-cLimit t‖ := by
        rw [show a g t / d g - cLimit t = (a g t / d g - c t)+(c t-cLimit t) by ring]
        exact norm_add_le _ _
      _ ≤ _ := add_le_add
        ((normalized_ratio_error _ _ _ _ _ (hA t) (hd g) (hc t)).trans
          (add_le_add (le_ciSup hbx t) (le_refl _))) (hΔ t)
  have hE0 (g : physicalSYKLabels n m → ℝ) : 0 ≤ E g := Real.iSup_nonneg fun _ => norm_nonneg _
  have hsum : Integrable (fun g => N g + G g + Δ) μ := (hN.1.add hG.1).add (integrable_const Δ)
  have hEi : Integrable E μ :=
    hsum.mono' hEmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun g => by
      rw [Real.norm_of_nonneg (hE0 g)]
      exact hE g)
  let E₀ (g : physicalSYKLabels n m → ℝ) :=
    ⨆ t : K, ‖(((physicalSYKThermalDensity J Jhat g β t).matrix)^r).trace -
      (physicalSYKReplicaLimitMoment Jhat β t r : ℂ)‖
  have heq : E₀ = E := by
    funext g
    unfold E₀ E
    apply iSup_congr
    intro t
    rw [hratio]
  change Integrable E₀ μ ∧ (∫ g, E₀ g ∂μ) ≤ _
  rw [heq]
  refine ⟨hEi, (integral_mono hEi hsum hE).trans ?_⟩
  have hNG : Integrable (fun g => N g + G g) μ := hN.1.add hG.1
  rw [integral_add hNG (integrable_const (μ := μ) Δ), integral_add hN.1 hG.1, integral_const]
  simp only [probReal_univ, one_smul]
  exact add_le_add (add_le_add hN.2 hG.2) (le_refl _)

set_option maxHeartbeats 1300000 in
/-- The manuscript's replica-count envelope on the literal Majorana
source, with a constant depending only on the four physical parameters. -/
theorem physical_syk_manuscript_moment_envelope (J Jhat β T : ℝ) (hβ : 0 ≤ β) (hT : 0 ≤ T) :
    let C₁ := 1+8*(J^2/32+Jhat^2/64)*max 1 (β+2*T)^2
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (n m s : ℕ), 6 ≤ 2 * min n m →
      let r := s+2
      let err (g : physicalSYKLabels n m → ℝ) := ⨆ t : Set.Icc (-T) T,
        ‖(((physicalSYKThermalDensity J Jhat g β t).matrix)^r).trace -
          (physicalSYKReplicaLimitMoment Jhat β t r : ℂ)‖
      Integrable err (physicalSYKDraw n m) ∧ (∫ g, err g ∂physicalSYKDraw n m) ≤
        A*((r : ℝ)+1)^7*Real.exp (C₁*(r : ℝ)^2) / ((2 * min n m : ℕ) : ℝ) := by
  let B := J^2/32+Jhat^2/64
  let L := max 1 (β+2*T)
  let C₁ := 1+8*B*L^2
  let v := max (3*J^2/8) (Jhat^2/16)
  let a := B*L^2/2
  let F := 64*(a^2+a)+Real.sqrt (2*v)*L
  let A₀ := 2*(Jhat^2/64)*(β^2/4+T^2)
  let A := 2*F+A₀
  have hL : 0 ≤ L := zero_le_one.trans (le_max_left _ _)
  have hv : 0 ≤ v := (by positivity : 0 ≤ 3*J^2/8).trans (le_max_left _ _)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hF : 0 ≤ F := by dsimp [F]; positivity
  refine ⟨A, by dsimp [A,A₀]; positivity, ?_⟩
  intro n m s hN
  let N := ((2*min n m : ℕ) : ℝ)
  let R := ((s+2 : ℕ) : ℝ)
  let V := ∑ b : physicalSYKLabels n m, physicalSYKVariance J Jhat b
  let W := (R+1)^7*Real.exp (C₁*R^2)
  have hn : 0 < n := by omega
  have hm : 0 < m := by omega
  have hN1 : 1 ≤ N := by
    dsimp [N]
    exact_mod_cast (show 1 ≤ 2*min n m by omega)
  have hN' : min (2*n) (2*m) = 2*min n m := by omega
  have hV : 0 ≤ V := Finset.sum_nonneg fun b _ => (physicalSYKNonnegativeVariance J Jhat b).coe_nonneg
  have hVB : V ≤ B := physical_syk_total_variance hn hm J Jhat
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hVmax (i : physicalSYKLabels n m) : physicalSYKVariance J Jhat i ≤ v/N^4 := by
    simpa only [v,N,hN'] using physical_syk_max_word_variance hn hm J Jhat i
  have hThermal := physical_syk_compact_thermal_moment_comparison hn hm J Jhat (v/N^4)
    (by positivity) hVmax β T hβ hT s
  refine ⟨hThermal.1, hThermal.2.trans ?_⟩
  change physicalSYKReplicaSeriesPrice V (64/N) (v/N^4) (R*(β+2*T)) +
    physicalSYKReplicaSeriesPrice V (64/N) (v/N^4) (R*β) +
    2*R*(Jhat^2/64)*(β^2/4+T^2)/N ≤ (A*(R+1)^7)*Real.exp (C₁*R^2)/N
  rw [mul_assoc A, show 2*R*(Jhat^2/64)*(β^2/4+T^2)/N = R*A₀/N by dsimp [A₀]; ring]
  have hS (h : ℝ) (hh : 0 ≤ h) (hle : h ≤ L) :
      physicalSYKReplicaSeriesPrice V (64/N) (v/N^4) (R*h) ≤ F*W/N := by
    have h := physical_replica_series_price_envelope hV hVB hL (mul_nonneg hR hh)
      (mul_le_mul_of_nonneg_left hle hR) hv hN1 hR
    exact h.trans_eq (by dsimp only [F,W,C₁,a]; ring)
  have hR' : R ≤ W := by
    have hi : 1 ≤ R+1 := by linarith
    have hr : R ≤ (R+1)^7 := by
      calc
        _ ≤ R+1 := by linarith
        _ = (R+1)^1 := by rw [pow_one]
        _ ≤ _ := pow_le_pow_right₀ hi (by decide : 1 ≤ 7)
    exact hr.trans (le_mul_of_one_le_right (by positivity)
      (Real.one_le_exp_iff.mpr (by dsimp [C₁]; positivity)))
  have h₀ : R*A₀/N ≤ A₀*W/N := by
    rw [mul_comm R]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hR' (by dsimp [A₀]; positivity))
      (zero_le_one.trans hN1)
  have h₁ := hS (β+2*T) (by positivity) (le_max_right _ _)
  have h₂ := hS β hβ ((by linarith : β ≤ β+2*T).trans (le_max_right _ _))
  exact (add_le_add (add_le_add h₁ h₂) h₀).trans_eq (by dsimp only [A]; ring)

def physicalSYKCompactMomentError {n m : ℕ} (J Jhat β T : ℝ) (r : ℕ)
    (g : physicalSYKLabels n m → ℝ) : ℝ :=
  ⨆ t : Set.Icc (-T) T, ‖(((physicalSYKThermalDensity J Jhat g β t).matrix)^r).trace -
    (physicalSYKReplicaLimitMoment Jhat β t r : ℂ)‖

theorem physical_syk_compact_moment_convergence (J Jhat β T : ℝ) (hβ : 0 ≤ β) (hT : 0 ≤ T)
    (n m : ℕ → ℕ) (hN : Tendsto (fun j => 2 * min (n j) (m j)) atTop atTop) (s : ℕ) :
    let F (j : ℕ) := physicalSYKCompactMomentError (n := n j) (m := m j) J Jhat β T (s+2)
    Tendsto (fun j => ∫ g, F j g ∂physicalSYKDraw (n j) (m j)) atTop (𝓝 0) ∧
      ∀ ε : ℝ, 0 < ε → Tendsto (fun j =>
        physicalSYKDraw (n j) (m j) {g | ε ≤ F j g}) atTop (𝓝 0) := by
  let F (j : ℕ) := physicalSYKCompactMomentError (n := n j) (m := m j) J Jhat β T (s+2)
  let C₁ := 1+8*(J^2/32+Jhat^2/64)*max 1 (β+2*T)^2
  obtain ⟨A,hA,hEnvelope⟩ := physical_syk_manuscript_moment_envelope J Jhat β T hβ hT
  let B := A*((s+2 : ℕ)+1 : ℝ)^7*Real.exp (C₁*((s+2 : ℕ) : ℝ)^2)
  let N (j : ℕ) := 2*min (n j) (m j)
  have hnonneg (j : ℕ) (g : physicalSYKLabels (n j) (m j) → ℝ) : 0 ≤ F j g :=
    Real.iSup_nonneg fun _ => norm_nonneg _
  have hbound : ∀ᶠ j in atTop, Integrable (F j) (physicalSYKDraw (n j) (m j)) ∧
      (∫ g, F j g ∂physicalSYKDraw (n j) (m j)) ≤ B / (N j : ℝ) := by
    filter_upwards [hN.eventually (eventually_ge_atTop (6 : ℕ))] with j hj
    exact hEnvelope (n j) (m j) s hj
  have hlim : Tendsto (fun j => B / (N j : ℝ)) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat B).comp hN
  refine ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun j => integral_nonneg (hnonneg j)) (hbound.mono fun _ h => h.2), ?_⟩
  intro ε hε
  have hlimε : Tendsto (fun j => ENNReal.ofReal ((B/(N j : ℝ))/ε)) atTop (𝓝 0) := by
    simpa only [zero_div,ENNReal.ofReal_zero] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hlim.div_const ε)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlimε
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [hbound] with j hj
  let μ := physicalSYKDraw (n j) (m j)
  have hset : {g | ε ≤ F j g} = {g | ENNReal.ofReal ε ≤ ENNReal.ofReal (F j g)} := by
    ext g
    exact (ENNReal.ofReal_le_ofReal_iff (hnonneg j g)).symm
  change μ {g | ε ≤ F j g} ≤ _
  rw [hset]
  have hm := meas_ge_le_lintegral_div (μ := μ) hj.1.aemeasurable.ennreal_ofReal
    (ε := ENNReal.ofReal ε) (by simpa using hε) ENNReal.ofReal_ne_top
  rw [← ofReal_integral_eq_lintegral_ofReal hj.1 (Eventually.of_forall (hnonneg j)),
    ← ENNReal.ofReal_div_of_pos hε] at hm
  exact hm.trans (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hj.2 hε.le))

#print axioms physical_syk_compact_thermal_moment_comparison
#print axioms physical_syk_gaussian_moment_limit_error
#print axioms physical_syk_manuscript_moment_envelope
#print axioms physical_syk_compact_moment_convergence

end SixBirdsBH.Replica
