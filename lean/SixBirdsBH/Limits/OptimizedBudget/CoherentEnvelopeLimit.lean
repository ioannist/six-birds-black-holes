import SixBirdsBH.Limits.OptimizedBudget.MeanGrowth
import SixBirdsBH.Limits.OptimizedBudget.CoherentVarianceAlgebra

/-! Finite-to-limit scalar return for the EXACT CoherentTypeReturn envelope.
Explicit target and marginal logarithmic rates are intermediate inputs earned
by the actual type construction. No envelope, variance or probability limit
is a premise. Eventual positivity is enough; early empty targets are harmless. -/
noncomputable section
open scoped Topology
open Filter
namespace SixBirdsBH.Limits.OptimizedBudget.CoherentEnvelopeLimit
open CoherentVarianceAlgebra

/-- Literal scalar version of CoherentTypeReturn.envelope. -/
def scalarEnvelope (N z : ℕ) (M P0 P1 P2 : ℝ) : ℝ :=
  let q : ℝ := 4^N
  let R : ℝ := 2^z
  antiSize q/(R^2*M)+antiSize q*(R-1)/(R^2*(q/4-1))*(1/P0+1/P1+1/P2)+
    (orbitFactor q-1)+orbitFactor q*(3*Real.sqrt q*(1/P0+1/P1+1/P2)+6*q/M)

private theorem eventual_positive_decay (N : ℕ→ℕ) (u : ℕ→ℝ) (L : ℝ)
    (hN : Tendsto N atTop atTop) (hu : ∀ᶠ j in atTop,0<u j)
    (hr : Tendsto (fun j=>Real.log (u j)/(N j : ℝ)) atTop (𝓝 L)) (hL : L<0) :
    Tendsto u atTop (𝓝 0) := by
  let v : ℕ→ℝ := fun j=>if 0<u j then u j else 1
  have hv : ∀j,0<v j := by
    intro j
    by_cases hj : 0<u j <;> simp [v,hj]
  have he : v =ᶠ[atTop] u := by
    filter_upwards [hu] with j hj
    simp [v,hj]
  have hr' : Tendsto (fun j=>Real.log (v j)/(N j : ℝ)) atTop (𝓝 L) :=
    hr.congr' (he.mono (fun j hj=>by dsimp only; rw [hj]))
  exact (mean_zero_of_negative_log_rate N v L hN hv hr' hL).congr' he

/-- One local exponential-ratio calculation is reused for the four actual
terms. It is earned from the two explicit input logarithmic rates. -/
private theorem power_ratio_zero (N z : ℕ→ℕ) (U : ℕ→ℝ) (a b zeta L : ℝ)
    (hN : Tendsto N atTop atTop) (ha : 0<a) (hb : 0<b)
    (hU : ∀ᶠ j in atTop,0<U j)
    (hz : Tendsto (fun j=>(z j : ℝ)/(N j : ℝ)) atTop (𝓝 zeta))
    (hlogU : Tendsto (fun j=>Real.log (U j)/(N j : ℝ)) atTop (𝓝 L))
    (hgap : Real.log a-zeta*Real.log b-L<0) :
    Tendsto (fun j=>a^(N j)/(b^(z j)*U j)) atTop (𝓝 0) := by
  have hp : ∀ᶠ j in atTop,0<a^(N j)/(b^(z j)*U j) := by
    filter_upwards [hU] with j hj
    exact div_pos (pow_pos ha _) (mul_pos (pow_pos hb _) hj)
  have hr := ((tendsto_const_nhds : Tendsto (fun _ : ℕ=>Real.log a) atTop (𝓝 (Real.log a))).sub
    (hz.mul_const (Real.log b))).sub hlogU
  have hr' : Tendsto (fun j=>Real.log (a^(N j)/(b^(z j)*U j))/(N j : ℝ)) atTop
      (𝓝 (Real.log a-zeta*Real.log b-L)) := by
    apply hr.congr'
    filter_upwards [hN.eventually_ge_atTop 1,hU] with j hj hUj
    have hn : (N j : ℝ)≠0 := by exact_mod_cast (show N j≠0 by omega)
    rw [Real.log_div (ne_of_gt (pow_pos ha _))
      (ne_of_gt (mul_pos (pow_pos hb _) hUj)),
      Real.log_mul (ne_of_gt (pow_pos hb _)) (ne_of_gt hUj),Real.log_pow,Real.log_pow]
    field_simp [hn]
    <;> ring
  exact eventual_positive_decay N _ _ hN hp hr' hgap

private def normalizedOrbit (iq : ℝ) : ℝ := (1-iq)/((1-4*iq)*(1-16*iq))

private def factoredEnvelope (q R M P0 P1 P2 : ℝ) : ℝ :=
  ((1-1/q)/2)*(q^2/(R^2*M))+
    (2*(1-1/q)/(1-4/q))*(1-1/R)*(q/(R*P0)+q/(R*P1)+q/(R*P2))+
    (normalizedOrbit (1/q)-1)+
    normalizedOrbit (1/q)*(3*(Real.sqrt q/P0+Real.sqrt q/P1+Real.sqrt q/P2)+6*q/M)

private theorem exact_factorization (N z : ℕ) (M P0 P1 P2 : ℝ)
    (hq : 16<(4 : ℝ)^N) (hM : 0<M) (hP0 : 0<P0) (hP1 : 0<P1) (hP2 : 0<P2) :
    factoredEnvelope ((4 : ℝ)^N) ((2 : ℝ)^z) M P0 P1 P2=scalarEnvelope N z M P0 P1 P2 := by
  have hq0 : (4 : ℝ)^N≠0 := ne_of_gt (pow_pos (by norm_num) _)
  have hq4 : (4 : ℝ)^N-4≠0 := ne_of_gt (by linarith : 0<(4 : ℝ)^N-4)
  have hq16 : (4 : ℝ)^N-16≠0 := ne_of_gt (by linarith : 0<(4 : ℝ)^N-16)
  have hd : (4 : ℝ)^N/4-1≠0 := ne_of_gt (by linarith : 0<(4 : ℝ)^N/4-1)
  have hR : (2 : ℝ)^z≠0 := ne_of_gt (pow_pos (by norm_num) _)
  have hd4 : 1-4/(4 : ℝ)^N≠0 := by
    intro he
    apply hq4
    have hh := (div_eq_one_iff_eq hq0).mp (by linarith : 4/(4 : ℝ)^N=1)
    linarith
  have hd16 : 1-16/(4 : ℝ)^N≠0 := by
    intro he
    apply hq16
    have hh := (div_eq_one_iff_eq hq0).mp (by linarith : 16/(4 : ℝ)^N=1)
    linarith
  unfold factoredEnvelope scalarEnvelope normalizedOrbit antiSize orbitFactor
  field_simp [hq0,hq4,hq16,hd,hR,hd4,hd16,ne_of_gt hM,ne_of_gt hP0,ne_of_gt hP1,ne_of_gt hP2]
  <;> ring

private theorem square_four_power (n : ℕ) : ((4 : ℝ)^n)^2=(16 : ℝ)^n := by
  rw [pow_two,←mul_pow]
  norm_num

private theorem square_two_power (n : ℕ) : ((2 : ℝ)^n)^2=(4 : ℝ)^n := by
  rw [pow_two,←mul_pow]
  norm_num

private theorem sqrt_four_power (n : ℕ) : Real.sqrt ((4 : ℝ)^n)=(2 : ℝ)^n := by
  rw [←square_two_power n,Real.sqrt_sq_eq_abs,abs_of_pos (pow_pos (by norm_num : (0 : ℝ)<2) n)]

/-- Directly consumes the target/projection log rates. The same LP is allowed
for all three actual projections; no equality of their finite counts is needed.
The two strict gaps pay all four exponential ratios in the exact envelope. -/
theorem scalar_envelope_limit (N z : ℕ→ℕ) (M : ℕ→ℝ) (P : Fin 3→ℕ→ℝ)
    (kappa LJ LP : ℝ) (hN : Tendsto N atTop atTop)
    (hz : Tendsto (fun j=>(z j : ℝ)/(N j : ℝ)) atTop (𝓝 (1-kappa)))
    (hk0 : 0≤kappa) (hk1 : kappa<1)
    (hpos : ∀ᶠ j in atTop,0<M j ∧ ∀i,0<P i j)
    (hM : Tendsto (fun j=>Real.log (M j)/(N j : ℝ)) atTop (𝓝 LJ))
    (hP : ∀i,Tendsto (fun j=>Real.log (P i j)/(N j : ℝ)) atTop (𝓝 LP))
    (hJ : 2*(1+kappa)*Real.log 2<LJ) (hL : (1+kappa)*Real.log 2<LP) :
    Tendsto (fun j=>scalarEnvelope (N j) (z j) (M j) (P 0 j) (P 1 j) (P 2 j))
      atTop (𝓝 0) := by
  have hlog2 : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hlog4 : Real.log 4=2*Real.log 2 := by
    rw [show (4 : ℝ)=(2 : ℝ)^2 by norm_num,Real.log_pow]
    norm_num
  have hlog16 : Real.log 16=4*Real.log 2 := by
    rw [show (16 : ℝ)=(2 : ℝ)^4 by norm_num,Real.log_pow]
    norm_num
  have hkp : 0≤kappa*Real.log 2 := mul_nonneg hk0 hlog2.le
  have hmpos := hpos.mono (fun j hj=>hj.1)
  have hppos (i : Fin 3) := hpos.mono (fun j hj=>hj.2 i)
  have ha := power_ratio_zero N z M 16 4 (1-kappa) LJ hN (by norm_num) (by norm_num)
    hmpos hz hM (by rw [hlog16,hlog4]; nlinarith)
  have hb (i : Fin 3) := power_ratio_zero N z (P i) 4 2 (1-kappa) LP hN
    (by norm_num) (by norm_num) (hppos i) hz (hP i) (by rw [hlog4]; nlinarith)
  have hc (i : Fin 3) := power_ratio_zero N z (P i) 2 1 (1-kappa) LP hN
    (by norm_num) (by norm_num) (hppos i) hz (hP i) (by simp only [Real.log_one,mul_zero,sub_zero]; nlinarith)
  have hd := power_ratio_zero N z M 4 1 (1-kappa) LJ hN (by norm_num) (by norm_num)
    hmpos hz hM (by simp only [Real.log_one,mul_zero,sub_zero]; rw [hlog4]; nlinarith)
  have hr := power_ratio_zero N z (fun _=>1) 1 2 (1-kappa) 0 hN (by norm_num) (by norm_num)
    (by filter_upwards [] with j; norm_num) hz
    (by simpa only [Real.log_one,zero_div] using (tendsto_const_nhds : Tendsto (fun _ : ℕ=>(0 : ℝ)) atTop (𝓝 0)))
    (by simp only [Real.log_one,zero_sub,sub_zero]; nlinarith)
  simp only [one_pow,mul_one] at hr
  simp only [one_pow,one_mul] at hc hd
  have hA : Tendsto (fun j=>((4 : ℝ)^(N j))^2/(((2 : ℝ)^(z j))^2*M j)) atTop (𝓝 0) := by
    simpa only [square_four_power,square_two_power] using ha
  have hB : Tendsto (fun j=>(4 : ℝ)^(N j)/((2 : ℝ)^(z j)*P 0 j)+
      (4 : ℝ)^(N j)/((2 : ℝ)^(z j)*P 1 j)+
      (4 : ℝ)^(N j)/((2 : ℝ)^(z j)*P 2 j)) atTop (𝓝 0) := by
    simpa only [add_zero] using ((hb 0).add (hb 1)).add (hb 2)
  have hC : Tendsto (fun j=>Real.sqrt ((4 : ℝ)^(N j))/P 0 j+
      Real.sqrt ((4 : ℝ)^(N j))/P 1 j+Real.sqrt ((4 : ℝ)^(N j))/P 2 j) atTop (𝓝 0) := by
    simpa only [sqrt_four_power,add_zero] using ((hc 0).add (hc 1)).add (hc 2)
  have hq : Tendsto (fun j=>(4 : ℝ)^(N j)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ)<4)).comp hN
  have hiq : Tendsto (fun j=>1/(4 : ℝ)^(N j)) atTop (𝓝 0) := by
    simpa only [one_div] using tendsto_inv_atTop_zero.comp hq
  have h1 : Tendsto (fun _ : ℕ=>(1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have hcoefA : Tendsto (fun j=>(1-1/(4 : ℝ)^(N j))/2) atTop (𝓝 (1/2 : ℝ)) := by
    simpa only [sub_zero] using (h1.sub hiq).div_const 2
  have hcoefB : Tendsto (fun j=>2*(1-1/(4 : ℝ)^(N j))/(1-4/(4 : ℝ)^(N j)))
      atTop (𝓝 (2 : ℝ)) := by
    have hh := ((h1.sub hiq).const_mul 2).div
      (h1.sub (hiq.const_mul 4)) (by norm_num : (1 : ℝ)-4*0≠0)
    simpa only [Pi.mul_apply,Pi.div_apply,Pi.inv_apply,sub_zero,mul_zero,zero_mul,
      one_mul,mul_one,div_one,div_eq_mul_inv,inv_one,mul_comm] using hh
  have hcoefR : Tendsto (fun j=>1-1/(2 : ℝ)^(z j)) atTop (𝓝 (1 : ℝ)) := by
    simpa only [sub_zero] using h1.sub hr
  have hK : Tendsto (fun j=>normalizedOrbit (1/(4 : ℝ)^(N j))) atTop (𝓝 (1 : ℝ)) := by
    have hh := (h1.sub hiq).div
      ((h1.sub (hiq.const_mul 4)).mul
        (h1.sub (hiq.const_mul 16))) (by norm_num : ((1 : ℝ)-4*0)*(1-16*0)≠0)
    simpa only [Pi.mul_apply,Pi.div_apply,Pi.inv_apply,normalizedOrbit,sub_zero,mul_zero,
      zero_mul,one_mul,mul_one,div_one,mul_comm] using hh
  have hf : Tendsto (fun j=>factoredEnvelope ((4 : ℝ)^(N j)) ((2 : ℝ)^(z j))
      (M j) (P 0 j) (P 1 j) (P 2 j)) atTop (𝓝 0) := by
    have hh := (((hcoefA.mul hA).add ((hcoefB.mul hcoefR).mul hB)).add
      (hK.sub h1)).add (hK.mul ((hC.const_mul 3).add (hd.const_mul 6)))
    simpa only [factoredEnvelope,mul_zero,zero_mul,add_zero,sub_self,mul_comm,mul_assoc,div_eq_mul_inv] using hh
  apply hf.congr'
  filter_upwards [hq.eventually_gt_atTop 16,hpos] with j hj hpj
  exact exact_factorization (N j) (z j) (M j) (P 0 j) (P 1 j) (P 2 j)
    hj hpj.1 (hpj.2 0) (hpj.2 1) (hpj.2 2)

end SixBirdsBH.Limits.OptimizedBudget.CoherentEnvelopeLimit
