import SixBirdsBH.Replica.SpectralMass
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Asymptotic costs of the manuscript's specified replica cutoff. -/
noncomputable section
open Filter
open scoped Topology

namespace SixBirdsBH.Replica

def spectralReplicaHeadThreshold (N : ℕ) (C : ℝ) : ℝ :=
  Real.log (spectralReplicaHead N C : ℝ) / (spectralReplicaHead N C : ℝ)

def spectralReplicaHeadPrice (N : ℕ) (C : ℝ) : ℝ :=
  let K := spectralReplicaHead N C
  2^K*((K : ℝ)+2)^7*Real.exp (C*((K : ℝ)+1)^2) / (N : ℝ)

private theorem spectral_log_nat_atTop : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private theorem spectral_replica_real_head_atTop (C : ℝ) (hC : 0 < C) :
    Tendsto (fun N : ℕ => Real.sqrt (Real.log (N : ℝ)/(16*C))) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp ((tendsto_div_const_atTop_of_pos (by positivity : 0 < 16*C)).2
    spectral_log_nat_atTop)

theorem spectral_replica_head_atTop (C : ℝ) (hC : 0 < C) :
    Tendsto (fun N : ℕ => spectralReplicaHead N C) atTop atTop :=
  tendsto_nat_floor_atTop.comp (spectral_replica_real_head_atTop C hC)

theorem spectral_replica_head_price_tendsto_zero (C : ℝ) (hC : 0 < C) :
    Tendsto (fun N : ℕ => spectralReplicaHeadPrice N C) atTop (𝓝 0) := by
  let b := Real.log 2 + 7
  let L (N : ℕ) := Real.log (N : ℝ)
  let X (N : ℕ) := Real.sqrt (L N/(16*C))
  let K (N : ℕ) := spectralReplicaHead N C
  have hb : 0 ≤ b := by dsimp [b]; linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]
  have hX : Tendsto X atTop atTop := spectral_replica_real_head_atTop C hC
  have hK : Tendsto K atTop atTop := spectral_replica_head_atTop C hC
  have hExp : Tendsto (fun N : ℕ => Real.exp (-L N/2)) atTop (𝓝 0) := by
    have harg : Tendsto (fun N : ℕ => -(1/2 : ℝ)*L N) atTop atBot :=
      spectral_log_nat_atTop.const_mul_atTop_of_neg (by norm_num)
    have h := Real.tendsto_exp_atBot.comp harg
    convert h using 1
    funext N
    exact congrArg Real.exp (by ring)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hExp
    (Eventually.of_forall fun N => by unfold spectralReplicaHeadPrice; positivity) ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ), hK.eventually (eventually_ge_atTop (3 : ℕ)),
    hX.eventually (eventually_ge_atTop (b/(2*C)))] with N hN hK' hX'
  have hN0 : (0 : ℝ) < N := by exact_mod_cast zero_lt_one.trans_le hN
  have hK3 : (3 : ℝ) ≤ K N := by exact_mod_cast hK'
  have hLn : 0 ≤ L N := Real.log_nonneg (by exact_mod_cast hN)
  have hcap : (K N : ℝ) ≤ X N := Nat.floor_le (Real.sqrt_nonneg _)
  have hX0 : 0 ≤ X N := Real.sqrt_nonneg _
  have hsq : (X N)^2 = L N/(16*C) := Real.sq_sqrt (div_nonneg hLn (by positivity))
  have hL : L N = 16*C*(X N)^2 := by
    rw [hsq]
    field_simp [hC.ne']
  have hc : b ≤ 2*C*X N := (div_le_iff₀ (by positivity : 0 < 2*C)).1 hX' |>.trans_eq (by ring)
  have hsmall : b*((K N : ℝ)+2) ≤ L N/4 := by
    refine (mul_le_mul_of_nonneg_left (by linarith : (K N : ℝ)+2 ≤ 2*X N) hb).trans ?_
    rw [hL]
    nlinarith [mul_le_mul_of_nonneg_right hc (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hX0)]
  have hcut := (spectral_replica_head_cost N C hN hC hK').2.2.1
  change C*((K N : ℝ)+1)^2 ≤ L N/4 at hcut
  let Q := (2 : ℝ)^(K N)*((K N : ℝ)+2)^7
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have hlogQ : Real.log Q ≤ L N/4 := by
    unfold Q
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    refine (show (K N : ℝ)*Real.log 2 + 7*Real.log ((K N : ℝ)+2) ≤ b*((K N : ℝ)+2) from ?_).trans hsmall
    have hlogK := Real.log_le_sub_one_of_pos (show 0 < (K N : ℝ)+2 by positivity)
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    dsimp [b]
    nlinarith
  change Q*Real.exp (C*((K N : ℝ)+1)^2)/(N : ℝ) ≤ Real.exp (-L N/2)
  have hprod : Q*Real.exp (C*((K N : ℝ)+1)^2) ≤ Real.exp (L N/2) := by
    rw [← Real.exp_log hQ, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  refine (div_le_div_of_nonneg_right hprod hN0.le).trans_eq ?_
  calc
    _ = Real.exp (L N/2)/Real.exp (L N) := by rw [Real.exp_log hN0]
    _ = _ := by rw [← Real.exp_sub]; congr 1; ring

theorem spectral_replica_head_log_scale (C : ℝ) (hC : 0 < C) :
    Tendsto (fun N : ℕ => Real.log (1/spectralReplicaHeadThreshold N C) /
      Real.log (Real.log (N : ℝ))) atTop (𝓝 (1/2)) := by
  let L (N : ℕ) := Real.log (N : ℝ)
  let L₂ (N : ℕ) := Real.log (L N)
  let X (N : ℕ) := Real.sqrt (L N/(16*C))
  let K (N : ℕ) := spectralReplicaHead N C
  let D := Real.log (16*C)/2
  have hL₂ : Tendsto L₂ atTop atTop := Real.tendsto_log_atTop.comp spectral_log_nat_atTop
  have hK : Tendsto K atTop atTop := spectral_replica_head_atTop C hC
  have hLogK : Tendsto (fun N => Real.log (K N : ℝ)) atTop atTop :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).comp hK
  have hD (c : ℝ) : Tendsto (fun N => 1/2-c/L₂ N) atTop (𝓝 (1/2)) := by
    simpa only [sub_zero] using (hL₂.const_div_atTop c).const_sub (1/2)
  have hRatio : Tendsto (fun N => Real.log (K N : ℝ)/L₂ N) atTop (𝓝 (1/2)) := by
    have hlogBound : ∀ᶠ N in atTop,
        1/2-(D+Real.log 2)/L₂ N ≤ Real.log (K N : ℝ)/L₂ N ∧
          Real.log (K N : ℝ)/L₂ N ≤ 1/2-D/L₂ N := by
      filter_upwards [hK.eventually (eventually_ge_atTop (3 : ℕ)),
        spectral_log_nat_atTop.eventually (eventually_gt_atTop (0 : ℝ)),
        hL₂.eventually (eventually_gt_atTop (0 : ℝ))]
        with N hK' hL hL₂'
      have hK3 : (3 : ℝ) ≤ K N := by exact_mod_cast hK'
      have hK0 : (0 : ℝ) < K N := by linarith
      have hX0 : 0 < X N := Real.sqrt_pos.2 (div_pos hL (by positivity))
      have hcap : (K N : ℝ) ≤ X N := Nat.floor_le hX0.le
      have hfloor : X N < (K N : ℝ)+1 := Nat.lt_floor_add_one _
      have hbelow : X N/2 ≤ (K N : ℝ) := by linarith
      have hlogX : Real.log (X N) = L₂ N/2-D := by
        unfold X D L₂
        rw [Real.log_sqrt (by positivity), Real.log_div hL.ne' (by positivity : 16*C ≠ 0)]
        ring
      have hlow := Real.log_le_log (by positivity : 0 < X N/2) hbelow
      rw [Real.log_div hX0.ne' (by norm_num : (2 : ℝ) ≠ 0), hlogX] at hlow
      have hupp := Real.log_le_log hK0 hcap
      rw [hlogX] at hupp
      constructor
      · rw [show 1/2-(D+Real.log 2)/L₂ N = (L₂ N/2-D-Real.log 2)/L₂ N by
          field_simp [hL₂'.ne']
          ring]
        exact div_le_div_of_nonneg_right hlow hL₂'.le
      · rw [show 1/2-D/L₂ N = (L₂ N/2-D)/L₂ N by field_simp [hL₂'.ne']]
        exact div_le_div_of_nonneg_right hupp hL₂'.le
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (hD (D+Real.log 2)) (hD D)
      (hlogBound.mono fun _ h => h.1) (hlogBound.mono fun _ h => h.2)
  have hsmall : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 (by norm_num)
  have hsmallK := hsmall.comp hLogK
  have hloglog : Tendsto (fun N => Real.log (Real.log (K N : ℝ))/L₂ N) atTop (𝓝 0) := by
    have h := hsmallK.mul hRatio
    rw [zero_mul] at h
    refine h.congr' ?_
    filter_upwards [hLogK.eventually (eventually_gt_atTop (0 : ℝ))] with N hN
    change (Real.log (Real.log (K N : ℝ))/Real.log (K N : ℝ)) *
        (Real.log (K N : ℝ)/L₂ N) = _
    rw [← mul_div_assoc, div_mul_cancel₀ _ hN.ne']
  have h := hRatio.sub hloglog
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [hK.eventually (eventually_ge_atTop (3 : ℕ))] with N hN
  have hK3 : (3 : ℝ) ≤ K N := by exact_mod_cast hN
  have hK0 : 0 < (K N : ℝ) := by linarith
  have hLogK0 : 0 < Real.log (K N : ℝ) := Real.log_pos (by linarith)
  change Real.log (K N : ℝ)/L₂ N - Real.log (Real.log (K N : ℝ))/L₂ N =
    Real.log (1/(Real.log (K N : ℝ)/(K N : ℝ)))/L₂ N
  rw [one_div,Real.log_inv,Real.log_div hLogK0.ne' hK0.ne']
  ring

#print axioms spectral_replica_head_atTop
#print axioms spectral_replica_head_price_tendsto_zero
#print axioms spectral_replica_head_log_scale

end SixBirdsBH.Replica
