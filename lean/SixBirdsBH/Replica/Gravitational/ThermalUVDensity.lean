import SixBirdsBH.Replica.Gravitational.ThermalUVModes
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.ThermalUV
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology BigOperators
set_option maxHeartbeats 560000
variable {l a C β lo hi Φ M K L q g Ω T F S : ℝ} {D : ℕ}
variable {u v t r x y z δ ε b : ℝ} {n m k : ℕ}


theorem slope (u : ℝ) :
    Tendsto (fun lam => 2*Real.sin (lam*u)/(1-canonicalHeatQ lam))
      (𝓝[>] (0 : ℝ)) (𝓝 (2*u)) := by
  have hderiv : HasDerivAt (fun t : ℝ => 1-Real.exp (-t)) 1 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).neg).exp.const_sub 1)
  have hden : Tendsto (fun lam : ℝ => lam⁻¹*(1-canonicalHeatQ lam)) (𝓝[>] 0) (𝓝 1) := by
    simpa only [zero_add,neg_zero,Real.exp_zero,sub_self,sub_zero,smul_eq_mul,canonicalHeatQ] using
      hderiv.tendsto_slope_zero_right
  have h := ((canonical_sin_slope_tendsto u).const_mul 2).div hden one_ne_zero
  rw [div_one] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with lam hlam
  have hn : lam ≠ 0 := (show 0 < lam from hlam).ne'
  change (2*(lam⁻¹*Real.sin (lam*u)))/(lam⁻¹*(1-canonicalHeatQ lam)) = _
  rw [mul_left_comm, mul_div_mul_left _ _ (inv_ne_zero hn)]

theorem reassemble (hu : 0 < u) :
    canonicalEdgeDensity u = (2*u)^2 / (2*Real.pi*gamma (2*u)) := by
  have hp : 0 < gamma (2*u) := Real.exp_pos _
  exact tendsto_nhds_unique (canonical_q_edge_density_tendsto u hu)
    (((slope u).pow 2).div ((gamma_lim (2*u)).const_mul (2*Real.pi)) (by positivity))

theorem numerator (hl : 0 < l) (hL : l ≤ 1) (hu : 0 ≤ u) :
    |2*Real.sin (l*u)/(1-canonicalHeatQ l)| ≤ Real.exp 1*(2*u) := by
  have ht : 0 < 1-canonicalHeatQ l :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hl))
  have he : l ≤ Real.exp 1*(1-canonicalHeatQ l) := by
    refine le_trans (b:=Real.exp l*(1-canonicalHeatQ l)) ?_
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hL) ht.le)
    rw [canonicalHeatQ,mul_sub,mul_one,←Real.exp_add,add_neg_cancel,Real.exp_zero]
    linarith [Real.add_one_le_exp l]
  rw [abs_div,abs_of_pos ht,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),div_le_iff₀ ht]
  have hs : |Real.sin (l*u)| ≤ l*u :=
    Real.abs_sin_le_abs.trans_eq (abs_of_nonneg (by positivity))
  linarith [mul_le_mul_of_nonneg_right he hu]

theorem density_le (hl : 0 < l) (hL : l ≤ 1) (hu : 0 < u) :
    canonicalQEdgeDensity l u ≤ Real.exp 2 * canonicalEdgeDensity u := by
  have hg : 0 < gamma (2*u) := Real.exp_pos _
  rw [canonicalQEdgeDensity,reassemble hu]
  have hn := sq_le_sq.mpr ((numerator hl hL hu.le).trans (le_abs_self _))
  refine (div_le_div₀ (sq_nonneg _) hn (by positivity : 0 < 2*Real.pi*gamma (2*u))
    (mul_le_mul_of_nonneg_left (gamma_lower hl (2*u)) (by positivity))).trans_eq ?_
  rw [mul_pow,sq (Real.exp 1),←Real.exp_add,one_add_one_eq_two,mul_div_assoc]

theorem density_nn (l u : ℝ) : 0 ≤ canonicalQEdgeDensity l u := by
  unfold canonicalQEdgeDensity canonicalQGammaModSq
  positivity

theorem energy_lower (hl : 0 < l) (hΦ : 0 < Φ) (hu : 0 ≤ u) (hπ : l*u ≤ Real.pi) :
    u^2/(Real.pi^2*Φ) ≤ canonicalQEdgeEnergy l Φ u := by
  have h := Real.cos_le_one_sub_mul_cos_sq (show |l*u| ≤ Real.pi by
    rwa [abs_of_nonneg (by positivity)])
  have he : 2 / Real.pi^2 * (l*u)^2 ≤ 1 - Real.cos (l*u) := by linarith
  unfold canonicalQEdgeEnergy
  refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right he (by positivity : 0 ≤ 2*Φ*l^2))
  field_simp

#print axioms slope
#print axioms reassemble
#print axioms numerator
#print axioms density_le
#print axioms density_nn
#print axioms energy_lower
end SixBirdsBH.Replica.Gravitational.ThermalUV
