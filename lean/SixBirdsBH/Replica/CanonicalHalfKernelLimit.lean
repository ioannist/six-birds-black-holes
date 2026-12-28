import SixBirdsBH.Replica.CanonicalQGammaModulus
import SixBirdsBH.Replica.CanonicalHalfHeatCollision

/-! The exact local limits of the scalar kernel factors at the
canonical edge, in the original energy and trace units. -/
noncomputable section
open Filter Set
open scoped Topology

namespace SixBirdsBH.Replica

/-- The probability density after factoring out the one-bank edge
conversion. The imaginary-axis Gamma is shifted through its
one-step recurrence before taking the modulus. -/
def canonicalQEdgeDensity (lam u : ℝ) : ℝ :=
  (2*Real.sin (lam*u)/(1-canonicalHeatQ lam))^2 /
    (2*Real.pi*canonicalQGammaModSq lam 1 (2*u))

def canonicalQHalfKernel (lam u v : ℝ) : ℝ :=
  canonicalQGammaModSq lam (1/2) (u+v)*canonicalQGammaModSq lam (1/2) (u-v)

def canonicalQEdgeEnergy (lam Φ u : ℝ) : ℝ :=
  (1-Real.cos (lam*u))/(2*Φ*lam^2)

/-- The literal q-Hermite probability density in the scaled edge
coordinate. Each complex factor is paired with its conjugate. -/
def canonicalQEdgeProbabilityDensity (lam u : ℝ) : ℝ :=
  lam*canonicalHeatPochhammer lam/(2*Real.pi) *
    ∏' n : ℕ, canonicalQFactorModSq lam 0 (2*u) n

/-- The literal half-dimension q-Mehler factor at the scaled angles. -/
def canonicalQHalfMehler (lam u v : ℝ) : ℝ :=
  canonicalHeatPochhammer lam /
    ((∏' n : ℕ, canonicalQFactorModSq lam (1/2) (u+v) n) *
      (∏' n : ℕ, canonicalQFactorModSq lam (1/2) (u-v) n))

theorem canonical_q_edge_density_calibration (lam u : ℝ) (hlam : 0 < lam) :
    canonicalQEdgeProbabilityDensity lam u =
      canonicalHeatEdgeFactor lam*canonicalQEdgeDensity lam u := by
  have hP := (canonical_heat_pochhammer_range lam hlam).1
  have hq : 0 < 1-canonicalHeatQ lam :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hlam))
  have ht := canonical_q_factor_mod_product_pos lam 1 (2*u) hlam one_pos
  have htail (n : ℕ) :
      canonicalQFactorModSq lam 0 (2*u) (n+1) = canonicalQFactorModSq lam 1 (2*u) n := by
    simp [canonicalQFactorModSq,Nat.cast_succ]
  have hmul : Multipliable (fun n : ℕ => canonicalQFactorModSq lam 0 (2*u) (n+1)) := by
    simpa only [htail] using canonical_q_factor_mod_multipliable lam 1 (2*u) hlam one_pos
  have h0 : canonicalQFactorModSq lam 0 (2*u) 0 = (2*Real.sin (lam*u))^2 := by
    simp only [canonicalQFactorModSq,Nat.cast_zero,add_zero,mul_zero,Real.exp_zero,one_mul]
    rw [show lam*(2*u) = 2*(lam*u) by ring]
    calc
      _ = 1 +(Real.sin (2*(lam*u))^2+Real.cos (2*(lam*u))^2) - 2*Real.cos (2*(lam*u)) := by ring
      _ = _ := by
        rw [Real.sin_sq_add_cos_sq,Real.cos_two_mul]
        linarith [Real.sin_sq_add_cos_sq (lam*u)]
  unfold canonicalQEdgeProbabilityDensity canonicalQEdgeDensity canonicalHeatEdgeFactor
  rw [tprod_eq_zero_mul' hmul,h0,canonical_q_gamma_mod_sq_product lam 1 (2*u) hlam one_pos]
  simp only [htail,sub_self,mul_zero,Real.rpow_zero,one_mul]
  field_simp [Real.pi_ne_zero,hP.ne',hq.ne',ht.ne']

theorem canonical_q_half_mehler_calibration (lam u v : ℝ) (hlam : 0 < lam) :
    canonicalQHalfKernel lam u v =
      (canonicalHeatEdgeFactor lam/lam)*canonicalQHalfMehler lam u v := by
  have hp := (canonical_heat_pochhammer_range lam hlam).1
  have h₀ := canonical_q_factor_mod_product_pos lam (1/2) (u+v) hlam (by norm_num)
  have h₁ := canonical_q_factor_mod_product_pos lam (1/2) (u-v) hlam (by norm_num)
  unfold canonicalQHalfKernel canonicalQHalfMehler canonicalHeatEdgeFactor
  rw [canonical_q_gamma_mod_sq_product lam (1/2) (u+v) hlam (by norm_num),
    canonical_q_gamma_mod_sq_product lam (1/2) (u-v) hlam (by norm_num)]
  norm_num
  field_simp [hlam.ne',hp.ne',h₀.ne',h₁.ne']

private theorem canonical_gamma_conj_line (a t : ℝ) :
    Complex.ofReal (‖Complex.Gamma ((a : ℂ)+(t : ℂ)*Complex.I)‖^2) =
      Complex.Gamma ((a : ℂ)+(t : ℂ)*Complex.I)*
      Complex.Gamma ((a : ℂ)-(t : ℂ)*Complex.I) := by
  rw [Complex.sq_norm,← Complex.mul_conj,← Complex.Gamma_conj]
  congr 2
  simp [map_add,map_mul,Complex.conj_ofReal,Complex.conj_I,sub_eq_add_neg]

private theorem canonical_gamma_one_line (t : ℝ) (ht : 0 < t) :
    ‖Complex.Gamma (1+(t : ℂ)*Complex.I)‖^2 =
      Real.pi*t/Real.sinh (Real.pi*t) := by
  let w := (t : ℂ)*Complex.I
  have hw : w ≠ 0 := mul_ne_zero (by exact_mod_cast ht.ne') Complex.I_ne_zero
  have hs : Complex.sin ((Real.pi : ℂ)*w) = (Real.sinh (Real.pi*t) : ℂ)*Complex.I := by
    unfold w
    rw [← mul_assoc,← Complex.ofReal_mul,Complex.sin_mul_I,Complex.ofReal_sinh]
  have hpos : 0 < Real.sinh (Real.pi*t) := Real.sinh_pos_iff.mpr (mul_pos Real.pi_pos ht)
  have hS : (Real.sinh (Real.pi*t) : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
  apply Complex.ofReal_injective
  calc
    _ = Complex.Gamma (1+w)*Complex.Gamma (1-w) := by
      simpa only [Complex.ofReal_one,w] using canonical_gamma_conj_line 1 t
    _ = w*(Complex.Gamma w*Complex.Gamma (1-w)) := by
      rw [add_comm 1 w,Complex.Gamma_add_one w hw,mul_assoc]
    _ = w*((Real.pi : ℂ)/Complex.sin ((Real.pi : ℂ)*w)) := by rw [Complex.Gamma_mul_Gamma_one_sub]
    _ = _ := by
      rw [hs,Complex.ofReal_div,Complex.ofReal_mul]
      unfold w
      field_simp [hS,Complex.I_ne_zero]

private theorem canonical_gamma_half_line (t : ℝ) :
    ‖Complex.Gamma (((1/2 : ℝ) : ℂ)+(t : ℂ)*Complex.I)‖^2 =
      Real.pi/Real.cosh (Real.pi*t) := by
  apply Complex.ofReal_injective
  rw [canonical_gamma_conj_line,Complex.ofReal_div,Complex.ofReal_div,
    Complex.ofReal_one,Complex.ofReal_ofNat]
  exact canonical_half_gamma_reflection t

private theorem canonical_edge_numerator_tendsto (u : ℝ) :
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

theorem canonical_q_edge_density_tendsto (u : ℝ) (hu : 0 < u) :
    Tendsto (fun lam => canonicalQEdgeDensity lam u) (𝓝[>] (0 : ℝ))
      (𝓝 (canonicalEdgeDensity u)) := by
  have ht : 0 < 2*u := by positivity
  have hg := canonical_gamma_one_line (2*u) ht
  have hΓ := canonical_q_gamma_mod_sq_tendsto 1 (2*u) one_pos le_rfl
  simp only [Complex.ofReal_one,hg] at hΓ
  have hp : 0 < Real.sinh (Real.pi*(2*u)) :=
    Real.sinh_pos_iff.mpr (by positivity)
  have h := ((canonical_edge_numerator_tendsto u).pow 2).div (hΓ.const_mul (2*Real.pi))
    (by positivity)
  convert h using 2
  unfold canonicalEdgeDensity
  rw [show 2*Real.pi*u = Real.pi*(2*u) by ring]
  field_simp [Real.pi_ne_zero,hu.ne',hp.ne']

theorem canonical_q_half_kernel_tendsto (u v : ℝ) :
    Tendsto (fun lam => canonicalQHalfKernel lam u v) (𝓝[>] (0 : ℝ))
      (𝓝 (canonicalHalfKernel u v)) := by
  have h₁ := canonical_q_gamma_mod_sq_tendsto (1/2) (u+v) (by norm_num) (by norm_num)
  have h₂ := canonical_q_gamma_mod_sq_tendsto (1/2) (u-v) (by norm_num) (by norm_num)
  rw [canonical_gamma_half_line] at h₁ h₂
  convert h₁.mul h₂ using 2
  unfold canonicalHalfKernel
  ring

theorem canonical_q_edge_energy_tendsto (Φ u : ℝ) :
    Tendsto (fun lam => canonicalQEdgeEnergy lam Φ u) (𝓝[>] (0 : ℝ))
      (𝓝 (u^2/(4*Φ))) := by
  have h := ((canonical_sin_slope_tendsto (u/2)).pow 2).div_const Φ
  have hlimit : (u/2)^2/Φ = u^2/(4*Φ) := by ring
  rw [hlimit] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with lam hlam
  have hn : lam ≠ 0 := (show 0 < lam from hlam).ne'
  unfold canonicalQEdgeEnergy
  rw [show lam*u = 2*(lam*(u/2)) by ring,Real.cos_two_mul]
  have hsin := Real.sin_sq_add_cos_sq (lam*(u/2))
  have he : 1-(2*Real.cos (lam*(u/2))^2-1) = 2*Real.sin (lam*(u/2))^2 := by linarith
  rw [he]
  ring

#print axioms canonical_q_edge_density_tendsto
#print axioms canonical_q_half_kernel_tendsto
#print axioms canonical_q_edge_energy_tendsto
#print axioms canonical_q_edge_density_calibration
#print axioms canonical_q_half_mehler_calibration

end SixBirdsBH.Replica
