import SixBirdsBH.Replica.Gravitational.ReplicaPhysicalSourceSpec

/-!
# Thermal Strictness and Positive Normalized Collision Residue

Establishes the independent thermal law for the fixed-determinant unmarked handle ratio
`f(u) = g_Z(u) / Z_C(u)` on `(0, ∞)` and deduces strict positivity of `SharedRealAxisCollisionData.normalizedResidue`:

1. `thermalExponent`, `thermalHandleRatio`, and `jtTrumpet_div_canonZ`:
   proves the exact simplification `T_C(u, L) / Z_C(u) = (1 / (2 C)) * u * exp(-A(L) / u)`
   with `A(L) = C L² / 2 + 2 π² C > 0`.
2. `mul_exp_neg_div_strictMono` and `thermalHandleRatio_eq_integral`:
   proves strict monotonicity of `u ↦ u * exp(-A / u)` on `(0, ∞)` and writes `f(u)` as
   `(ν_top / (2 C)) ∫_{b₀}^∞ L D_int(L) u exp(-A(L) / u) dL`.
3. `thermalHandleRatio_strictMonoOn` and `normalizedResidue_pos`:
   from nonnegativity `D_int ≥ 0` on `(b₀, ∞)` and a positive-measure patch `E ⊆ (b₀, ∞)` on which
   `D_int > 0` (requiring neither global continuity nor a global lower spectral gap), proves
   `StrictMonoOn (thermalHandleRatio C b₀ D_int) (Ioi 0)` and `0 < D.normalizedResidue` for `B > β > 0`.
-/

noncomputable section

namespace SixBirdsBH.Replica.Gravitational.ReplicaCoMoving

open Filter Topology MeasureTheory Set

section ThermalStrictness

/-- Exact positive thermal exponent `A(L) = C L² / 2 + 2 π² C` in `T_C(u, L) / Z_C(u)`. -/
def thermalExponent (C L : ℝ) : ℝ := C * L ^ 2 / 2 + 2 * Real.pi ^ 2 * C

/-- Unmarked handle-to-partition thermal ratio `f(u) = g_Z(u) / Z_C(u)`. -/
def thermalHandleRatio (C b₀ : ℝ) (D_int : ℝ → ℝ) (u : ℝ) : ℝ :=
  realUnmarkedHandle C b₀ u D_int / canonZ C u

lemma thermalExponent_pos {C : ℝ} (hC : 0 < C) (L : ℝ) : 0 < thermalExponent C L := by
  unfold thermalExponent; positivity

/-- Exact ratio simplification `jtTrumpet C u L / canonZ C u = (1 / (2 C)) * u * exp(-A(L) / u)`. -/
theorem jtTrumpet_div_canonZ {C u : ℝ} (hC : 0 < C) (hu : 0 < u) (L : ℝ) :
    ReplicaDirac.jtTrumpet C u L / canonZ C u =
      (1 / (2 * C)) * (u * Real.exp (-thermalExponent C L / u)) := by
  rw [canonZ_eq_exact hC hu]
  unfold ReplicaDirac.jtTrumpet thermalExponent
  have hsq : Real.sqrt (C / (2 * Real.pi * u)) / Real.sqrt (2 * C ^ 3 / (Real.pi * u ^ 3)) = u / (2 * C) := by
    rw [← Real.sqrt_div (by positivity),
      show C / (2 * Real.pi * u) / (2 * C ^ 3 / (Real.pi * u ^ 3)) = (u / (2 * C)) ^ 2 by
        field_simp [hC.ne', hu.ne', Real.pi_pos.ne'],
      Real.sqrt_sq (by positivity)]
  have hexp : Real.exp (-C * L ^ 2 / (2 * u)) / Real.exp (2 * Real.pi ^ 2 * C / u) =
      Real.exp (-(C * L ^ 2 / 2 + 2 * Real.pi ^ 2 * C) / u) := by
    rw [← Real.exp_sub]; congr 1; field_simp [hu.ne']; ring
  calc Real.sqrt (C / (2 * Real.pi * u)) * Real.exp (-C * L ^ 2 / (2 * u)) /
          (Real.sqrt (2 * C ^ 3 / (Real.pi * u ^ 3)) * Real.exp (2 * Real.pi ^ 2 * C / u))
      = (Real.sqrt (C / (2 * Real.pi * u)) / Real.sqrt (2 * C ^ 3 / (Real.pi * u ^ 3))) *
          (Real.exp (-C * L ^ 2 / (2 * u)) / Real.exp (2 * Real.pi ^ 2 * C / u)) := by ring
    _ = (u / (2 * C)) * Real.exp (-(C * L ^ 2 / 2 + 2 * Real.pi ^ 2 * C) / u) := by rw [hsq, hexp]
    _ = _ := by ring

/-- Pointwise strict thermal ordering `β exp(-A/β) < B exp(-A/B)` for `A > 0` and `0 < β < B`. -/
lemma mul_exp_neg_div_strictMono {A β B : ℝ} (hA : 0 < A) (hβ : 0 < β) (hβB : β < B) :
    β * Real.exp (-A / β) < B * Real.exp (-A / B) := by
  have hB : 0 < B := hβ.trans hβB
  have hexp : Real.exp (-A / β) < Real.exp (-A / B) := by
    refine Real.exp_lt_exp.mpr ?_
    rw [neg_div, neg_div, neg_lt_neg_iff]
    exact div_lt_div_of_pos_left hA hβ hβB
  exact mul_lt_mul'' hβB hexp hβ.le (Real.exp_pos _).le

/-- Exact integral form of the unmarked handle thermal ratio `f(u) = g_Z(u) / Z_C(u)`. -/
theorem thermalHandleRatio_eq_integral {C b₀ u : ℝ} (hC : 0 < C) (hu : 0 < u) (D_int : ℝ → ℝ) :
    thermalHandleRatio C b₀ D_int u =
      (ReplicaDirac.nuTop / (2 * C)) *
        ∫ L in Ioi b₀, L * D_int L * (u * Real.exp (-thermalExponent C L / u)) := by
  unfold thermalHandleRatio realUnmarkedHandle
  rw [mul_div_assoc, ← integral_div]
  have hrew : (fun L : ℝ => L * ReplicaDirac.jtTrumpet C u L * D_int L / canonZ C u) =
      fun L : ℝ => (1 / (2 * C)) * (L * D_int L * (u * Real.exp (-thermalExponent C L / u))) := by
    ext L
    rw [show L * ReplicaDirac.jtTrumpet C u L * D_int L / canonZ C u =
        (L * D_int L) * (ReplicaDirac.jtTrumpet C u L / canonZ C u) by ring,
      jtTrumpet_div_canonZ hC hu L]
    ring
  rw [hrew, integral_const_mul]; ring

/-- Integrability of the thermal ratio integrand under the thick-moduli weighted profile bound. -/
lemma integrableOn_thermalRatio_integrand {C b₀ K η u : ℝ} {D_int P₀ : ℝ → ℝ}
    (hC : 0 < C) (hb₀ : 0 < b₀) (hK : 0 ≤ K) (hη : 0 ≤ η) (hu : 0 < u)
    (hP₀_bd : ∀ L ∈ Ioi b₀, P₀ L ≤ K * ReplicaDirac.wpVolume11 L * Real.exp (η * L))
    (hD_meas : AEStronglyMeasurable D_int (volume.restrict (Ioi b₀)))
    (hD_bd : ∀ L ∈ Ioi b₀, |D_int L| ≤ P₀ L) :
    IntegrableOn (fun L : ℝ => L * D_int L * (u * Real.exp (-thermalExponent C L / u))) (Ioi b₀) volume := by
  set a_h : ℝ := C / (2 * u); have ha_h : 0 < a_h := by positivity
  set K_eff : ℝ := K * ((1 + 4 * Real.pi ^ 2) / 48) * u
  have hdom : IntegrableOn (fun L : ℝ => K_eff * ((1 + L) ^ 3 * Real.exp (-a_h * L ^ 2 + η * L))) (Ioi b₀) volume :=
    (ReplicaDirac.integrableOn_cubicGaussian_Ioi (b₀ := b₀) ha_h hη).const_mul K_eff
  have hmeas : AEStronglyMeasurable (fun L : ℝ => L * D_int L * (u * Real.exp (-thermalExponent C L / u)))
      (volume.restrict (Ioi b₀)) :=
    ((continuous_id.aestronglyMeasurable.mul hD_meas).mul
      (by unfold thermalExponent; fun_prop : Continuous _).aestronglyMeasurable)
  refine hdom.mono' hmeas ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun L (hL : b₀ < L) => ?_))
  have hL0 : 0 < L := lt_trans hb₀ hL
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hL0, abs_of_pos (mul_pos hu (Real.exp_pos _))]
  have hD : |D_int L| ≤ K * (((1 + 4 * Real.pi ^ 2) / 48) * (1 + L) ^ 2) * Real.exp (η * L) :=
    (hD_bd L hL).trans <| (hP₀_bd L hL).trans <|
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (ReplicaDirac.wpVolume11_le_quad hL0.le) hK) (Real.exp_pos _).le
  have hexp : Real.exp (-thermalExponent C L / u) ≤ Real.exp (-a_h * L ^ 2) := by
    refine Real.exp_le_exp.mpr ?_
    unfold thermalExponent; dsimp only [a_h]
    have h2pi : 0 ≤ 2 * Real.pi ^ 2 * C / u := by positivity
    rw [show -(C * L ^ 2 / 2 + 2 * Real.pi ^ 2 * C) / u = -(C / (2 * u)) * L ^ 2 - 2 * Real.pi ^ 2 * C / u by
      field_simp [hu.ne']; ring]
    linarith
  have h1 : L * |D_int L| * (u * Real.exp (-thermalExponent C L / u)) ≤
      (1 + L) * (K * (((1 + 4 * Real.pi ^ 2) / 48) * (1 + L) ^ 2) * Real.exp (η * L)) * (u * Real.exp (-a_h * L ^ 2)) :=
    mul_le_mul (mul_le_mul (by linarith) hD (abs_nonneg _) (by positivity))
      (mul_le_mul_of_nonneg_left hexp hu.le) (by positivity) (by positivity)
  refine h1.trans_eq ?_
  have hadd : Real.exp (η * L) * Real.exp (-a_h * L ^ 2) = Real.exp (-a_h * L ^ 2 + η * L) := by
    rw [← Real.exp_add]; congr 1; ring
  dsimp only [K_eff]
  calc (1 + L) * (K * ((1 + 4 * Real.pi ^ 2) / 48 * (1 + L) ^ 2) * Real.exp (η * L)) * (u * Real.exp (-a_h * L ^ 2))
      = K * ((1 + 4 * Real.pi ^ 2) / 48) * u * ((1 + L) ^ 3 * (Real.exp (η * L) * Real.exp (-a_h * L ^ 2))) := by ring
    _ = _ := by rw [hadd]

/-- **Strict Thermal Monotonicity of the Unmarked Handle Ratio:**
under nonnegativity `D_int ≥ 0` on `(b₀, ∞)` and a positive-measure patch `E ⊆ (b₀, ∞)` where
`D_int > 0`, `u ↦ g_Z(u) / Z_C(u)` is strictly increasing on `(0, ∞)`. -/
theorem thermalHandleRatio_strictMonoOn {C b₀ K η : ℝ} {D_int P₀ : ℝ → ℝ}
    (hC : 0 < C) (hb₀ : 0 < b₀) (hK : 0 ≤ K) (hη : 0 ≤ η)
    (hP₀_bd : ∀ L ∈ Ioi b₀, P₀ L ≤ K * ReplicaDirac.wpVolume11 L * Real.exp (η * L))
    (hD_meas : AEStronglyMeasurable D_int (volume.restrict (Ioi b₀)))
    (hD_bd : ∀ L ∈ Ioi b₀, |D_int L| ≤ P₀ L)
    (hD_nn : ∀ L ∈ Ioi b₀, 0 ≤ D_int L)
    (hpatch : ∃ E ⊆ Ioi b₀, MeasurableSet E ∧ 0 < volume E ∧ ∀ L ∈ E, 0 < D_int L) :
    StrictMonoOn (thermalHandleRatio C b₀ D_int) (Ioi 0) := by
  intro β (hβ : 0 < β) B (hB : 0 < B) hβB
  rw [thermalHandleRatio_eq_integral hC hβ D_int, thermalHandleRatio_eq_integral hC hB D_int]
  have hpref : 0 < ReplicaDirac.nuTop / (2 * C) := by unfold ReplicaDirac.nuTop; positivity
  refine mul_lt_mul_of_pos_left ?_ hpref
  have hiβ := integrableOn_thermalRatio_integrand hC hb₀ hK hη hβ hP₀_bd hD_meas hD_bd
  have hiB := integrableOn_thermalRatio_integrand hC hb₀ hK hη hB hP₀_bd hD_meas hD_bd
  let diff : ℝ → ℝ := fun L => L * D_int L * (B * Real.exp (-thermalExponent C L / B)) -
    L * D_int L * (β * Real.exp (-thermalExponent C L / β))
  have hdiff_int : IntegrableOn diff (Ioi b₀) volume := hiB.sub hiβ
  have hdiff_nn : ∀ L ∈ Ioi b₀, 0 ≤ diff L := fun L hL => by
    dsimp only [diff]
    have hL0 : 0 < L := lt_trans hb₀ hL
    have hlt := mul_exp_neg_div_strictMono (thermalExponent_pos hC L) hβ hβB
    have hnn := hD_nn L hL
    rw [← mul_sub]
    exact mul_nonneg (mul_nonneg hL0.le hnn) (sub_nonneg.mpr hlt.le)
  have hdiff_pos : 0 < ∫ L in Ioi b₀, diff L := by
    rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall hdiff_nn)) hdiff_int]
    rcases hpatch with ⟨E, hE_sub, _, hE_vol, hE_pos⟩
    have hsub : E ⊆ Function.support diff ∩ Ioi b₀ := fun L hL => by
      have hLb : L ∈ Ioi b₀ := hE_sub hL
      have hL0 : 0 < L := lt_trans hb₀ hLb
      have hlt := mul_exp_neg_div_strictMono (thermalExponent_pos hC L) hβ hβB
      have hD0 := hE_pos L hL
      refine ⟨?_, hLb⟩
      rw [Function.mem_support]; dsimp only [diff]; rw [← mul_sub]
      exact (mul_pos (mul_pos hL0 hD0) (sub_pos.mpr hlt)).ne'
    exact lt_of_lt_of_le hE_vol (measure_mono hsub)
  have hsub_eq : ∫ L in Ioi b₀, diff L =
      (∫ L in Ioi b₀, L * D_int L * (B * Real.exp (-thermalExponent C L / B))) -
      (∫ L in Ioi b₀, L * D_int L * (β * Real.exp (-thermalExponent C L / β))) :=
    integral_sub hiB hiβ
  linarith

/-- **Strict Positivity of the Normalized Collision Residue:**
for `B > β > 0` with `D_int ≥ 0` on `(b₀, ∞)` and a positive-measure patch where `D_int > 0`,
`D.normalizedResidue > 0`. -/
theorem normalizedResidue_pos (D : SharedRealAxisCollisionData) (hβB : D.β < D.B)
    (hD_nn : ∀ L ∈ Ioi D.b₀, 0 ≤ D.D_int L)
    (hpatch : ∃ E ⊆ Ioi D.b₀, MeasurableSet E ∧ 0 < volume E ∧ ∀ L ∈ E, 0 < D.D_int L) :
    0 < D.normalizedResidue := by
  have hP₀_bd : ∀ L ∈ Ioi D.b₀, D.P₀ L ≤ D.K * ReplicaDirac.wpVolume11 L * Real.exp (D.η * L) := fun L hL =>
    le_trans (le_add_of_nonneg_right (D.hP₁_nn L hL)) (D.hP_bd L hL)
  have hmono := thermalHandleRatio_strictMonoOn D.hC D.hb₀ D.hK D.hη hP₀_bd D.hD_meas D.hD_bd hD_nn hpatch
  have hlt : thermalHandleRatio D.C D.b₀ D.D_int D.β < thermalHandleRatio D.C D.b₀ D.D_int D.B :=
    hmono D.hβ D.hB hβB
  unfold SharedRealAxisCollisionData.normalizedResidue
  unfold thermalHandleRatio at hlt
  have hZβ := canonZ_pos D.hC D.hβ
  have hZB := canonZ_pos D.hC D.hB
  exact mul_pos (div_pos hZB (by positivity)) (sub_pos.mpr hlt)

end ThermalStrictness

end SixBirdsBH.Replica.Gravitational.ReplicaCoMoving
