import SixBirdsBH.Replica.CanonicalHalfKernelLimit
import Mathlib.MeasureTheory.Measure.Prod

/-! Fatou at positive separation in the exact half-dimension q-Mehler
integral, followed by removal of the separation cutoff. -/
noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace SixBirdsBH.Replica

private def qHalfWeight (lam Φ s u : ℝ) : ℝ :=
  canonicalQEdgeDensity lam u * Real.exp (-s * canonicalQEdgeEnergy lam Φ u)

private def qHalfIntegrand (lam Φ s t u v : ℝ) : ℝ≥0∞ :=
  if u < Real.pi/lam ∧ v < Real.pi/lam then
    ENNReal.ofReal (qHalfWeight lam Φ s u * canonicalQHalfKernel lam u v * qHalfWeight lam Φ t v)
  else 0

/-- Positive one-bank integral in edge units, at the true q-Hermite
spectral cutoff. -/
def canonicalQHalfHeat (lam Φ s t : ℝ) : ℝ≥0∞ :=
  ∫⁻ v in Ioi (0 : ℝ), ∫⁻ u in Ioi (0 : ℝ), qHalfIntegrand lam Φ s t u v

def canonicalQHalfHeatDuhamelIntegral (lam β Φ : ℝ) : ℝ≥0∞ :=
  ∫⁻ s in Icc (0 : ℝ) β, ENNReal.ofReal (β-s)*(canonicalQHalfHeat lam Φ s (β-s))^2

theorem canonical_q_half_heat_cutoff (lam Φ s t : ℝ) :
    canonicalQHalfHeat lam Φ s t = ∫⁻ v in Ioo 0 (Real.pi/lam), ∫⁻ u in Ioo 0 (Real.pi/lam),
      ENNReal.ofReal (canonicalQEdgeDensity lam u * Real.exp (-s * canonicalQEdgeEnergy lam Φ u) *
        canonicalQHalfKernel lam u v * (canonicalQEdgeDensity lam v * Real.exp (-t * canonicalQEdgeEnergy lam Φ v))) := by
  let U := Iio (Real.pi/lam)
  let f (u v : ℝ) := ENNReal.ofReal (qHalfWeight lam Φ s u * canonicalQHalfKernel lam u v * qHalfWeight lam Φ t v)
  have h (u v : ℝ) : qHalfIntegrand lam Φ s t u v =
      U.indicator (fun v => U.indicator (fun u => f u v) u) v := by
    by_cases hu : u ∈ U <;> by_cases hv : v ∈ U <;>
      simp [qHalfIntegrand,U,f,show u < Real.pi/lam ↔ u ∈ U from Iff.rfl,
        show v < Real.pi/lam ↔ v ∈ U from Iff.rfl,hu,hv]
  have hind (v : ℝ) : (∫⁻ u in Ioi 0, qHalfIntegrand lam Φ s t u v) =
      U.indicator (fun v => ∫⁻ u in Ioo 0 (Real.pi/lam), f u v) v := by
    by_cases hv : v ∈ U
    · simp only [h,indicator_of_mem hv]
      rw [lintegral_indicator measurableSet_Iio,Measure.restrict_restrict measurableSet_Iio]
      rw [show U ∩ Ioi 0 = Ioo 0 (Real.pi/lam) by ext; simp [U,and_comm]]
    · simp [h,indicator_of_notMem hv]
  unfold canonicalQHalfHeat
  simp_rw [hind]
  rw [lintegral_indicator measurableSet_Iio,Measure.restrict_restrict measurableSet_Iio]
  rw [show U ∩ Ioi 0 = Ioo 0 (Real.pi/lam) by ext; simp [U,and_comm]]
  rfl

private theorem measurable_qDensity (lam : ℝ) : Measurable (canonicalQEdgeDensity lam) := by
  have hg := measurable_canonical_q_gamma_mod_sq lam 1
  unfold canonicalQEdgeDensity
  fun_prop

private theorem measurable_qHalfIntegrand {α : Type*} [MeasurableSpace α]
    (lam Φ : ℝ) {s t u v : α → ℝ} (hs : Measurable s) (ht : Measurable t)
    (hu : Measurable u) (hv : Measurable v) :
    Measurable (fun x => qHalfIntegrand lam Φ (s x) (t x) (u x) (v x)) := by
  have hD := measurable_qDensity lam
  have hM := measurable_canonical_q_gamma_mod_sq lam (1/2)
  unfold qHalfIntegrand
  refine Measurable.ite ((measurableSet_lt hu measurable_const).inter
    (measurableSet_lt hv measurable_const)) ?_ measurable_const
  apply ENNReal.measurable_ofReal.comp
  unfold qHalfWeight canonicalQHalfKernel canonicalQEdgeEnergy
  fun_prop

private theorem measurable_qHalfHeat {α : Type*} [MeasurableSpace α]
    (lam Φ : ℝ) {s t : α → ℝ} (hs : Measurable s) (ht : Measurable t) :
    Measurable (fun x => canonicalQHalfHeat lam Φ (s x) (t x)) := by
  have hm := measurable_qHalfIntegrand lam Φ (hs.comp (measurable_fst.comp measurable_fst))
    (ht.comp (measurable_fst.comp measurable_fst)) measurable_snd
    (measurable_snd.comp measurable_fst)
  exact (hm.lintegral_prod_right' (ν := volume.restrict (Ioi 0))).lintegral_prod_right'
    (ν := volume.restrict (Ioi 0))

private theorem qHalfIntegrand_tendsto (Φ s t u v : ℝ) (hu : 0 < u) (hv : 0 < v) :
    Tendsto (fun lam => qHalfIntegrand lam Φ s t u v) (𝓝[>] (0 : ℝ))
      (𝓝 (ENNReal.ofReal (canonicalEdgeHeatWeight Φ s u * canonicalHalfKernel u v *
        canonicalEdgeHeatWeight Φ t v))) := by
  have hweight (u s : ℝ) (hu : 0 < u) :
      Tendsto (fun lam => qHalfWeight lam Φ s u) (𝓝[>] (0 : ℝ))
        (𝓝 (canonicalEdgeHeatWeight Φ s u)) :=
    (canonical_q_edge_density_tendsto u hu).mul
      ((canonical_q_edge_energy_tendsto Φ u).const_mul (-s)).rexp
  have h := ((hweight u s hu).mul (canonical_q_half_kernel_tendsto u v)).mul (hweight v t hv)
  apply (ENNReal.tendsto_ofReal h).congr'
  have hpos : ∀ᶠ lam : ℝ in 𝓝[>] 0, 0 < lam := self_mem_nhdsWithin
  have hu' : ∀ᶠ lam : ℝ in 𝓝[>] 0, lam < Real.pi/u :=
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (div_pos Real.pi_pos hu))
  have hv' : ∀ᶠ lam : ℝ in 𝓝[>] 0, lam < Real.pi/v :=
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (div_pos Real.pi_pos hv))
  filter_upwards [hpos, hu', hv'] with lam h₀ h₁ h₂
  have hu₀ := (lt_div_iff₀ hu).mp h₁
  have hv₀ := (lt_div_iff₀ hv).mp h₂
  have hu₁ : u < Real.pi/lam := (lt_div_iff₀ h₀).mpr (by simpa only [mul_comm] using hu₀)
  have hv₁ : v < Real.pi/lam := (lt_div_iff₀ h₀).mpr (by simpa only [mul_comm] using hv₀)
  simp [qHalfIntegrand,hu₁,hv₁]

/-- The native q-product integral has the continuum one-bank kernel
as a lower limit. Only pointwise convergence and positivity are used. -/
theorem canonical_q_half_heat_liminf (Φ s t : ℝ) {lam : ℕ → ℝ}
    (hlam : Tendsto lam atTop (𝓝[>] (0 : ℝ))) :
    canonicalHalfHeat Φ s t ≤ liminf (fun n => canonicalQHalfHeat (lam n) Φ s t) atTop := by
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let f (n : ℕ) (u v : ℝ) := qHalfIntegrand (lam n) Φ s t u v
  change ∫⁻ v, (∫⁻ u, ENNReal.ofReal (canonicalEdgeHeatWeight Φ s u *
    canonicalHalfKernel u v * canonicalEdgeHeatWeight Φ t v) ∂μ) ∂μ ≤
    liminf (fun n => ∫⁻ v, (∫⁻ u, f n u v ∂μ) ∂μ) atTop
  refine le_trans ?_ (lintegral_liminf_le (fun n => ?_))
  · apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    refine le_trans ?_ (lintegral_liminf_le (fun n => ?_))
    · apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      exact ((qHalfIntegrand_tendsto Φ s t u v hu hv).comp hlam).liminf_eq.ge
    · exact measurable_qHalfIntegrand (lam n) Φ measurable_const measurable_const
        measurable_id measurable_const
  · have hm : Measurable (fun x : ℝ × ℝ => f n x.2 x.1) :=
      measurable_qHalfIntegrand (lam n) Φ measurable_const measurable_const
        measurable_snd measurable_fst
    exact hm.lintegral_prod_right' (ν := μ)

/-- At any fixed positive cutoff, the finite-regulator two-bank
q-product integral retains the full continuum collision lower bound. -/
theorem canonical_q_half_duhamel_liminf (β Φ δ : ℝ) (hβ : 0 < β) (hΦ : 0 < Φ)
    (hδ : 0 < δ) (hδ₀ : δ ≤ min (β/2) (4*Φ/9)) {lam : ℕ → ℝ}
    (hlam : Tendsto lam atTop (𝓝[>] (0 : ℝ))) :
    let b := min (β/2) (4*Φ/9)
    let c := canonicalHalfHeatCollisionConstant β Φ
    ENNReal.ofReal (β*c^2/2*(1/δ-1/b)) ≤
      liminf (fun n => canonicalQHalfHeatDuhamelIntegral (lam n) β Φ) atTop := by
  let b := min (β/2) (4*Φ/9)
  let μ : Measure ℝ := volume.restrict (Icc δ b)
  let f (n : ℕ) (s : ℝ) := ENNReal.ofReal (β-s)*(canonicalQHalfHeat (lam n) Φ s (β-s))^2
  have hf (n : ℕ) : Measurable (f n) := (ENNReal.measurable_ofReal.comp
    (measurable_const.sub measurable_id)).mul
      ((measurable_qHalfHeat (lam n) Φ measurable_id (measurable_const.sub measurable_id)).pow_const 2)
  have hsub : Icc δ b ⊆ Icc (0 : ℝ) β := fun s hs =>
    ⟨hδ.le.trans hs.1, hs.2.trans ((min_le_left _ _).trans (by linarith))⟩
  refine (canonical_half_heat_separated_collision_lower β Φ δ hβ hΦ hδ hδ₀).trans ?_
  calc
    _ ≤ ∫⁻ s, liminf (fun n => f n s) atTop ∂μ := by
      apply lintegral_mono
      intro s
      let a := ENNReal.ofReal (β-s)
      let G (n : ℕ) := canonicalQHalfHeat (lam n) Φ s (β-s)
      have h := canonical_q_half_heat_liminf Φ s (β-s) hlam
      have hsq : (canonicalHalfHeat Φ s (β-s))^2 ≤ liminf (fun n => (G n)^2) atTop := by
        simp only [pow_two]
        exact (mul_le_mul' h h).trans (ENNReal.le_liminf_mul (u := G) (v := G))
      have ha : liminf (fun _ : ℕ => a) atTop = a := tendsto_const_nhds.liminf_eq
      calc
        _ ≤ liminf (fun _ : ℕ => a) atTop * liminf (fun n => (G n)^2) atTop := by
          rw [ha]
          exact mul_le_mul_right hsq _
        _ ≤ _ := ENNReal.le_liminf_mul (u := fun _ => a) (v := fun n => (G n)^2)
    _ ≤ liminf (fun n => ∫⁻ s, f n s ∂μ) atTop := lintegral_liminf_le hf
    _ ≤ _ := liminf_le_liminf (Eventually.of_forall fun _ => lintegral_mono_set hsub)

theorem canonical_q_half_duhamel_tendsto_top (β Φ : ℝ) (hβ : 0 < β) (hΦ : 0 < Φ) :
    Tendsto (fun lam => canonicalQHalfHeatDuhamelIntegral lam β Φ)
      (𝓝[>] (0 : ℝ)) (𝓝 ⊤) := by
  apply tendsto_iff_seq_tendsto.mpr
  intro lam hlam
  have htop : liminf (fun n => canonicalQHalfHeatDuhamelIntegral (lam n) β Φ) atTop = ⊤ := by
    apply top_unique
    refine le_of_forall_lt fun x hx => ?_
    let b := min (β/2) (4*Φ/9)
    let c := canonicalHalfHeatCollisionConstant β Φ
    let A := β*c^2/2
    have hb : 0 < b := lt_min (by positivity) (by positivity)
    have hc : 0 < c := canonical_half_heat_collision_constant_pos β Φ hΦ
    have hA : 0 < A := by dsimp [A]; positivity
    obtain ⟨n, hn⟩ := exists_nat_gt (x.toReal/(A/b))
    let δ := b/((n : ℝ)+1)
    have hn₀ : (0 : ℝ) < (n : ℝ)+1 := by positivity
    have hδ : 0 < δ := div_pos hb hn₀
    have hδb : δ ≤ b := div_le_self hb.le (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have he : A*(1/δ-1/b) = (A/b)*(n : ℝ) := by
      unfold δ
      field_simp [hb.ne',hn₀.ne']
      ring
    have hl := canonical_q_half_duhamel_liminf β Φ δ hβ hΦ hδ hδb hlam
    change ENNReal.ofReal (A*(1/δ-1/b)) ≤ _ at hl
    rw [he] at hl
    have hnx : x.toReal < (A/b)*(n : ℝ) := by
      rw [mul_comm]
      exact (div_lt_iff₀ (div_pos hA hb)).mp hn
    have hxp := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg x.toReal_nonneg).mpr hnx
    rw [ENNReal.ofReal_toReal hx.ne] at hxp
    exact hxp.trans_le hl
  apply tendsto_order.2
  refine ⟨fun x hx => ?_, fun _ hx => (not_top_lt hx).elim⟩
  exact eventually_lt_of_lt_liminf (htop ▸ hx)

#print axioms canonical_q_half_heat_liminf
#print axioms canonical_q_half_heat_cutoff
#print axioms canonical_q_half_duhamel_liminf
#print axioms canonical_q_half_duhamel_tendsto_top

end SixBirdsBH.Replica
