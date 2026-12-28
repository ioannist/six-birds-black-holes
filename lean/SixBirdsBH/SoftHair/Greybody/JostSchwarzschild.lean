import SixBirdsBH.SoftHair.Greybody
import SixBirdsBH.SoftHair.Greybody.JostVolterra
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! The Schwarzschild tortoise chart and the actual potential on its full
real coordinate line. The integrability estimate uses the radial primitive. -/
noncomputable section
open Filter Function MeasureTheory Set Topology
open SixBirdsBH.Singularity.Calibration
open SixBirdsBH.SoftHair.BMS
open scoped ComplexOrder

namespace SixBirdsBH.SoftHair.Greybody

private def logRadiusPosition (M z : ℝ) : ℝ :=
  2 * M * (1 + Real.exp z + z)

private theorem log_radius_position_order (M : ℝ) (hM : 0 < M) :
    StrictMono (logRadiusPosition M) := by
  intro x y hxy
  exact mul_lt_mul_of_pos_left (add_lt_add (by linarith [Real.exp_lt_exp.mpr hxy]) hxy)
    (by positivity)

private theorem log_radius_position_atTop (M : ℝ) (hM : 0 < M) :
    Tendsto (logRadiusPosition M) atTop atTop := by
  have h : Tendsto (fun z : ℝ => 2 * M * z) atTop atTop :=
    tendsto_id.const_mul_atTop (by positivity)
  exact tendsto_atTop_mono (fun z => mul_le_mul_of_nonneg_left (by
    have := Real.exp_pos z
    linarith) (by positivity)) h

private theorem log_radius_position_atBot (M : ℝ) (hM : 0 < M) :
    Tendsto (logRadiusPosition M) atBot atBot := by
  have h : Tendsto (fun z : ℝ => 2 * M * (2 + z)) atBot atBot :=
    (tendsto_atBot_add_const_left atBot (2 : ℝ) tendsto_id).const_mul_atBot (by positivity)
  apply tendsto_atBot_mono' atBot ?_ h
  filter_upwards [eventually_le_atBot (0 : ℝ)] with z hz
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have he := Real.exp_le_exp.mpr hz
  rw [Real.exp_zero] at he
  linarith

private def logRadiusOrderIso (M : ℝ) (hM : 0 < M) : ℝ ≃o ℝ :=
  (log_radius_position_order M hM).orderIsoOfSurjective (logRadiusPosition M)
    (by
      apply Continuous.surjective (by unfold logRadiusPosition; fun_prop)
      · exact log_radius_position_atTop M hM
      · exact log_radius_position_atBot M hM)

def schwarzschildTortoisePosition (M r : ℝ) : ℝ :=
  r + 2 * M * Real.log (r / (2 * M) - 1)

/-- Inverse radius on the whole tortoise coordinate line. -/
def schwarzschildTortoiseRadius (M : ℝ) (hM : 0 < M) (x : ℝ) : ℝ :=
  2 * M * (1 + Real.exp ((logRadiusOrderIso M hM).symm x))

theorem schwarzschild_tortoise_exterior (M : ℝ) (hM : 0 < M) (x : ℝ) :
    2 * M < schwarzschildTortoiseRadius M hM x := by
  unfold schwarzschildTortoiseRadius
  have h := mul_pos (show 0 < 2 * M by positivity)
    (Real.exp_pos ((logRadiusOrderIso M hM).symm x))
  nlinarith

theorem schwarzschild_tortoise_inverse (M : ℝ) (hM : 0 < M) (x : ℝ) :
    schwarzschildTortoisePosition M (schwarzschildTortoiseRadius M hM x) = x := by
  let z := (logRadiusOrderIso M hM).symm x
  have he : logRadiusPosition M z = x := (logRadiusOrderIso M hM).apply_symm_apply x
  unfold schwarzschildTortoisePosition schwarzschildTortoiseRadius
  change 2 * M * (1 + Real.exp z) + 2 * M * Real.log (2 * M * (1 + Real.exp z) / (2 * M) - 1) = x
  rw [mul_div_cancel_left₀ _ (by positivity : 2 * M ≠ 0), add_sub_cancel_left, Real.log_exp]
  rw [← he]
  unfold logRadiusPosition
  ring

theorem schwarzschild_tortoise_radius_position (M : ℝ) (hM : 0 < M) (r : ℝ) (hr : 2 * M < r) :
    schwarzschildTortoiseRadius M hM (schwarzschildTortoisePosition M r) = r := by
  have hM0 : 0 < 2 * M := by positivity
  let z := Real.log (r / (2 * M) - 1)
  have hp : 0 < r / (2 * M) - 1 :=
    sub_pos.mpr ((lt_div_iff₀ hM0).mpr (by simpa using hr))
  have he : Real.exp z = r / (2 * M) - 1 := Real.exp_log hp
  have hrad : 2 * M * (1 + Real.exp z) = r := by
    rw [he]
    field_simp [hM0.ne']
    <;> ring
  have hpos : (logRadiusOrderIso M hM) z = schwarzschildTortoisePosition M r := by
    change logRadiusPosition M z = r + 2 * M * z
    rw [← hrad]
    unfold logRadiusPosition
    ring
  rw [schwarzschildTortoiseRadius, ← hpos, OrderIso.symm_apply_apply]
  exact hrad

private theorem continuous_tortoise_radius (M : ℝ) (hM : 0 < M) :
    Continuous (schwarzschildTortoiseRadius M hM) := by
  unfold schwarzschildTortoiseRadius
  exact continuous_const.mul (continuous_const.add
    (Real.continuous_exp.comp (logRadiusOrderIso M hM).symm.continuous))

private theorem tortoise_position_derivative {M r : ℝ} (hM : 0 < M) (hr : 2 * M < r) :
    HasDerivAt (schwarzschildTortoisePosition M) (lapse M r)⁻¹ r := by
  have hM0 : 2 * M ≠ 0 := by positivity
  have hp : 0 < r / (2 * M) - 1 := by
    apply sub_pos.mpr
    exact (lt_div_iff₀ (by positivity)).mpr (by simpa using hr)
  have hd := ((hasDerivAt_id r).div_const (2 * M)).sub_const 1
  have hl := hd.log hp.ne'
  convert (hasDerivAt_id r).add (hl.const_mul (2 * M)) using 1
  simp only [id_eq]
  unfold lapse
  have hr0 : r ≠ 0 := (Radial.exterior_radius_pos hM hr).ne'
  have hrM : r - 2 * M ≠ 0 := (sub_pos.mpr hr).ne'
  field_simp [hr0, hrM, hM0]
  ring

theorem schwarzschild_tortoise_radius_derivative (M : ℝ) (hM : 0 < M) (x : ℝ) :
    HasDerivAt (schwarzschildTortoiseRadius M hM)
      (lapse M (schwarzschildTortoiseRadius M hM x)) x := by
  have hre := schwarzschild_tortoise_exterior M hM x
  simpa only [inv_inv] using HasDerivAt.of_local_left_inverse
    (continuous_tortoise_radius M hM).continuousAt (tortoise_position_derivative hM hre)
    (inv_ne_zero (Radial.exterior_lapse_pos hM hre).ne')
    (Eventually.of_forall (schwarzschild_tortoise_inverse M hM))

def schwarzschildTortoisePotential (M : ℝ) (hM : 0 < M) (ell : ℕ) (x : ℝ) : ℝ :=
  Radial.potential M ell (schwarzschildTortoiseRadius M hM x)

theorem schwarzschild_tortoise_potential_pos (M : ℝ) (hM : 0 < M) (ell : ℕ) (x : ℝ) :
    0 < schwarzschildTortoisePotential M hM ell x :=
  Radial.potential_pos ell hM (schwarzschild_tortoise_exterior M hM x)

theorem schwarzschild_tortoise_potential_continuous (M : ℝ) (hM : 0 < M) (ell : ℕ) :
    Continuous (schwarzschildTortoisePotential M hM ell) := by
  have hr := continuous_tortoise_radius M hM
  have hn x := (Radial.exterior_radius_pos hM (schwarzschild_tortoise_exterior M hM x)).ne'
  exact (continuous_const.sub (continuous_const.div hr hn)).mul
    ((continuous_const.div (hr.pow 2) (fun x => pow_ne_zero _ (hn x))).add
      (continuous_const.div (hr.pow 3) (fun x => pow_ne_zero _ (hn x))))

/-- The two tortoise ends give the total mass of the actual nonnegative potential. -/
theorem schwarzschild_tortoise_potential_integral (M : ℝ) (hM : 0 < M) (ell : ℕ) :
    let V := schwarzschildTortoisePotential M hM ell
    Integrable V ∧ (∫ x, V x) = Radial.angular ell / (2 * M) + 1 / (4 * M) := by
  dsimp only
  let V := schwarzschildTortoisePotential M hM ell
  let R := schwarzschildTortoiseRadius M hM
  let T (x : ℝ) := Radial.tail M ell (R x)
  have hv (x : ℝ) : 0 ≤ V x := (schwarzschild_tortoise_potential_pos M hM ell x).le
  have hT (x : ℝ) : HasDerivAt T (-V x) x := by
    have hR := schwarzschild_tortoise_radius_derivative M hM x
    have htail := Radial.tail_hasDerivAt M ell
      (Radial.exterior_radius_pos hM (schwarzschild_tortoise_exterior M hM x)).ne'
    simpa [T, R, V, schwarzschildTortoisePotential, Radial.potential, mul_comm, neg_mul]
      using htail.comp x hR
  have hR_top : Tendsto R atTop atTop := by
    change Tendsto (fun x => 2 * M * (1 + Real.exp ((logRadiusOrderIso M hM).symm x))) atTop atTop
    have h := Real.tendsto_exp_atTop.comp (logRadiusOrderIso M hM).symm.tendsto_atTop
    exact (tendsto_atTop_add_const_left atTop (1 : ℝ) h).const_mul_atTop (by positivity)
  have hR_bot : Tendsto R atBot (𝓝 (2 * M)) := by
    change Tendsto (fun x => 2 * M * (1 + Real.exp ((logRadiusOrderIso M hM).symm x))) atBot _
    have h := Real.tendsto_exp_atBot.comp (logRadiusOrderIso M hM).symm.tendsto_atBot
    simpa using (h.const_add 1).const_mul (2 * M)
  have htop : Tendsto T atTop (𝓝 0) := (Radial.tail_limit M ell).comp hR_top
  have hbot : Tendsto T atBot (𝓝 (Radial.tail M ell (2 * M))) := by
    have hc : ContinuousAt (Radial.tail M ell) (2 * M) :=
      (Radial.tail_hasDerivAt M ell (by positivity : 2 * M ≠ 0)).continuousAt
    exact hc.tendsto.comp hR_bot
  have hi_right : IntegrableOn V (Ioi 0) := by
    change Integrable V (volume.restrict (Ioi 0))
    exact integrable_neg_iff.mp (integrableOn_Ioi_deriv_of_nonpos' (a := 0)
      (g' := fun x => -V x) (fun x _ => hT x) (fun x _ => neg_nonpos.mpr (hv x)) htop)
  have hreflect (x : ℝ) : HasDerivAt (fun y => T (-y)) (V (-x)) x :=
    by simpa using (hT (-x)).scomp x (hasDerivAt_neg' x)
  have hi_left : IntegrableOn V (Iic 0) := by
    have href := integrableOn_Ioi_deriv_of_nonneg' (a := 0) (fun x _ => hreflect x)
      (fun x _ => hv (-x)) (hbot.comp tendsto_neg_atTop_atBot)
    apply (MeasurePreserving.integrableOn_comp_preimage (Measure.measurePreserving_neg volume)
      (Homeomorph.neg ℝ).measurableEmbedding).mp
    simpa using ((integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mpr href :
      IntegrableOn (fun x : ℝ => V (-x)) (Ici 0))
  have hi : Integrable V := by
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
    exact hi_left.union hi_right
  have htotal := integral_of_hasDerivAt_of_tendsto hT hi.neg hbot htop
  change Integrable V ∧ _
  refine ⟨hi, ?_⟩
  rw [integral_neg, zero_sub, Radial.tail_at_horizon ell hM] at htotal
  linarith

def schwarzschildPotentialMass (M : ℝ) (ell : ℕ) : ℝ :=
  Radial.angular ell / (2 * M) + 1 / (4 * M)

/-- Data of the actual outgoing solution, on the full tortoise line. -/
structure SchwarzschildJost (M : ℝ) (hM : 0 < M) (k : ℝ) (ell : ℕ) where
  wave : ℝ → ℂ
  incident : ℂ
  reflected : ℂ
  equation : ∀ x, wave x = outgoingPlaneWave k x +
    radialVolterra (schwarzschildTortoisePotential M hM ell) k wave x
  unique_bounded_solution : ∀ u : ℝ → ℂ, Continuous u → (∃ B : ℝ, ∀ x, ‖u x‖ ≤ B) →
    (∀ x, u x = outgoingPlaneWave k x +
      radialVolterra (schwarzschildTortoisePotential M hM ell) k u x) → u = wave
  series_term_bound : ∀ n x, ‖volterraSeriesTerm (schwarzschildTortoisePotential M hM ell)
    k (outgoingPlaneWave k) n x‖ ≤ (schwarzschildPotentialMass M ell / k) ^ n / n.factorial
  series_uniform : TendstoUniformly (fun n x => ∑ j ∈ Finset.range n,
    volterraSeriesTerm (schwarzschildTortoisePotential M hM ell) k (outgoingPlaneWave k) j x)
      wave atTop
  first_derivative : ∀ x, HasDerivAt wave
    (jostVelocity (schwarzschildTortoisePotential M hM ell) k wave x) x
  second_derivative : ∀ x,
    HasDerivAt (jostVelocity (schwarzschildTortoisePotential M hM ell) k wave)
      ((schwarzschildTortoisePotential M hM ell x - k ^ 2) • wave x) x
  infinity_wave : Tendsto (fun x => wave x - outgoingPlaneWave k x) atTop (𝓝 0)
  infinity_derivative : Tendsto (fun x =>
    jostVelocity (schwarzschildTortoisePotential M hM ell) k wave x - outgoingPlaneVelocity k x)
      atTop (𝓝 0)
  horizon_wave : Tendsto (fun x =>
    wave x - (incident * outgoingPlaneWave k x + reflected * outgoingPlaneWave (-k) x))
      atBot (𝓝 0)
  horizon_derivative : Tendsto (fun x =>
    jostVelocity (schwarzschildTortoisePotential M hM ell) k wave x -
      (incident * outgoingPlaneVelocity k x + reflected * outgoingPlaneVelocity (-k) x))
      atBot (𝓝 0)
  flux : Complex.normSq incident - Complex.normSq reflected = 1
  incident_bound : ‖incident‖ ≤ 1 + schwarzschildPotentialMass M ell *
    Real.exp (schwarzschildPotentialMass M ell / k) / (2 * k)

theorem schwarzschild_jost_exists (M : ℝ) (hM : 0 < M) (k : ℝ) (hk : 0 < k) (ell : ℕ) :
    Nonempty (SchwarzschildJost M hM k ell) := by
  let V := schwarzschildTortoisePotential M hM ell
  have hp (x : ℝ) : 0 ≤ V x := (schwarzschild_tortoise_potential_pos M hM ell x).le
  have hc : Continuous V := schwarzschild_tortoise_potential_continuous M hM ell
  obtain ⟨hi, hQ⟩ := schwarzschild_tortoise_potential_integral M hM ell
  change Integrable V at hi
  change (∫ y, V y) = schwarzschildPotentialMass M ell at hQ
  obtain ⟨f, hf, hb, hsol, huniq⟩ := outgoing_volterra_solution V k hk hp hc hi
  obtain ⟨hst, hsu⟩ := outgoing_volterra_series hk hp hc hi hf hb hsol
  rw [hQ] at hst
  obtain ⟨hd, hv⟩ := outgoing_volterra_radial_equation hk hp hc hi hf hb hsol
  obtain ⟨a, b, ht, hvt, hb, hvb, hflux, hbound⟩ :=
    outgoing_volterra_scattering hk hp hc hi hf hb hsol
  exact ⟨⟨f, a, b, hsol, huniq, hst, hsu, hd, hv, ht, hvt, hb, hvb, hflux, hQ ▸ hbound⟩⟩

def schwarzschildJost (M : ℝ) (hM : 0 < M) (k : ℝ) (hk : 0 < k) (ell : ℕ) :
    SchwarzschildJost M hM k ell :=
  Classical.choice (schwarzschild_jost_exists M hM k hk ell)

def schwarzschildTransmission (M : ℝ) (hM : 0 < M) (k : ℝ) (hk : 0 < k) (ell : ℕ) : ℝ :=
  Radial.gamma (schwarzschildJost M hM k hk ell).incident

theorem schwarzschild_jost_flux (M : ℝ) (hM : 0 < M) (k : ℝ) (hk : 0 < k) (ell : ℕ) :
    let j := schwarzschildJost M hM k hk ell
    0 < schwarzschildTransmission M hM k hk ell ∧
      schwarzschildTransmission M hM k hk ell ≤ 1 ∧
      schwarzschildTransmission M hM k hk ell +
        Complex.normSq (Radial.reflection j.incident j.reflected) = 1 :=
  ⟨Radial.gamma_pos (schwarzschildJost M hM k hk ell).flux,
    Radial.gamma_le_one (schwarzschildJost M hM k hk ell).flux,
    Radial.flux_conservation (schwarzschildJost M hM k hk ell).flux⟩

/-- Normalize the incident horizon wave to one, keeping the scattering
amplitude that defines the prepared outgoing power. -/
theorem schwarzschild_jost_normalized_wave (M : ℝ) (hM : 0 < M) (k : ℝ) (hk : 0 < k) (ell : ℕ) :
    let j := schwarzschildJost M hM k hk ell
    let t := Radial.transmission j.incident
    let r := Radial.reflection j.incident j.reflected
    let ψ (x : ℝ) := t * j.wave x
    Tendsto (fun x => ψ x - t * outgoingPlaneWave k x) atTop (𝓝 0) ∧
      Tendsto (fun x => ψ x - (outgoingPlaneWave k x + r * outgoingPlaneWave (-k) x))
        atBot (𝓝 0) := by
  dsimp only
  let j := schwarzschildJost M hM k hk ell
  let t := Radial.transmission j.incident
  let r := Radial.reflection j.incident j.reflected
  have hta : t * j.incident = 1 := inv_mul_cancel₀ (Radial.incident_nonzero j.flux)
  have htb : t * j.reflected = r := by
    simp [Radial.transmission, Radial.reflection, t, r, div_eq_mul_inv, mul_comm]
  constructor
  · simpa only [mul_zero, mul_sub] using j.infinity_wave.const_mul t
  · simpa only [mul_zero, mul_sub, mul_add, ← mul_assoc, hta, htb, one_mul] using
      j.horizon_wave.const_mul t

private theorem incident_estimate {Q k q : ℝ} (hQ : 0 ≤ Q) (hQq : Q < q) (hqk : q ≤ k) :
    1 + Q * Real.exp (Q / k) / (2 * k) ≤ 1 + Q / (2 * (q - Q)) := by
  have hk : 0 < k := by linarith
  have hQk : Q < k := hQq.trans_le hqk
  have hgeom := Real.exp_bound_div_one_sub_of_interval (div_nonneg hQ hk.le)
    ((div_lt_one hk).mpr hQk)
  calc
    _ ≤ 1 + Q * (1 / (1 - Q / k)) / (2 * k) := by gcongr
    _ = 1 + Q / (2 * (k - Q)) := by
      have hn : 1 - Q / k ≠ 0 := (sub_pos.mpr ((div_lt_one hk).mpr hQk)).ne'
      field_simp [hk.ne', hn, (sub_pos.mpr hQk).ne']
    _ ≤ _ := by
      gcongr
      exact mul_pos (by norm_num) (sub_pos.mpr hQq)

private theorem gamma_floor {a b : ℂ} {B : ℝ} (ha : ‖a‖ ≤ B)
    (hflux : Complex.normSq a - Complex.normSq b = 1) :
    1 / B ^ 2 ≤ Radial.gamma a := by
  rw [Radial.gamma_inverse, Complex.normSq_eq_norm_sq]
  have ha0 : 0 < ‖a‖ := norm_pos_iff.mpr (Radial.incident_nonzero hflux)
  gcongr

theorem schwarzschild_transmission_enclosures :
    let hM : 0 < (1 : ℝ) := by norm_num
    let hk : 0 < Real.pi / 2 := by positivity
    schwarzschildTransmission 1 hM (Real.pi / 2) hk 0 ∈ Icc (100 / 121) 1 ∧
      schwarzschildTransmission 1 hM (Real.pi / 2) hk 1 ∈ Icc (4 / 49) 1 := by
  dsimp only
  have hpi : (3 / 2 : ℝ) ≤ Real.pi / 2 := by linarith [Real.pi_gt_three]
  let hM : 0 < (1 : ℝ) := by norm_num
  let hk : 0 < Real.pi / 2 := by positivity
  let j0 := schwarzschildJost 1 hM (Real.pi / 2) hk 0
  let j1 := schwarzschildJost 1 hM (Real.pi / 2) hk 1
  have hQ0 : schwarzschildPotentialMass 1 0 = 1 / 4 := by
    norm_num [schwarzschildPotentialMass, Radial.angular]
  have hQ1 : schwarzschildPotentialMass 1 1 = 5 / 4 := by
    norm_num [schwarzschildPotentialMass, Radial.angular]
  have h0 := j0.incident_bound
  have h1 := j1.incident_bound
  rw [hQ0] at h0
  rw [hQ1] at h1
  have h0b : ‖j0.incident‖ ≤ 11 / 10 :=
    (h0.trans (incident_estimate (by norm_num) (by norm_num) hpi)).trans (by norm_num)
  have h1b : ‖j1.incident‖ ≤ 7 / 2 :=
    (h1.trans (incident_estimate (by norm_num) (by norm_num) hpi)).trans (by norm_num)
  exact ⟨⟨by convert gamma_floor h0b j0.flux using 1 <;> norm_num,
      Radial.gamma_le_one j0.flux⟩,
    ⟨by convert gamma_floor h1b j1.flux using 1 <;> norm_num,
      Radial.gamma_le_one j1.flux⟩⟩

/-- The sampled matrix and its uniform phase return use the weights of the
same actual radial solutions at the stated frequency. -/
theorem schwarzschild_jost_band_return (M : ℝ) (hM : 0 < M) (k : ℝ) (hk : 0 < k)
    (f : SmoothSupertranslation) :
    let g0 := schwarzschildTransmission M hM k hk 0
    let g1 := schwarzschildTransmission M hM k hk 1
    (∀ j, (Kernel.sampledKernel g0 g1 (fun i : Edge j => i.val)).PosSemidef) ∧
    TendstoUniformly
      (fun (j : ℕ) (p : Sphere × Sphere) =>
        phaseKernel (Character.frequency j k) (quantizedParameter j
          (smoothToContinuous f)) (Kernel.bandKernel g0 g1) p.1 p.2)
      (fun p => phaseKernel k f.val (Kernel.bandKernel g0 g1) p.1 p.2) atTop := by
  let j0 := schwarzschildJost M hM k hk 0
  let j1 := schwarzschildJost M hM k hk 1
  exact (declared_greybody_return j0.incident j0.reflected j1.incident j1.reflected
    j0.flux j1.flux k f).2.2

#print axioms schwarzschild_tortoise_exterior
#print axioms schwarzschild_tortoise_inverse
#print axioms schwarzschild_tortoise_radius_position
#print axioms schwarzschild_tortoise_radius_derivative
#print axioms schwarzschild_tortoise_potential_integral
#print axioms schwarzschild_jost_exists
#print axioms schwarzschild_jost_flux
#print axioms schwarzschild_jost_normalized_wave
#print axioms schwarzschild_transmission_enclosures
#print axioms schwarzschild_jost_band_return

end SixBirdsBH.SoftHair.Greybody
