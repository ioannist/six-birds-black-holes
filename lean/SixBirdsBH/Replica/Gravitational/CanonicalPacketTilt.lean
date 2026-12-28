import SixBirdsBH.Replica.Gravitational.BohrThermalEmissionContinuumReturn
import SixBirdsBH.Replica.Gravitational.CanonicalPacketFrame
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Integral.Pi

/-! Finite determinant tilt of the canonical packet precursor. -/
noncomputable section
open Matrix MeasureTheory Set
open scoped BigOperators ENNReal

namespace SixBirdsBH.Replica.Gravitational.CanonicalPacketTilt

open CanonicalPacketFrame BohrThermalEmissionContinuumReturn

local notation "ε " σ:arg => ((Equiv.Perm.sign σ : ℤ) : ℝ)

private theorem mixed_determinant_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : Matrix ι ι ℝ) (σ : Equiv.Perm ι) :
    (∑ τ : Equiv.Perm ι, (ε σ * ε τ) * ∏ i, G (σ i) (τ i)) = G.det := by
  rw [← Equiv.sum_comp (Equiv.mulRight σ) (fun τ => (ε σ * ε τ) * ∏ i, G (σ i) (τ i)),
    ← Matrix.det_transpose G, Matrix.det_apply']
  apply Finset.sum_congr rfl
  intro τ _
  change (ε σ * ε (τ*σ)) * (∏ i, G (σ i) (τ (σ i))) =
    ε τ * ∏ i, G i (τ i)
  rw [Equiv.prod_comp σ (fun i => G i (τ i)), Equiv.Perm.sign_mul]
  push_cast
  have hs₀ : (Equiv.Perm.sign σ : ℤˣ) * Equiv.Perm.sign σ = 1 := by
    calc _ = Equiv.Perm.sign σ * Equiv.Perm.sign σ⁻¹ :=
           congrArg (Equiv.Perm.sign σ * ·) (Equiv.Perm.sign_inv σ).symm
         _ = 1 := by rw [← Equiv.Perm.sign_mul, mul_inv_cancel, map_one]
  have hs : (ε σ) * (ε σ) = 1 := by
    have hsI : (Equiv.Perm.sign σ : ℤ) * (Equiv.Perm.sign σ : ℤ) = 1 := by
      simpa only [Units.val_mul, Units.val_one] using congrArg (fun u : ℤˣ => (u : ℤ)) hs₀
    exact_mod_cast hsI
  calc _ = ((ε σ) * (ε σ)) * (ε τ) * (∏ i, G i (τ i)) := by ring
       _ = _ := by rw [hs, one_mul]

/-- Andréief's identity by expanding both determinants and applying Fubini to
each product. The common one-coordinate measure may include an arbitrary tilt. -/
theorem integral_det_mul_det {ι X : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace X]
    (μ : Measure X) [SigmaFinite μ] (f g : ι → X → ℝ)
    (h : ∀ i j, Integrable (fun x => f i x * g j x) μ) :
    (∫ x : ι → X, (Matrix.of fun i j => f i (x j)).det *
        (Matrix.of fun i j => g i (x j)).det ∂(Measure.pi fun _ => μ)) =
      ((Fintype.card ι).factorial : ℝ) * (Matrix.of fun i j => ∫ x, f i x * g j x ∂μ).det := by
  let term (σ τ : Equiv.Perm ι) (x : ι → X) :=
    (ε σ * ε τ) * ∏ i, f (σ i) (x i) * g (τ i) (x i)
  have hi (σ τ : Equiv.Perm ι) : Integrable (term σ τ) (Measure.pi fun _ => μ) :=
    (Integrable.fintype_prod (fun i => h (σ i) (τ i))).const_mul _
  have he (x : ι → X) : (Matrix.of fun i j => f i (x j)).det * (Matrix.of fun i j => g i (x j)).det =
      ∑ σ, ∑ τ, term σ τ x := by
    rw [Matrix.det_apply', Matrix.det_apply', Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro σ _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro τ _
    simp only [term, Matrix.of_apply, Finset.prod_mul_distrib]
    ring
  simp_rw [he]
  rw [integral_finset_sum _ (fun σ _ => integrable_finset_sum _ (fun τ _ => hi σ τ))]
  conv_lhs =>
    enter [2, σ]
    rw [integral_finset_sum _ (fun τ _ => hi σ τ)]
  have integrate (σ τ : Equiv.Perm ι) :
      (∫ x : ι → X, term σ τ x ∂(Measure.pi fun _ => μ)) =
        (ε σ * ε τ) * ∏ i, ∫ x, f (σ i) x * g (τ i) x ∂μ := by
    simp only [term, integral_const_mul]
    congr 1
    exact integral_fintype_prod_eq_prod (μ := fun _ => μ) (fun i y => f (σ i) y * g (τ i) y)
  simp_rw [integrate]
  let G : Matrix ι ι ℝ := Matrix.of fun i j => ∫ x, f i x * g j x ∂μ
  change (∑ σ, ∑ τ, (ε σ * ε τ) * ∏ i, G (σ i) (τ i)) =
    ((Fintype.card ι).factorial : ℝ) * G.det
  simp_rw [mixed_determinant_sum G]
  simp [Fintype.card_perm, nsmul_eq_mul]

def wall (q : ℝ) : Set ℝ :=
  Icc (-(bohrRawWallScale q * bohrRawWallFactor q)) (bohrRawWallScale q * bohrRawWallFactor q)

def physicalEnergy (q x : ℝ) : ℝ :=
  (bohrRawWallScale q-x)/(bohrRawWallScale q*(-Real.log q)^2)

def packetTest (q : ℝ) (t : Fin 8 → ℝ) (x : ℝ) : ℝ :=
  ∑ j, t j * (amplitude j (physicalEnergy q x))^2

private theorem packet_test_continuous (q : ℝ) (t : Fin 8 → ℝ) :
    Continuous (packetTest q t) := by
  apply continuous_finset_sum _
  intro j _
  have h : Continuous (fun x => scaled j (physicalEnergy q x)) := by
    unfold scaled physicalEnergy
    fun_prop
  have hg : Continuous expNegInvGlue := (expNegInvGlue.contDiff (n := 1)).continuous
  unfold amplitude bump
  exact continuous_const.mul (((hg.comp
    (continuous_const.sub (h.pow 2))).div_const _).pow 2)

def tiltedWeight (q : ℝ) (M : ℕ) (t : Fin 8 → ℝ) (x : ℝ) : ℝ :=
  Real.exp (-(M : ℝ)*bohrRawPotential q x+packetTest q t x)

def hankel (q : ℝ) (M : ℕ) (t : Fin 8 → ℝ) : Matrix (Fin M) (Fin M) ℝ :=
  Matrix.of fun i j => ∫ x in wall q, x^(i.val+j.val) * tiltedWeight q M t x

def tiltedDensity (q : ℝ) (M : ℕ) (t : Fin 8 → ℝ) (x : Fin M → ℝ) : ℝ :=
  (Matrix.vandermonde x).det^2 * ∏ i, tiltedWeight q M t (x i)

private theorem density_eq_two_dets (q : ℝ) (M : ℕ) (t : Fin 8 → ℝ) (x : Fin M → ℝ) :
    tiltedDensity q M t x = (Matrix.of fun (i j : Fin M) =>
        (x j)^i.val * tiltedWeight q M t (x j)).det *
      (Matrix.of fun (i j : Fin M) => (x j)^i.val).det := by
  have hb : (Matrix.of fun (i j : Fin M) => (x j)^i.val) = (Matrix.vandermonde x)ᵀ := by
    ext i j
    rfl
  have ha : (Matrix.of fun (i j : Fin M) => (x j)^i.val * tiltedWeight q M t (x j)) =
      (Matrix.vandermonde x)ᵀ * Matrix.diagonal (fun j => tiltedWeight q M t (x j)) := by
    ext i j
    simp [Matrix.mul_diagonal, Matrix.vandermonde_apply]
  rw [ha,hb,Matrix.det_mul,Matrix.det_transpose,Matrix.det_diagonal,tiltedDensity]
  ring

/-- Exact finite partition function with the actual eight compact packet tests.
The physical map, weight and exterior walls are unchanged by the tilt. -/
theorem finite_native_wall_tilt {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (M : ℕ) (t : Fin 8 → ℝ) :
    (∫ x : Fin M → ℝ in Set.univ.pi (fun _ => wall q), tiltedDensity q M t x) =
      (M.factorial : ℝ) * (hankel q M t).det := by
  have hv : Continuous (bohrRawPotential q) := (bohr_raw_potential_contDiff_four hq0 hq1).continuous
  have hw : Continuous (tiltedWeight q M t) :=
    Real.continuous_exp.comp ((continuous_const.mul hv).add (packet_test_continuous q t))
  rw [volume_pi, Measure.restrict_pi_pi]
  simp_rw [density_eq_two_dets]
  have h (i j : Fin M) : IntegrableOn
      (fun x : ℝ => (x^i.val * tiltedWeight q M t x) * x^j.val) (wall q) :=
    (((continuous_id.pow i.val).mul hw).mul (continuous_id.pow j.val)).integrableOn_Icc
  rw [integral_det_mul_det _ _ _ h, Fintype.card_fin]
  congr 1
  apply congrArg Matrix.det
  ext i j
  unfold hankel
  simp only [Matrix.of_apply]
  apply integral_congr_ae
  filter_upwards with x
  rw [pow_add]
  ring

/-- The exact moment-generating quotient of the finite native-wall β=2
gas. Andréief cancels the factorial with the same un-tilted normalizer. -/
theorem finite_native_wall_packet_mgf {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (M : ℕ) (t : Fin 8 → ℝ) :
    let box : Set (Fin M → ℝ) := Set.univ.pi fun _ => wall q
    (∫ x in box, Real.exp (∑ j, t j * ∑ i, (amplitude j (physicalEnergy q (x i)))^2) *
      tiltedDensity q M 0 x) / (∫ x in box, tiltedDensity q M 0 x) =
      (hankel q M t).det / (hankel q M 0).det := by
  dsimp only
  have ht (x : Fin M → ℝ) :
      Real.exp (∑ j, t j * ∑ i, (amplitude j (physicalEnergy q (x i)))^2) *
        tiltedDensity q M 0 x = tiltedDensity q M t x := by
    have hsum : (∑ j, t j * ∑ i, (amplitude j (physicalEnergy q (x i)))^2) =
        ∑ i, packetTest q t (x i) := by
      simp_rw [Finset.mul_sum, packetTest]
      exact Finset.sum_comm
    rw [hsum]
    rw [Real.exp_sum]
    unfold tiltedDensity
    rw [mul_left_comm, ← Finset.prod_mul_distrib]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    unfold tiltedWeight packetTest
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, ← Real.exp_add]
    rw [add_comm]
  simp_rw [ht,finite_native_wall_tilt hq0 hq1]
  exact mul_div_mul_left _ _ (by positivity : 0 < (M.factorial : ℝ)).ne'

private theorem base_density_nonneg (q : ℝ) (M : ℕ) (x : Fin M → ℝ) :
    0 ≤ tiltedDensity q M 0 x := by
  unfold tiltedDensity tiltedWeight
  positivity

private theorem base_density_continuous {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (M : ℕ) :
    Continuous (tiltedDensity q M 0) := by
  have hv : Continuous (bohrRawPotential q) := (bohr_raw_potential_contDiff_four hq0 hq1).continuous
  have hw : Continuous (tiltedWeight q M 0) :=
    Real.continuous_exp.comp ((continuous_const.mul hv).add (packet_test_continuous q 0))
  have hdet : Continuous (fun x : Fin M → ℝ => (Matrix.vandermonde x).det) := by
    apply Continuous.matrix_det
    apply continuous_matrix
    intro i j
    exact (continuous_apply i).pow j.val
  exact (hdet.pow 2).mul (continuous_finset_prod _ fun i _ => hw.comp (continuous_apply i))

private def box (q : ℝ) (M : ℕ) : Set (Fin M → ℝ) := Set.univ.pi fun _ => wall q

private theorem base_density_integrable {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (M : ℕ) :
    IntegrableOn (tiltedDensity q M 0) (box q M) := by
  apply (base_density_continuous hq0 hq1 M).continuousOn.integrableOn_compact
  have hbox : box q M = Icc (fun _ => -(bohrRawWallScale q * bohrRawWallFactor q))
      (fun _ => bohrRawWallScale q * bohrRawWallFactor q) := by
    ext x
    simp only [box, Set.mem_univ_pi, wall, mem_Icc, Pi.le_def, forall_and]
  rw [hbox]
  exact isCompact_Icc

private theorem base_density_on_ordered (q : ℝ) (M : ℕ) (x : Fin M → ℝ) (hx : StrictMono x) :
    tiltedDensity q M 0 x = bohrRawDensityWeight (bohrRawPotential q) x := by
  unfold tiltedDensity bohrRawDensityWeight tiltedWeight packetTest
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, ← Real.exp_sum,
    ← Finset.mul_sum]
  rw [mul_comm, bohr_raw_vandermonde_ordered x hx, Matrix.det_vandermonde, ← Finset.prod_pow]
  congr 1
  rw [Finset.prod_filter]
  conv_rhs =>
    rw [← Finset.univ_product_univ, Finset.prod_product' _ _
      (fun i j : Fin M => if i < j then (x j-x i)^2 else 1)]
  apply Finset.prod_congr rfl
  intro i _
  rw [← Finset.prod_pow, ← Finset.prod_filter]
  congr 1
  ext j
  simp

private theorem native_wall_mass_positive {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {M : ℕ} (hM : 0 < M) : 0 < ∫ x in box q M, tiltedDensity q M 0 x := by
  let b := bohrRawWallScale q * bohrRawWallFactor q
  have hb : 0 < b := mul_pos (div_pos (by norm_num) (Real.sqrt_pos.mpr (sub_pos.mpr hq1)))
    (zero_lt_one.trans_le (bohr_raw_wall_factor_ge_one q))
  have hlow := bohr_raw_partition_lower hM (bohrRawPotential q) (show -b < b by linarith)
    (fun x hx => (abs_le.mp (bohr_raw_potential_wall_bound hq0 hq1 (abs_le.mpr hx))).2)
  have hpos : 0 < bohrRawPartition M (bohrRawPotential q) (-b) b := by
    refine (ENNReal.ofReal_pos.mpr ?_).trans_le hlow
    have hlen : 0 < b - -b := by linarith
    positivity
  apply ENNReal.ofReal_pos.mp
  rw [ofReal_integral_eq_lintegral_ofReal (base_density_integrable hq0 hq1 M)
    (ae_of_all _ (base_density_nonneg q M))]
  refine hpos.trans_le ?_
  unfold bohrRawPartition
  have hset : bohrOrderedSpectrum M (-b) b ⊆ box q M := by
    intro x hx
    exact Set.mem_univ_pi.mpr hx.2
  refine (le_of_eq ?_).trans (lintegral_mono' (Measure.restrict_mono hset le_rfl) le_rfl)
  apply setLIntegral_congr_fun (bohrOrderedSpectrum_measurable M (-b) b)
  intro x hx
  exact congrArg ENNReal.ofReal (base_density_on_ordered _ _ _ hx.1).symm

/-- Normalized finite native-wall law on the whole hard box. -/
def nativeWallLaw (q : ℝ) (M : ℕ) : Measure (Fin M → ℝ) :=
  (ENNReal.ofReal (∫ x in box q M, tiltedDensity q M 0 x))⁻¹ •
    (volume.restrict (box q M)).withDensity (fun x => ENNReal.ofReal (tiltedDensity q M 0 x))

theorem native_wall_probability {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {M : ℕ} (hM : 0 < M) :
    IsProbabilityMeasure (nativeWallLaw q M) := by
  have h := native_wall_mass_positive hq0 hq1 hM
  refine ⟨?_⟩
  rw [nativeWallLaw, Measure.smul_apply, smul_eq_mul, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, ← ofReal_integral_eq_lintegral_ofReal (base_density_integrable hq0 hq1 M)
      (ae_of_all _ (base_density_nonneg q M)), ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr h).ne' ENNReal.ofReal_ne_top]

/-- The determinant quotient is the actual joint transform of the single
finite source, on the same weights used to construct the receiver frame. -/
theorem native_wall_packet_transform {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {M : ℕ} (hM : 0 < M) (κ : ℝ) (t : Fin 8 → ℝ) :
    (∫ x, Real.exp (∑ j, t j * weights κ ⟨M, physicalEnergy q ∘ x⟩ j) ∂(nativeWallLaw q M)) =
      (hankel q M (fun j => t j*κ⁻¹)).det / (hankel q M 0).det := by
  rw [nativeWallLaw, integral_smul_measure,
    integral_withDensity_eq_integral_toReal_smul ((base_density_continuous hq0 hq1 M).measurable.ennreal_ofReal)
      (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)),
    ENNReal.toReal_inv, ENNReal.toReal_ofReal (native_wall_mass_positive hq0 hq1 hM).le]
  simp_rw [ENNReal.toReal_ofReal (base_density_nonneg q M _), smul_eq_mul]
  rw [mul_comm, ← div_eq_mul_inv]
  have hswap (x : Fin M → ℝ) : tiltedDensity q M 0 x *
      Real.exp (∑ j, t j * weights κ ⟨M, physicalEnergy q ∘ x⟩ j) =
      Real.exp (∑ j, (t j*κ⁻¹) * ∑ i, (amplitude j (physicalEnergy q (x i)))^2) *
        tiltedDensity q M 0 x := by
    simp only [weights, Function.comp_apply, mul_assoc]
    exact mul_comm _ _
  simp_rw [hswap]
  exact finite_native_wall_packet_mgf hq0 hq1 M (fun j => t j*κ⁻¹)

def nativeIntensity (q : ℝ) (M : ℕ) : ℝ :=
  2 * M * (-Real.log q) * (canonicalHeatPochhammer (-Real.log q))^3 * (1-q)^2

theorem native_intensity_positive {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {M : ℕ} (hM : 0 < M) :
    0 < nativeIntensity q M := by
  have hl := neg_pos.mpr (Real.log_neg hq0 hq1)
  have hp := (canonical_heat_pochhammer_range (-Real.log q) hl).1
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hq : 0 < 1-q := sub_pos.mpr hq1
  unfold nativeIntensity
  positivity

private theorem amplitude_zero_of_nonpos (j : Fin 8) {E : ℝ} (hE : E ≤ 0) :
    amplitude j E = 0 := by
  have hs : scaled j E ≤ -2 := by
    unfold scaled
    norm_num
    linarith [Nat.cast_nonneg (α := ℝ) j.val]
  have h : 0 ≤ scaled j E ^ 2 - 1 := by nlinarith [sq_nonneg (scaled j E+2)]
  unfold amplitude bump
  rw [expNegInvGlue.zero_of_nonpos (by linarith),zero_div]

private theorem amplitude_clip (j : Fin 8) (E : ℝ) :
    amplitude j (max 0 E) = amplitude j E := by
  rcases le_total 0 E with h | h
  · rw [max_eq_right h]
  · rw [max_eq_left h, amplitude_zero_of_nonpos j le_rfl, amplitude_zero_of_nonpos j h]

private theorem hankel_base_det_pos {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {M : ℕ} (hM : 0 < M) :
    0 < (hankel q M 0).det := by
  have hp := native_wall_mass_positive hq0 hq1 hM
  change 0 < ∫ x : Fin M → ℝ in Set.univ.pi (fun _ => wall q), tiltedDensity q M 0 x at hp
  rw [finite_native_wall_tilt hq0 hq1] at hp
  exact pos_of_mul_pos_right hp (by positivity)

/-- Finite-rank determinant for the actual clipped canonical packet list.
The middle determinant is written in the nonorthonormal monomial basis. -/
theorem native_wall_scaled_packet_transform {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {M : ℕ} (hM : 0 < M) (t : Fin 8 → ℝ) :
    let κ := nativeIntensity q M
    let H := hankel q M 0
    let G := hankel q M (fun j => t j*κ⁻¹)
    (∫ x, Real.exp (∑ j, t j * weights κ ⟨M, fun i => max 0 (physicalEnergy q (x i))⟩ j)
        ∂(nativeWallLaw q M)) = (1 + H⁻¹*(G-H)).det := by
  intro κ H G
  have hdet : IsUnit H.det := isUnit_iff_ne_zero.mpr (hankel_base_det_pos hq0 hq1 hM).ne'
  have hmat : 1 + H⁻¹*(G-H) = H⁻¹*G := by
    rw [Matrix.mul_sub, Matrix.nonsing_inv_mul _ hdet]
    abel
  rw [hmat,Matrix.det_mul,Matrix.det_nonsing_inv, Ring.inverse_eq_inv, mul_comm H.det⁻¹, ← div_eq_mul_inv]
  simpa only [weights, amplitude_clip, Function.comp_apply, H, G] using
    native_wall_packet_transform hq0 hq1 hM κ t

#print axioms integral_det_mul_det
#print axioms finite_native_wall_tilt
#print axioms finite_native_wall_packet_mgf
#print axioms native_wall_probability
#print axioms native_wall_packet_transform
#print axioms native_wall_scaled_packet_transform

end SixBirdsBH.Replica.Gravitational.CanonicalPacketTilt
