import SixBirdsBH.Closure.Approximate.MeckesConcentration
import SixBirdsBH.Limits.Hiddenness.NativeGapMomentReturn
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.Gamma

/-! The centred moment of the actual cut purity for any input density.
The exponential tail is integrated at the desired order before the
finite-word comparison. All widths, cuts and positive moment orders are uniform. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Matrix.Norms.L2Operator ENNReal Topology
namespace SixBirdsBH.Limits.Hiddenness.HaarPurityConcentration
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Replica.Scrambling
open SixBirdsBH.Closure.Approximate.MeckesConcentration
open SixBirdsBH.Closure.Approximate.SelectedEarlyEstimate
open SixBirdsBH.Limits.NativeMomentPurity

local instance matrixMeas (I : Type) [Fintype I] [DecidableEq I] :
    MeasurableSpace (CMatrix I I) := borel _
local instance matrixBorel (I : Type) [Fintype I] [DecidableEq I] :
    BorelSpace (CMatrix I I) := ⟨rfl⟩
variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
local instance haarProb : IsProbabilityMeasure (frameHaar (I := I)) := isProbabilityMeasure_frameHaar

private theorem upper_tail (published : MeckesMeckesCor17)
    (F : Matrix.unitaryGroup I ℂ → ℝ)
    (hLip : ∀ U V, |F V - F U| ≤ 4 * hsNorm (V.val-U.val)) {t : ℝ} (ht : 0 < t) :
    (frameHaar (I := I)).real {u | (∫ x, F x ∂frameHaar) + t ≤ F u} ≤
      Real.exp (-(Fintype.card I : ℝ)/192 * t^2) := by
  let μ := frameHaar (I := I)
  have h := published Unit (fun _ => I) (Matrix.unitaryGroup I ℂ) μ (fun _ => id)
    (fun _ => MeasurePreserving.id μ) iIndepFun.of_subsingleton (fun u => F (u ())) 4
    (by norm_num) (by
      intro u v
      have hn : 0 ≤ hsNorm ((v ()).val - (u ()).val) := by
        open scoped Matrix.Norms.Frobenius in exact norm_nonneg _
      simpa [Real.sqrt_sq hn] using hLip (u ()) (v ())) t ht
  norm_num [μ, Finset.inf'_const] at h
  convert h using 2; ring

private theorem two_sided_tail (published : MeckesMeckesCor17)
    (F : Matrix.unitaryGroup I ℂ → ℝ)
    (hLip : ∀ U V, |F V - F U| ≤ 4 * hsNorm (V.val-U.val)) {t : ℝ} (ht : 0 < t) :
    (frameHaar (I := I)).real {u | t ≤ |F u - ∫ x, F x ∂frameHaar|} ≤
      2 * Real.exp (-(Fintype.card I : ℝ)/192 * t^2) := by
  let μ := frameHaar (I := I)
  let m := ∫ x, F x ∂μ
  have up := upper_tail published F hLip ht
  have down := upper_tail published (fun u => -F u) (fun u v => by
    rw [show -F v - -F u = -(F v - F u) by ring, abs_neg]
    exact hLip u v) ht
  rw [integral_neg] at down
  calc
    _ ≤ μ.real ({u | m+t ≤ F u} ∪ {u | -m+t ≤ -F u}) := by
      refine measureReal_mono ?_ (measure_ne_top μ _)
      intro u hu
      change t ≤ |F u-m| at hu
      change m+t ≤ F u ∨ -m+t ≤ -F u
      rcases le_abs.mp hu with left | right
      · left; linarith
      · right; linarith
    _ ≤ _ := (measureReal_union_le _ _).trans ((add_le_add up down).trans_eq (two_mul _).symm)

private theorem integrated_tail {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (Y : Ω → ℝ) (hY : ∀ u, 0 ≤ Y u) {K : ℝ} (hK : 0 < K) {s : ℕ} (hs : 0 < s)
    (hi : Integrable (fun u => (Y u)^(2*s)) μ)
    (tail : ∀ t > 0, μ.real {u | t ≤ Y u} ≤ 2*Real.exp (-K*t^2)) :
    ∫ u, (Y u)^(2*s) ∂μ ≤ 2 * s.factorial * (1/K)^s := by
  let p := (s:ℝ)⁻¹
  have hs' : (0:ℝ) < s := by exact_mod_cast hs
  have hp : 0 < p := inv_pos.mpr hs'
  have eval := integral_exp_neg_mul_rpow hp hK
  have eval' : (∫ t in Ioi (0:ℝ), Real.exp (-K * t^p)) = (1/K)^s * s.factorial := by
    rw [eval]
    simp [p, one_div, Real.Gamma_nat_eq_factorial, Real.rpow_neg hK.le, inv_pow]
  have hiG : IntegrableOn (fun t : ℝ => Real.exp (-K*t^p)) (Ioi 0) := by
    by_contra hn
    rw [integral_undef hn] at eval'
    have hpos : 0 < (1/K)^s * (s.factorial : ℝ) := by positivity
    linarith
  rw [hi.integral_eq_integral_meas_le (ae_of_all _ (fun u => pow_nonneg (hY u) _))]
  calc
    _ ≤ ∫ t in Ioi (0:ℝ), 2 * Real.exp (-K * t^p) := by
      apply integral_mono_of_nonneg (ae_of_all _ (fun _ => measureReal_nonneg)) (hiG.const_mul 2)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht' : 0 < t := ht
      let z := t ^ ((2*s:ℕ):ℝ)⁻¹
      have hz : 0 < z := Real.rpow_pos_of_pos ht' _
      have h2s : (0:ℝ) < ((2*s:ℕ):ℝ) := by positivity
      have inc : {u | t ≤ (Y u)^(2*s)} ⊆ {u | z ≤ Y u} := by
        intro u hu
        apply (Real.rpow_inv_le_iff_of_pos ht'.le (hY u) h2s).mpr
        rw [Real.rpow_natCast]
        exact hu
      have zsq : z^2 = t^p := by
        rw [show z^2 = z^(2:ℝ) by norm_num, ← Real.rpow_mul ht'.le]
        congr 1
        dsimp [p]; push_cast; field_simp
      simpa [zsq] using (measureReal_mono inc (measure_ne_top μ _)).trans (tail z hz)
    _ = _ := by rw [integral_const_mul, eval']; ring

/-- At every physical cut the actual Haar-centred moment has Gaussian scaling,
including for the mixed formation-conditioned diary. -/
theorem haar_cut_centered_moment (published : MeckesMeckesCor17)
    {W R H : Type} [Fintype W] [DecidableEq W] [Nonempty W]
    [Fintype R] [DecidableEq R] [Fintype H] [DecidableEq H]
    (cut : W ≃ R ⊕ H) (ρ : Density (Basis W)) {r : ℝ} (hr : 0 < r)
    (hρ : purity ρ = 1/r) {s : ℕ} (hs : 0 < s) :
    NativeGapMomentReturn.haarCenteredPurityMoment cut ρ
      (invariantPurity (Fintype.card (Basis R)) (Fintype.card (Basis H)) r) s ≤
        2 * s.factorial * (192 / (Fintype.card (Basis W) : ℝ))^s := by
  let F := encodedCutPurity cut ρ
  let μ := frameHaar (I := Basis W)
  let m := ∫ x, F x ∂μ
  have mean := haar_cut_rankr_purity_mean cut ρ r hr hρ
  change m = _ at mean
  have lip := encoded_cut_purity_lipschitz cut ρ
  letI : CompactSpace (Matrix.unitaryGroup (Basis W) ℂ) := matrixUnitary_compact
  have hint : Integrable (fun u => |F u - m|^(2*s)) μ :=
    ((lip.1.continuous.sub continuous_const).abs.pow _).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hD : 0 < (Fintype.card (Basis W):ℝ) := by exact_mod_cast Fintype.card_pos
  have htail := integrated_tail μ (fun u => |F u-m|) (fun _ => abs_nonneg _)
    (div_pos hD (by norm_num : (0:ℝ)<192)) hs hint
    (fun t ht => by simpa [neg_div] using two_sided_tail published F lip.2 ht)
  rw [← mean]
  change (∫ u, |F u-m|^(2*s) ∂μ) ≤ _
  simpa [one_div] using htail

/-- The selected Meckes concentration constant pays the native proof's
published numerical budget C₁ = 2/(9π³), at every moment order. -/
theorem native_haar_budget {D : ℝ} (hD : 0 < D) (s : ℕ) :
    2 * (s.factorial : ℝ) * (192 / D)^s ≤
      4 * (16 * s / ((2/(9*Real.pi^3))*D))^s := by
  have hπ : 3 < Real.pi := Real.pi_gt_three
  have hπ3 : (3:ℝ)^3 ≤ Real.pi^3 := pow_le_pow_left₀ (by norm_num) hπ.le 3
  have hp : 0 < Real.pi := Real.pi_pos
  have base : (s:ℝ) * (192/D) ≤ 16*s / ((2/(9*Real.pi^3))*D) := by
    have hc : (192:ℝ) ≤ 16 / (2/(9*Real.pi^3)) := by
      field_simp
      linarith
    have h := mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ (s:ℝ)/D)
    convert h using 1 <;> field_simp
  have fac : (s.factorial:ℝ) ≤ (s:ℝ)^s := by exact_mod_cast s.factorial_le_pow
  calc
    _ ≤ 2 * ((s:ℝ) * (192/D))^s := by
      rw [mul_pow, ← mul_assoc]
      gcongr
    _ ≤ 2 * (16*s/((2/(9*Real.pi^3))*D))^s := by gcongr
    _ ≤ _ := by gcongr; norm_num

section Preparations
open SixBirdsBH.Limits.UniformPurity SixBirdsBH.Prediction
variable {D F Z R H : Type} [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]
  [Fintype Z] [DecidableEq Z] [Fintype R] [DecidableEq R] [Fintype H] [DecidableEq H]
  [Nonempty (ClassicalWires D F Z)]

/-- Both original catalogue laws use the same physical width and cut. Each
formation is fixed before tracing its preparation. -/
theorem catalogue_haar_moments (published : MeckesMeckesCor17)
    (cut : ClassicalWires D F Z ≃ R ⊕ H) (d : D → Bool) (f : F → Bool)
    {s : ℕ} (hs : 0 < s) :
    let M := 2 * (s.factorial : ℝ) * (192 / (Fintype.card (Basis (ClassicalWires D F Z)) : ℝ))^s
    let mean := invariantPurity (Fintype.card (Basis R)) (Fintype.card (Basis H))
    NativeGapMomentReturn.haarCenteredPurityMoment cut
      (classicalScheduleInitial (Z := Z) d f).marginalRight (mean 1) s ≤ M ∧
    NativeGapMomentReturn.haarCenteredPurityMoment cut
      (quantumScheduleInitial (D := D) (Z := Z) f).marginalRight
        (mean (Fintype.card (Basis D))) s ≤ M := by
  constructor
  · apply haar_cut_centered_moment published cut _ (by norm_num : (0:ℝ) < 1) _ hs
    simpa using classical_original_physical_purity (Z := Z) d f
  · apply haar_cut_centered_moment published cut _ _ _ hs
    · exact_mod_cast Fintype.card_pos (α := Basis D)
    · simpa only [one_div] using quantum_original_physical_purity (D := D) (Z := Z) f

end Preparations

/-- At the ceiling in equation (1) the native comparison error is at most
the specified tolerance. The alphabet contains exactly N(N+2) letters. -/
theorem design_length_error {N L : ℕ} (hN : 0 < N) {γ η : ℝ} (hγ : 0 < γ) (hη : 0 < η)
    (hL : ⌈(4 * ((N * (N+2) : ℕ) : ℝ)^2 / γ) * Real.log (1/η)⌉₊ ≤ L) :
    Real.exp (-γ * L / (4 * ((N * (N+2) : ℕ) : ℝ)^2)) ≤ η := by
  have ha : (0 : ℝ) < 4 * ((N * (N+2) : ℕ) : ℝ)^2 := by positivity
  have len := (Nat.le_ceil _).trans (Nat.cast_le.mpr hL)
  rw [← Real.exp_log hη]
  apply Real.exp_le_exp.mpr
  rw [div_le_iff₀ ha]
  rw [one_div, Real.log_inv] at len
  have := mul_le_mul_of_nonneg_right len hγ.le
  field_simp [hγ.ne'] at this
  linarith

/-- With the specific tolerance of the native catalogue, the design-error
contribution to the per-cell Markov bound is at most 2^(-4N). -/
theorem design_error_per_cell {N L : ℕ} (hN : 0 < N) {γ δ : ℝ} (hγ : 0 < γ) (hδ : 0 < δ)
    (hL : let D := (2:ℝ)^N
          let η := (1 / (2:ℝ)^(4*N)) * (δ / (4*D^2))^(2*N)
          ⌈(4 * ((N * (N+2) : ℕ) : ℝ)^2 / γ) * Real.log (1/η)⌉₊ ≤ L) :
    Real.exp (-γ * L / (4 * ((N * (N+2) : ℕ) : ℝ)^2)) *
      (4 * ((2:ℝ)^N)^2 / δ)^(2*N) ≤ 1 / (2:ℝ)^(4*N) := by
  let D := (2:ℝ)^N
  let η := (1 / (2:ℝ)^(4*N)) * (δ / (4*D^2))^(2*N)
  have he : 0 < η := by dsimp [η, D]; positivity
  have bound := design_length_error hN hγ he hL
  have hD : 0 < D := by positivity
  apply (mul_le_mul_of_nonneg_right bound (by positivity : 0 ≤ (4 * D^2 / δ)^(2*N))).trans_eq
  dsimp only [η]
  rw [mul_assoc, ← mul_pow]
  field_simp [hD.ne', hδ.ne']
  simp

#print axioms native_haar_budget
#print axioms catalogue_haar_moments
#print axioms design_length_error
#print axioms design_error_per_cell
#print axioms haar_cut_centered_moment
end SixBirdsBH.Limits.Hiddenness.HaarPurityConcentration
