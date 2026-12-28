import SixBirdsBH.Replica.Gravitational.WallChartFullPackage
import SixBirdsBH.Replica.Gravitational.BohrClockCoupling

/-!
# Physical Emitter Joint Source, Dressing Orientation Symmetry, and Fourth Moments

Packages the selected physical source draw `(X, U₀, perm, V, Z_pair, Z_diag, ζ)` as an exact
finite permutation mixture on the common non-dependent space `(Fin D → ℝ) × Matrix (Fin D) (Fin D) ℂ`
carrying the transported spectrum `w` and dressed coupling `O = selectedBohrCoupling q (G ∘ fullPhysMat)`.

Establishes:
1. Chamber square-root identity `nativeGKernel lam x y ^ 2 = bohrMehlerKernel lam x y` and
   uniform chamber ceiling from `patch_matches` and `patch_pos` (no unearned extension).
2. Exact physical dressing orientation symmetry `pairAmp ... q p = pairAmp ... p q` on the same
   Gaussian draw `Z_pair` (via `d ↦ b - d` reflection in `angular` and `SoftClock.factor_cov`),
   and off-diagonal `blockFrameConj` intensity identification with `Joint.intensity`.
3. Measurable Gibbs density `gibbsDensity` with exact normalization `D * sample w (thermal p lam)`.
4. Finite permutation mixture `emitterLaw` with exact integral identity, and uniform entrywise
   fourth-moment bounds yielding fixed-`D` `MemLp O 4` for the retained-radiation clock theorem.
-/

noncomputable section

namespace SixBirdsBH.Replica.Gravitational.WallChart

open Classical Matrix Filter MeasureTheory MeasureTheory.Measure Set Real ProbabilityTheory
open SixBirdsBH.Replica.Scrambling SixBirdsBH.Replica.Gravitational SixBirdsQGGR
open SixBirdsBH.Replica.Gravitational.WallInverse
open SixBirdsBH.Replica.Gravitational.WallFactory
open SixBirdsBH.Replica.Gravitational.WallCoarse
open BohrSpectralQuantiles BohrBeyEquilibrium BohrThermalEmissionContinuumReturn
open scoped BigOperators ENNReal NNReal Topology ComplexConjugate ComplexOrder Matrix Matrix.Norms.L2Operator

set_option maxHeartbeats 1000000

private local instance instMeasurableSpaceMatrixComplex_emitterSource {I : Type*} :
    MeasurableSpace (Matrix I I ℂ) := borel _
private local instance instBorelSpaceMatrixComplex_emitterSource {I : Type*} :
    BorelSpace (Matrix I I ℂ) := ⟨rfl⟩
private local instance instCompactSpaceUnitaryGroup_emitterSource {I : Type*} [Fintype I] [DecidableEq I] :
    CompactSpace (Matrix.unitaryGroup I ℂ) := matrixUnitary_compact
private local instance instIsProbFrameHaar_emitterSource {I : Type*} [Fintype I] [DecidableEq I] :
    IsProbabilityMeasure (frameHaar (I := I)) := isProbabilityMeasure_frameHaar
private local instance instMeasurableSpacePerm_emitterSource {D : ℕ} :
    MeasurableSpace (Equiv.Perm (Fin D)) := ⊤
private local instance instMeasurableSingletonPerm_emitterSource {D : ℕ} :
    MeasurableSingletonClass (Equiv.Perm (Fin D)) := ⟨fun _ => trivial⟩

/-! ### Section 1: Chamber Kernel Identities and Gibbs Density -/

section ChamberAndGibbs

theorem bohrMehlerKernel_symm_eq (lam x y : ℝ) :
    bohrMehlerKernel lam x y = bohrMehlerKernel lam y x := by
  unfold bohrMehlerKernel bohrMehlerDenomFactor
  dsimp only
  congr 1; congr 1; funext j; ring

theorem bohrMehlerKernel_chamber_pos {lam x y : ℝ} (hl : 0 < lam)
    (hx : |x| ≤ chamber lam) (hy : |y| ≤ chamber lam) :
    0 < bohrMehlerKernel lam x y := by
  rw [← patch_matches hl (hx.trans (chamber_fits lam)) (hy.trans (chamber_fits lam))]
  exact patch_pos hl x y

/-- Exact square-root identity `G(x, y)² = K(x, y)` on the full chamber box `[-chamber lam, chamber lam]²`,
proved via `patch_matches` and `patch_pos`. -/
theorem nativeGKernel_sq_chamber {lam x y : ℝ} (hl : 0 < lam)
    (hx : |x| ≤ chamber lam) (hy : |y| ≤ chamber lam) :
    nativeGKernel lam x y ^ 2 = bohrMehlerKernel lam x y :=
  Real.sq_sqrt (bohrMehlerKernel_chamber_pos hl hx hy).le

/-- Uniform upper bound `0 ≤ nativeGKernel lam x y ≤ M_G` on `[-chamber lam, chamber lam]²`. -/
theorem emitterGKernel_chamber_bound {lam : ℝ} (hl : 0 < lam) :
    ∃ M_G : ℝ, 0 < M_G ∧ ∀ x y : ℝ, |x| ≤ chamber lam → |y| ≤ chamber lam →
      0 ≤ nativeGKernel lam x y ∧ nativeGKernel lam x y ≤ M_G := by
  obtain ⟨M_G, hMG, h⟩ := nativeGKernel_chamber_bound hl
  exact ⟨M_G, hMG, fun x y hx hy => ⟨Real.sqrt_nonneg _, (le_abs_self _).trans (h x y hx hy)⟩⟩

/-- Gibbs population with exact denominator `D * sample w (thermal p lam)`. -/
def gibbsPop (p : Tags) (lam : ℝ) {D : ℕ} (w : Fin D → ℝ) (i : Fin D) : ℝ :=
  thermal p lam (w i) / ((D : ℝ) * WallInverse.sample w (thermal p lam))

theorem gibbsPop_denom_eq (p : Tags) (lam : ℝ) {D : ℕ} (hD : 0 < D) (w : Fin D → ℝ) :
    (D : ℝ) * WallInverse.sample w (thermal p lam) = ∑ j : Fin D, thermal p lam (w j) := by
  have hDp : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  unfold WallInverse.sample
  rw [mul_inv_cancel_left₀ hDp]

theorem gibbsPop_denom_pos (p : Tags) (lam : ℝ) {D : ℕ} (hD : 0 < D) (w : Fin D → ℝ) :
    0 < (D : ℝ) * WallInverse.sample w (thermal p lam) := by
  rw [gibbsPop_denom_eq p lam hD w]
  haveI : Nonempty (Fin D) := ⟨⟨0, hD⟩⟩
  exact Finset.sum_pos (fun j _ => thermal_pos p lam (w j)) Finset.univ_nonempty

theorem gibbsPop_nonneg (p : Tags) (lam : ℝ) {D : ℕ} (hD : 0 < D) (w : Fin D → ℝ) (i : Fin D) :
    0 ≤ gibbsPop p lam w i :=
  div_nonneg (thermal_pos p lam (w i)).le (gibbsPop_denom_pos p lam hD w).le

theorem gibbsPop_sum_one (p : Tags) (lam : ℝ) {D : ℕ} (hD : 0 < D) (w : Fin D → ℝ) :
    ∑ i : Fin D, gibbsPop p lam w i = 1 := by
  unfold gibbsPop
  rw [← Finset.sum_div, gibbsPop_denom_eq p lam hD w]
  have hpos := gibbsPop_denom_pos p lam hD w
  rw [gibbsPop_denom_eq p lam hD w] at hpos
  exact div_self hpos.ne'

/-- Diagonal Gibbs density matrix `diag(gibbsPop p lam w)` on `Fin D`. -/
def gibbsDensity (p : Tags) (lam : ℝ) {D : ℕ} (hD : 0 < D) (w : Fin D → ℝ) : Density (Fin D) where
  matrix := Matrix.diagonal fun i => (gibbsPop p lam w i : ℂ)
  positive := Matrix.posSemidef_diagonal_iff.mpr fun i => by
    exact_mod_cast gibbsPop_nonneg p lam hD w i
  trace_one := by
    rw [Matrix.trace_diagonal, ← Complex.ofReal_sum, gibbsPop_sum_one p lam hD w, Complex.ofReal_one]

theorem gibbsDensity_measurable (p : Tags) (lam : ℝ) {D : ℕ} (hD : 0 < D) :
    Measurable (fun w : Fin D → ℝ => (gibbsDensity p lam hD w).matrix) := by
  have ht_cont : Continuous (thermal p lam) := (thermal_reg p lam).continuous
  have hden_cont : Continuous (fun w : Fin D → ℝ => ∑ j : Fin D, thermal p lam (w j)) :=
    continuous_finset_sum _ fun j _ => ht_cont.comp (continuous_apply j)
  have hpop_cont : ∀ i : Fin D, Continuous (fun w : Fin D → ℝ => gibbsPop p lam w i) := fun i => by
    have heq : (fun w : Fin D → ℝ => gibbsPop p lam w i) =
        fun w => thermal p lam (w i) / ∑ j : Fin D, thermal p lam (w j) := by
      funext w; rw [gibbsPop, gibbsPop_denom_eq p lam hD w]
    rw [heq]
    refine (ht_cont.comp (continuous_apply i)).div hden_cont fun w => ?_
    have hpos := gibbsPop_denom_pos p lam hD w
    rw [gibbsPop_denom_eq p lam hD w] at hpos
    exact hpos.ne'
  exact (Continuous.matrix_diagonal (continuous_pi fun i =>
    Complex.continuous_ofReal.comp (hpop_cont i))).measurable

/-- Spectral energy map associated with a transported spectrum `w`. -/
def emitterEnergy (p : Tags) (lam : ℝ) {D : ℕ} (w : Fin D → ℝ) : Fin D → ℝ :=
  fun i => WallInverse.energy p lam (w i)

theorem emitterEnergy_measurable (p : Tags) (lam : ℝ) {D : ℕ} :
    Measurable (emitterEnergy p lam (D := D)) := by
  refine (continuous_pi fun i => ?_).measurable
  unfold emitterEnergy WallInverse.energy bohrSpectralEnergy
  fun_prop

theorem emitterEnergy_injective {p : Tags} {lam : ℝ} (hl : 0 < lam) (hΦ : 0 < p.Φ)
    {D : ℕ} {w : Fin D → ℝ} (hw : StrictMono w) :
    Function.Injective (emitterEnergy p lam w) := by
  intro i j hij
  have h0 : WallInverse.energy p lam (w i) - WallInverse.energy p lam (w j) = 0 := sub_eq_zero.mpr hij
  rw [drop_eq] at h0
  rcases mul_eq_zero.mp h0 with h | h
  · exact absurd h (drop_pos hl p hΦ).ne'
  · exact hw.injective (sub_eq_zero.mp h).symm

end ChamberAndGibbs

/-! ### Section 2: Physical Dressing Orientation Symmetry and Intensity Identification -/

section OrientationSymmetry

private theorem height_reflect (b d : ℝ) : height b (b - d) = height b d := by
  unfold height; rw [sub_sub_cancel, add_comm]

private theorem radialTerm_reflect (lam b d z w x y : ℝ) :
    radialTerm lam b (b - d) z w x y = radialTerm lam b d z w y x := by
  unfold radialTerm; rw [height_reflect, sub_sub_cancel, mul_comm (endpoint lam x _)]

private theorem radial_reflect (lam b d x y : ℝ) :
    WallInverse.radial lam b (b - d) x y = WallInverse.radial lam b d y x := by
  unfold WallInverse.radial; simp_rw [radialTerm_reflect]

private theorem angular_symm (lam b : ℝ) {Q : ℝ → ℝ}
    (hQ : ∀ d ∈ Ioo 0 b, Q (b - d) = Q d) (x y : ℝ) :
    angular lam b Q y x = angular lam b Q x y := by
  unfold angular
  rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo,
    ← MeasureTheory.integral_sub_left_eq_self _ volume b]
  congr 1; funext d
  by_cases hd : d ∈ Ioo 0 b
  · have hd' : b - d ∈ Ioo 0 b := ⟨sub_pos.mpr hd.2, sub_lt_self b hd.1⟩
    rw [Set.indicator_of_mem hd', Set.indicator_of_mem hd, hQ d hd, radial_reflect]
  · have hd' : b - d ∉ Ioo 0 b := fun h => hd ⟨by linarith [h.2], by linarith [h.1]⟩
    rw [Set.indicator_of_notMem hd', Set.indicator_of_notMem hd]

private theorem imageKernel_symm (lam b x y : ℝ) :
    imageKernel lam b y x = imageKernel lam b x y := by
  unfold imageKernel
  congr 1
  exact angular_symm lam b (fun d _ => by simp only [imageSum, sub_sub_cancel, add_comm]) x y

private theorem waveKernel_symm (lam b : ℝ) (n : ℕ) (x y : ℝ) :
    waveKernel lam b n y x = waveKernel lam b n x y := by
  refine angular_symm lam b (fun d hd => ?_) x y
  have hb : b ≠ 0 := (hd.1.trans hd.2).ne'
  have harg : 2 * Real.pi * (n : ℝ) * (b - d) / b = -(2 * Real.pi * (n : ℝ) * d / b) + (n : ℝ) * (2 * Real.pi) := by
    field_simp [hb]; ring
  rw [harg, Real.cos_add_nat_mul_two_pi, Real.cos_neg]

private theorem nativeGamma_symm (lam x y : ℝ) :
    nativeGamma lam y x = nativeGamma lam x y := by
  unfold nativeGamma; rw [bohrMehlerKernel_symm_eq]

private theorem sourceImage_symm (lam b₀ : ℝ) (n : ℕ) (x y : ℝ) :
    sourceImage lam b₀ n y x = sourceImage lam b₀ n x y := by
  unfold sourceImage; dsimp only
  split_ifs
  · rw [imageKernel_symm, nativeGamma_symm]
  · rfl

private theorem wind_symm (lam b₀ : ℝ) {D : ℕ} (X : Fin D → ℝ) (x y : ℝ) :
    wind lam (sourceImage lam b₀) X y x = wind lam (sourceImage lam b₀) X x y := by
  unfold wind windTerm
  congr 1; refine tsum_congr fun n => ?_; rw [sourceImage_symm]

private theorem probe_symm {lam : ℝ} (hl : 0 < lam) (b₀ x y : ℝ) (ch : SoftClock.Channel) :
    probe lam b₀ y x ch = probe lam b₀ x y ch := by
  unfold probe
  by_cases hxy : |x| ≤ chamber lam ∧ |y| ≤ chamber lam
  · rw [if_pos ⟨hxy.2, hxy.1⟩, if_pos hxy, waveKernel_symm,
      inverse_exact hl hxy.2 hxy.1, inverse_exact hl hxy.1 hxy.2, nativeGamma_symm]
  · have hyx : ¬ (|y| ≤ chamber lam ∧ |x| ≤ chamber lam) := fun h => hxy ⟨h.2, h.1⟩
    rw [if_neg hyx, if_neg hxy]

private theorem transferVector_symm {lam b₀ : ℝ} (hl : 0 < lam) (h₀ : 0 < b₀) (x y : ℝ) :
    transferVector hl h₀ y x = transferVector hl h₀ x y := by
  have hp : probe lam b₀ y x = probe lam b₀ x y := funext (probe_symm hl b₀ x y)
  unfold transferVector
  simp_rw [hp]

/-- Equal feature vectors produce identical Gaussian draws pointwise for the same standard normal sample. -/
theorem draw_eq_of_vec_eq {I E : Type*} [Fintype I] [DecidableEq I]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v : I → E) (z : I → ℝ) {i j : I} (hv : v i = v j) :
    SoftClock.draw v z i = SoftClock.draw v z j := by
  have hM := posSemidef_gram ℝ v
  have hsq : ∀ a b : ℝ, (a - b) ^ 2 = a * a - 2 * (a * b) + b * b := fun _ _ => by ring
  have hzero : ∑ k : I, (SoftClock.factor (gram ℝ v) i k - SoftClock.factor (gram ℝ v) j k) ^ 2 = 0 := by
    simp_rw [hsq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      SoftClock.factor_cov hM, gram_apply, hv]
    ring
  have hrow : ∀ k ∈ (Finset.univ : Finset I),
      SoftClock.factor (gram ℝ v) i k = SoftClock.factor (gram ℝ v) j k := fun k hk =>
    sub_eq_zero.mp (sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hzero k hk))
  exact Finset.sum_congr rfl fun k hk => by rw [hrow k hk]

theorem physicalSourcePoly_symm {N : Type*} [MeasurableSpace N] (lam b₀ : ℝ) (hl : 0 < lam)
    (w : Kernel ℝ N) (l : N → ℕ → ℝ) (nc : ResCollarSpec b₀ N l) (j : ℕ) (x y : ℝ) :
    physicalSourcePoly lam b₀ hl w l nc j y x = physicalSourcePoly lam b₀ hl w l nc j x y := by
  unfold physicalSourcePoly gramPoly symPoly symFeature
  refine Finset.sum_congr rfl fun α _ => ?_; dsimp only; ring

/-- Exact pointwise orientation symmetry of `pairAmp` on the same Gaussian draw `Z_pair`. -/
theorem pairAmp_symm {lam b₀ : ℝ} (hl : 0 < lam) (h₀ : 0 < b₀)
    {P : ℕ → ℝ → ℝ → ℝ} (hP : ∀ n x y, P n y x = P n x y)
    {D : ℕ} (X w : Fin D → ℝ) (Z_pair : Fin D × Fin D → ℝ) (p q : Fin D) :
    pairAmp hl h₀ P X w Z_pair q p = pairAmp hl h₀ P X w Z_pair p q := by
  have hv : sampleVector hl h₀ (nativeLocations w) (q, p) =
      sampleVector hl h₀ (nativeLocations w) (p, q) :=
    transferVector_symm hl h₀ (w p) (w q)
  have hvar : sampleVariance hl h₀ (nativeLocations w) (q, p) =
      sampleVariance hl h₀ (nativeLocations w) (p, q) := by
    unfold sampleVariance; simp only [hv]
  have hf : sampleField hl h₀ (nativeLocations w) Z_pair (q, p) =
      sampleField hl h₀ (nativeLocations w) Z_pair (p, q) :=
    draw_eq_of_vec_eq _ Z_pair hv
  unfold pairAmp
  rw [hP, hvar, wind_symm, hf]

/-- General entry formula relating `blockFrameConj` to `Joint.amplitude` on occupied fibres. -/
theorem blockFrameConj_apply_eq {D : ℕ} {C : Type*} [Fintype C] [DecidableEq C]
    (sl : Fin D → C) (V : Joint.Frames (FibreOf sl)) (Q : Matrix (Fin D) (Fin D) ℂ) (j i : Fin D) :
    blockFrameConj sl V Q j i =
      Joint.amplitude (asBlocks sl Q) V (sl j) (sl i) ⟨j, rfl⟩ ⟨i, rfl⟩ := by
  unfold blockFrameConj Joint.amplitude
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
  have hrk : ∀ (u : C) (x : FibreOf sl u), rankEquiv sl ⟨u, x⟩ = x.val := fun _ _ => rfl
  rw [← (rankEquiv sl).sum_comp, Fintype.sum_sigma]; simp only [hrk]
  rw [Finset.sum_eq_single (sl i)]
  · refine Finset.sum_congr rfl fun b _ => ?_
    rw [blockFrameUnitary_eq_val sl V ⟨i, rfl⟩ b]
    refine congrArg (· * star ((V (sl i)).val ⟨i, rfl⟩ b)) ?_
    rw [← (rankEquiv sl).sum_comp, Fintype.sum_sigma]; simp only [hrk]
    rw [Finset.sum_eq_single (sl j)]
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [blockFrameUnitary_eq_val sl V ⟨j, rfl⟩ a]; rfl
    · intro u _ hu; exact Finset.sum_eq_zero fun a _ => by
        rw [blockFrameUnitary_eq_zero sl V (fun h => hu (a.prop.symm.trans h.symm)), zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro u _ hu; exact Finset.sum_eq_zero fun b _ => by
      rw [blockFrameUnitary_eq_zero sl V (fun h => hu (b.prop.symm.trans h.symm)), star_zero, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem blockFrameConj_normSq_eq {D : ℕ} {C : Type*} [Fintype C] [DecidableEq C]
    {M : ℝ} (sl : Fin D → C) (V : Joint.Frames (FibreOf sl)) (Q : Matrix (Fin D) (Fin D) ℂ)
    (hcore : Joint.Core (asBlocks sl Q) (D : ℝ) M) (j i : Fin D) :
    Complex.normSq (blockFrameConj sl V Q j i) =
      Joint.intensity (asBlocks sl Q) ⟨i, rfl⟩ ⟨j, rfl⟩ V := by
  rw [blockFrameConj_apply_eq]
  exact (hcore.reverse ⟨j, rfl⟩ ⟨i, rfl⟩ V).symm

theorem blockFrameConj_entry_norm_le {D : ℕ} {C : Type*} [Fintype C] [DecidableEq C]
    {M : ℝ} (sl : Fin D → C) (V : Joint.Frames (FibreOf sl)) (Q : Matrix (Fin D) (Fin D) ℂ)
    (hcore : Joint.Core (asBlocks sl Q) (D : ℝ) M) (j i : Fin D) :
    ‖blockFrameConj sl V Q j i‖ ≤ Real.sqrt M := by
  have h1 : ‖blockFrameConj sl V Q j i‖ ≤ ‖blockFrameConj sl V Q‖ := opNorm_entry_le _ j i
  rw [blockFrameConj_norm] at h1
  have h2 : ‖Q‖ ≤ ‖asBlocks sl Q‖ := by
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
    let y : EuclideanSpace ℂ (Σ u, FibreOf sl u) := WithLp.toLp 2 (fun p => x.ofLp (rankEquiv sl p))
    have hy : ‖y‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      exact (rankEquiv sl).sum_comp fun k => ‖x.ofLp k‖ ^ 2
    have hmul : ‖Matrix.toEuclideanLin Q x‖ ^ 2 = ‖Matrix.toEuclideanLin (asBlocks sl Q) y‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      symm
      calc ∑ p : Σ u, FibreOf sl u, ‖(Matrix.toEuclideanLin (asBlocks sl Q) y).ofLp p‖ ^ 2
          = ∑ p : Σ u, FibreOf sl u, ‖(Matrix.toEuclideanLin Q x).ofLp (rankEquiv sl p)‖ ^ 2 := by
              refine Finset.sum_congr rfl fun p _ => congrArg (‖·‖ ^ 2) ?_
              simp only [Matrix.toEuclideanLin_apply, Matrix.mulVec, dotProduct, asBlocks,
                Matrix.submatrix_apply, y]
              exact (rankEquiv sl).sum_comp fun b => Q (rankEquiv sl p) b * x.ofLp b
        _ = ∑ a : Fin D, ‖(Matrix.toEuclideanLin Q x).ofLp a‖ ^ 2 :=
              (rankEquiv sl).sum_comp fun a => ‖(Matrix.toEuclideanLin Q x).ofLp a‖ ^ 2
    have hy' : ‖y‖ = ‖x‖ := by nlinarith [norm_nonneg x, norm_nonneg y]
    have hmul' : ‖Matrix.toEuclideanLin Q x‖ = ‖Matrix.toEuclideanLin (asBlocks sl Q) y‖ := by
      nlinarith [norm_nonneg (Matrix.toEuclideanLin Q x), norm_nonneg (Matrix.toEuclideanLin (asBlocks sl Q) y)]
    change ‖Matrix.toEuclideanLin Q x‖ ≤ _
    rw [hmul', ← hy']
    exact Matrix.l2_opNorm_mulVec (asBlocks sl Q) y
  exact h1.trans (h2.trans (Real.le_sqrt_of_sq_le hcore.norm))

end OrientationSymmetry

/-! ### Section 3: Physical Coupling, Pre-Connectivity Split, and Joint Law -/

section CouplingAndLaw

/-- Common non-dependent physical state space carrying transported spectrum `w` and dressed coupling `O`. -/
abbrev EmitterState (D : ℕ) := (Fin D → ℝ) × Matrix (Fin D) (Fin D) ℂ

/-- Actual physical Bohr coupling `O = selectedBohrCoupling q (G ∘ fullPhysMat)`.
Both `nativeGKernel` and `selectedBohrCouplingScale` appear exactly once. -/
def emitterCoupling {lam b₀ : ℝ} (hl : 0 < lam) (h₀ : 0 < b₀) (P : ℕ → ℝ → ℝ → ℝ)
    {D : ℕ} (hD : 0 < D) {C : Type*} [Fintype C] [DecidableEq C] (sl : Fin D → C)
    (X w : Fin D → ℝ) (V : Joint.Frames (FibreOf sl)) (fld : FieldSpace D)
    (Q : Matrix (Fin D) (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ :=
  selectedBohrCoupling (canonicalHeatQ lam)
    (fun i j => ((nativeGKernel lam (w i) (w j) : ℝ) : ℂ) *
      fullPhysMat hl h₀ P hD sl X w V fld.1 fld.2.1 fld.2.2 Q i j)

/-- Pre-connectivity off-diagonal coupling `O⁰` (before the additive `e^{-D} ζ / D` term and diagonal). -/
def emitterCouplingPre {lam b₀ : ℝ} (hl : 0 < lam) (h₀ : 0 < b₀) (P : ℕ → ℝ → ℝ → ℝ)
    {D : ℕ} {C : Type*} [Fintype C] [DecidableEq C] (sl : Fin D → C)
    (X w : Fin D → ℝ) (V : Joint.Frames (FibreOf sl)) (Z_pair : Fin D × Fin D → ℝ)
    (Q : Matrix (Fin D) (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ :=
  selectedBohrCoupling (canonicalHeatQ lam)
    (fun i j => ((nativeGKernel lam (w i) (w j) : ℝ) : ℂ) *
      fullPhysLin hl h₀ P sl X w V Z_pair Q i j)

theorem emitterCoupling_offDiag_eq {lam b₀ : ℝ} (hl : 0 < lam) (h₀ : 0 < b₀) (P : ℕ → ℝ → ℝ → ℝ)
    {D : ℕ} (hD : 0 < D) {C : Type*} [Fintype C] [DecidableEq C] (sl : Fin D → C)
    (X w : Fin D → ℝ) (V : Joint.Frames (FibreOf sl)) (fld : FieldSpace D)
    (Q : Matrix (Fin D) (Fin D) ℂ) {j i : Fin D} (hji : j ≠ i)
    (hwj : |w j| ≤ chamber lam) (hwi : |w i| ≤ chamber lam) :
    emitterCoupling hl h₀ P hD sl X w V fld Q j i =
      emitterCouplingPre hl h₀ P sl X w V fld.1 Q j i +
        ((selectedBohrCouplingScale (canonicalHeatQ lam) *
          (Real.exp (-(D : ℝ)) / (D : ℝ) * fld.2.2) : ℝ) : ℂ) := by
  unfold emitterCoupling emitterCouplingPre selectedBohrCoupling fullPhysLin offDiagMat
  simp only [Matrix.smul_apply, smul_eq_mul, hji, ↓reduceIte]
  rw [fullPhysMat_offDiag_entry hl h₀ P hD sl X w V fld.1 fld.2.1 fld.2.2 Q hji hwj hwi]
  push_cast; ring

theorem emitterCouplingPre_normSq_eq {lam b₀ : ℝ} (hl : 0 < lam) (h₀ : 0 < b₀)
    {P : ℕ → ℝ → ℝ → ℝ} (hP : ∀ n x y, P n y x = P n x y)
    {D : ℕ} {C : Type*} [Fintype C] [DecidableEq C] {M : ℝ} (sl : Fin D → C)
    (X w : Fin D → ℝ) (V : Joint.Frames (FibreOf sl)) (Z_pair : Fin D × Fin D → ℝ)
    (Q : Matrix (Fin D) (Fin D) ℂ) (hcore : Joint.Core (asBlocks sl Q) (D : ℝ) M)
    {i j : Fin D} (hij : i ≠ j) (hwi : |w i| ≤ chamber lam) (hwj : |w j| ≤ chamber lam) :
    Complex.normSq (emitterCouplingPre hl h₀ P sl X w V Z_pair Q j i) =
      selectedBohrCouplingScale (canonicalHeatQ lam) ^ 2 *
        bohrMehlerKernel lam (w i) (w j) *
        placedSquare hl h₀ P X w i j Z_pair *
        Joint.intensity (asBlocks sl Q) ⟨i, rfl⟩ ⟨j, rfl⟩ V := by
  unfold emitterCouplingPre selectedBohrCoupling fullPhysLin offDiagMat
  simp only [Matrix.smul_apply, smul_eq_mul, hij.symm, ↓reduceIte,
    Complex.normSq_mul, Complex.normSq_ofReal]
  rw [← sq, ← sq, ← sq, nativeGKernel_symm, nativeGKernel_sq_chamber hl hwi hwj,
    pairAmp_symm hl h₀ hP X w Z_pair i j, pairAmp_sq_eq_placedSquare,
    blockFrameConj_normSq_eq sl V Q hcore j i]
  ring

/-- Fixed-permutation product sample space `(X, U₀, V, Z_pair, Z_diag, ζ)`. -/
abbrev PermSample (D J₀ J : ℕ) (hJ₀ : 0 < J₀) (hJ : 0 < J) (perm : Equiv.Perm (Fin D)) :=
  (((Fin D → ℝ) × (Fin J₀ → Matrix.unitaryGroup (Fin (D / J₀)) ℂ)) ×
    Joint.Frames (FibreOf (jointSlot D J₀ J hJ₀ hJ perm))) × FieldSpace D

/-- Fixed-permutation product probability measure (preserving the exact conditional Haar and field laws). -/
def permSampleMeasure (lam : ℝ) (D J₀ J : ℕ) (hJ₀ : 0 < J₀) (hJ : 0 < J)
    (perm : Equiv.Perm (Fin D)) : Measure (PermSample D J₀ J hJ₀ hJ perm) :=
  (((law lam D).prod (Measure.pi fun _ : Fin J₀ => frameHaar)).prod
    (Joint.joint (FibreOf (jointSlot D J₀ J hJ₀ hJ perm)))).prod (fieldMeasure D)

theorem permSampleMeasure_isProbability {lam : ℝ} (hl : 0 < lam) {D J₀ J : ℕ}
    (hD : 2 ≤ D) (hJ₀ : 0 < J₀) (hJ : 0 < J) (perm : Equiv.Perm (Fin D)) :
    IsProbabilityMeasure (permSampleMeasure lam D J₀ J hJ₀ hJ perm) := by
  haveI : IsProbabilityMeasure (law lam D) := WallInverse.probability hl hD
  haveI : IsProbabilityMeasure (Measure.pi fun _ : Fin J₀ => frameHaar (I := Fin (D / J₀))) :=
    Measure.pi.instIsProbabilityMeasure _
  haveI : IsProbabilityMeasure (Joint.joint (FibreOf (jointSlot D J₀ J hJ₀ hJ perm))) := by
    unfold Joint.joint; exact Measure.pi.instIsProbabilityMeasure _
  haveI : IsProbabilityMeasure (fieldMeasure D) := fieldMeasure_isProbability D
  unfold permSampleMeasure; infer_instance

/-- Pushforward map from a fixed-permutation fibre to `EmitterState (2 ^ d)`. -/
def permToEmitter {lam b₀ : ℝ} (hl : 0 < lam) (h₀ : 0 < b₀) (P : ℕ → ℝ → ℝ → ℝ)
    {d J₀ J : ℕ} (wSpec : (Fin (2 ^ d) → ℝ) → Fin (2 ^ d) → ℝ)
    (hJ₀ : 0 < J₀) (hJ : 0 < J) (q0 : FactorySpace (2 ^ d) J₀ → Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ)
    (perm : Equiv.Perm (Fin (2 ^ d)))
    (s : PermSample (2 ^ d) J₀ J hJ₀ hJ perm) : EmitterState (2 ^ d) :=
  (wSpec s.1.1.1,
    emitterCoupling hl h₀ P (Nat.two_pow_pos d) (jointSlot (2 ^ d) J₀ J hJ₀ hJ perm)
      s.1.1.1 (wSpec s.1.1.1) s.1.2 s.2 (q0 (s.1.1.1, s.1.1.2, perm)))

theorem permToEmitter_measurable {lam b₀ : ℝ} (hl : 0 < lam) (h₀ : 0 < b₀)
    (P : ℕ → ℝ → ℝ → ℝ) (hP : ∀ n, Measurable (Function.uncurry (P n)))
    {d J₀ J : ℕ} (wSpec : (Fin (2 ^ d) → ℝ) → Fin (2 ^ d) → ℝ) (hwSpec : Measurable wSpec)
    (hJ₀ : 0 < J₀) (hJ : 0 < J)
    (q0 : FactorySpace (2 ^ d) J₀ → Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ) (hq0 : Measurable q0)
    (perm : Equiv.Perm (Fin (2 ^ d))) :
    Measurable (permToEmitter hl h₀ P wSpec hJ₀ hJ q0 perm) := by
  let sl := jointSlot (2 ^ d) J₀ J hJ₀ hJ perm
  let W := PermSample (2 ^ d) J₀ J hJ₀ hJ perm
  have hX : Measurable (fun s : W => s.1.1.1) := measurable_fst.comp (measurable_fst.comp measurable_fst)
  have hU0 : Measurable (fun s : W => s.1.1.2) := measurable_snd.comp (measurable_fst.comp measurable_fst)
  have hV : Measurable (fun s : W => s.1.2) := measurable_snd.comp measurable_fst
  have hZp : Measurable (fun s : W => s.2.1) := measurable_fst.comp measurable_snd
  have hZd : Measurable (fun s : W => s.2.2.1) := measurable_fst.comp (measurable_snd.comp measurable_snd)
  have hζ : Measurable (fun s : W => s.2.2.2) := measurable_snd.comp (measurable_snd.comp measurable_snd)
  have hw : Measurable (fun s : W => wSpec s.1.1.1) := hwSpec.comp hX
  have hQ : Measurable (fun s : W => q0 (s.1.1.1, s.1.1.2, perm)) :=
    hq0.comp (hX.prodMk (hU0.prodMk measurable_const))
  have hV_ent : ∀ i j, Measurable (fun s : W => blockFrameUnitary sl s.1.2 i j) := fun i j => by
    unfold blockFrameUnitary unblocks; simp only [Matrix.submatrix_apply, rankEquiv_symm_eq]
    split_ifs with h1
    · let ri : FibreOf sl (sl i) := ⟨i, rfl⟩
      let rj : FibreOf sl (sl i) := h1 ▸ (⟨j, rfl⟩ : FibreOf sl (sl j))
      exact (((continuous_apply rj).comp (continuous_apply ri)).comp
        (continuous_subtype_val.comp (continuous_apply (sl i)))).measurable.comp hV
    · exact measurable_const
  have hG : ∀ i j, Measurable (fun s : W => nativeGKernel lam (wSpec s.1.1.1 i) (wSpec s.1.1.1 j)) :=
    fun i j => Real.continuous_sqrt.measurable.comp
      (mehler_meas hl ((measurable_pi_apply i).comp hw) ((measurable_pi_apply j).comp hw))
  have hO_ent : ∀ i j, Measurable (fun s : W => (permToEmitter hl h₀ P wSpec hJ₀ hJ q0 perm s).2 i j) := fun i j => by
    unfold permToEmitter emitterCoupling selectedBohrCoupling fullPhysMat fullPhysLin fullPhysConst
      offDiagMat fullDiagMat
    dsimp only
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.add_apply, Matrix.diagonal_apply]
    refine measurable_const.mul ((Complex.continuous_ofReal.measurable.comp (hG i j)).mul ?_)
    have hconj : Measurable (fun s : W => blockFrameConj sl s.1.2 (q0 (s.1.1.1, s.1.1.2, perm)) i j) := by
      unfold blockFrameConj; simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
      exact Finset.measurable_sum _ fun k _ =>
        (Finset.measurable_sum _ fun r _ => (hV_ent i r).mul
          (((continuous_apply k).comp (continuous_apply r)).measurable.comp hQ)).mul
          (continuous_star.measurable.comp (hV_ent j k))
    have hlin : Measurable (fun s : W =>
        (pairAmp hl h₀ P s.1.1.1 (wSpec s.1.1.1) s.2.1 i j : ℂ) *
          if i = j then 0 else blockFrameConj sl s.1.2 (q0 (s.1.1.1, s.1.1.2, perm)) i j) := by
      refine (Complex.continuous_ofReal.measurable.comp (pairAmp_measurable hl h₀ P hP hX hw hZp i j)).mul ?_
      split_ifs
      · exact measurable_const
      · exact hconj
    refine hlin.add (Measurable.add ?_ ?_)
    · split_ifs
      · refine Complex.continuous_ofReal.measurable.comp (Measurable.div_const ?_ _)
        exact Finset.measurable_sum _ fun k _ => measurable_const.mul ((measurable_pi_apply k).comp hZd)
      · exact measurable_const
    · split_ifs
      · exact measurable_const
      · exact Complex.continuous_ofReal.measurable.comp ((measurable_const.mul hζ).div (hG i j))
  refine hw.prodMk ?_
  have hcast : Continuous (fun f : Fin (2 ^ d) → Fin (2 ^ d) → ℂ => (Matrix.of f : Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ)) :=
    continuous_matrix fun i j => (continuous_apply j).comp (continuous_apply i)
  exact hcast.measurable.comp (measurable_pi_lambda _ fun i => measurable_pi_lambda _ (hO_ent i))

/-- Exact physical joint law on `EmitterState (2 ^ d)`, formed as the finite permutation mixture
of the pushforwards of the conditional Haar and field laws. -/
def emitterLaw {lam b₀ : ℝ} (hl : 0 < lam) (h₀ : 0 < b₀) (P : ℕ → ℝ → ℝ → ℝ)
    {d J₀ J : ℕ} (L_rate : ℝ) (r : Fin (2 ^ d) → Fin (2 ^ d) → ℝ)
    (wSpec : (Fin (2 ^ d) → ℝ) → Fin (2 ^ d) → ℝ)
    (hJ₀ : 0 < J₀) (hJ : 0 < J) (q0 : FactorySpace (2 ^ d) J₀ → Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ) :
    Measure (EmitterState (2 ^ d)) :=
  Measure.sum fun perm : Equiv.Perm (Fin (2 ^ d)) =>
    ENNReal.ofReal (interchangeProb L_rate r perm) •
      (permSampleMeasure lam (2 ^ d) J₀ J hJ₀ hJ perm).map
        (permToEmitter hl h₀ P wSpec hJ₀ hJ q0 perm)

theorem emitterLaw_isProbability {lam b₀ : ℝ} (hl : 0 < lam) (h₀ : 0 < b₀)
    (P : ℕ → ℝ → ℝ → ℝ) (hP : ∀ n, Measurable (Function.uncurry (P n)))
    {d J₀ J : ℕ} (hd : 1 ≤ d) {L_rate : ℝ} (hL : 0 ≤ L_rate) (r : Fin (2 ^ d) → Fin (2 ^ d) → ℝ)
    (wSpec : (Fin (2 ^ d) → ℝ) → Fin (2 ^ d) → ℝ) (hwSpec : Measurable wSpec)
    (hJ₀ : 0 < J₀) (hJ : 0 < J)
    (q0 : FactorySpace (2 ^ d) J₀ → Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ) (hq0 : Measurable q0) :
    IsProbabilityMeasure (emitterLaw hl h₀ P L_rate r wSpec hJ₀ hJ q0) := by
  have hD2 : 2 ≤ 2 ^ d := le_trans (by norm_num : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by norm_num) hd)
  refine ⟨?_⟩
  rw [emitterLaw, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
  have hterm : ∀ perm : Equiv.Perm (Fin (2 ^ d)),
      (ENNReal.ofReal (interchangeProb L_rate r perm) •
        (permSampleMeasure lam (2 ^ d) J₀ J hJ₀ hJ perm).map
          (permToEmitter hl h₀ P wSpec hJ₀ hJ q0 perm)) Set.univ =
        ENNReal.ofReal (interchangeProb L_rate r perm) := fun perm => by
    haveI := permSampleMeasure_isProbability hl hD2 hJ₀ hJ perm
    rw [Measure.smul_apply, smul_eq_mul,
      Measure.map_apply (permToEmitter_measurable hl h₀ P hP wSpec hwSpec hJ₀ hJ q0 hq0 perm) MeasurableSet.univ,
      Set.preimage_univ, measure_univ, mul_one]
  simp_rw [hterm]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun perm _ => interchangeProb_nonneg hL r perm),
    interchangeProb_sum hL r, ENNReal.ofReal_one]

/-- Exact finite-mixture integral identity for `emitterLaw`. -/
theorem integrable_and_integral_emitterLaw {lam b₀ : ℝ} (hl : 0 < lam) (h₀ : 0 < b₀)
    (P : ℕ → ℝ → ℝ → ℝ) (hP : ∀ n, Measurable (Function.uncurry (P n)))
    {d J₀ J : ℕ} {L_rate : ℝ} (hL : 0 ≤ L_rate) (r : Fin (2 ^ d) → Fin (2 ^ d) → ℝ)
    (wSpec : (Fin (2 ^ d) → ℝ) → Fin (2 ^ d) → ℝ) (hwSpec : Measurable wSpec)
    (hJ₀ : 0 < J₀) (hJ : 0 < J)
    (q0 : FactorySpace (2 ^ d) J₀ → Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ) (hq0 : Measurable q0)
    {f : EmitterState (2 ^ d) → ℝ} (hf_meas : Measurable f)
    (hf_int : ∀ perm : Equiv.Perm (Fin (2 ^ d)),
      Integrable (fun s => f (permToEmitter hl h₀ P wSpec hJ₀ hJ q0 perm s))
        (permSampleMeasure lam (2 ^ d) J₀ J hJ₀ hJ perm)) :
    Integrable f (emitterLaw hl h₀ P L_rate r wSpec hJ₀ hJ q0) ∧
    (∫ x, f x ∂emitterLaw hl h₀ P L_rate r wSpec hJ₀ hJ q0) =
      ∑ perm : Equiv.Perm (Fin (2 ^ d)), interchangeProb L_rate r perm *
        ∫ s, f (permToEmitter hl h₀ P wSpec hJ₀ hJ q0 perm s)
          ∂permSampleMeasure lam (2 ^ d) J₀ J hJ₀ hJ perm := by
  let μp (perm : Equiv.Perm (Fin (2 ^ d))) : Measure (EmitterState (2 ^ d)) :=
    ENNReal.ofReal (interchangeProb L_rate r perm) •
      (permSampleMeasure lam (2 ^ d) J₀ J hJ₀ hJ perm).map
        (permToEmitter hl h₀ P wSpec hJ₀ hJ q0 perm)
  have hmi : ∀ perm, Integrable f (μp perm) := fun perm => by
    have hm := permToEmitter_measurable hl h₀ P hP wSpec hwSpec hJ₀ hJ q0 hq0 perm
    exact ((integrable_map_measure hf_meas.aestronglyMeasurable hm.aemeasurable).mpr
      (hf_int perm)).smul_measure ENNReal.ofReal_ne_top
  have hsum_eq : emitterLaw hl h₀ P L_rate r wSpec hJ₀ hJ q0 = ∑ perm, μp perm :=
    Measure.sum_fintype μp
  rw [hsum_eq]
  have hint : Integrable f (∑ perm, μp perm) := by
    refine integrable_finset_sum_measure.mpr fun perm _ => hmi perm
  refine ⟨hint, ?_⟩
  rw [integral_finset_sum_measure (fun perm _ => hmi perm)]
  refine Finset.sum_congr rfl fun perm _ => ?_
  have hm := permToEmitter_measurable hl h₀ P hP wSpec hwSpec hJ₀ hJ q0 hq0 perm
  rw [integral_smul_measure, ENNReal.toReal_ofReal (interchangeProb_nonneg hL r perm),
    smul_eq_mul, integral_map hm.aemeasurable hf_meas.aestronglyMeasurable]

/-- Exact integration identity equating `factoryMeasure` integrals with permutation-mixture sums. -/
theorem integral_factoryMeasure_eq_sum {lam : ℝ} (hl : 0 < lam) {D J₀ : ℕ} (hD : 2 ≤ D)
    {L_rate : ℝ} (hL : 0 ≤ L_rate) (r : Fin D → Fin D → ℝ)
    {g : FactorySpace D J₀ → ℝ} (hg_meas : Measurable g)
    (hg_perm : ∀ perm : Equiv.Perm (Fin D),
      Integrable (fun xu : (Fin D → ℝ) × (Fin J₀ → Matrix.unitaryGroup (Fin (D / J₀)) ℂ) =>
        g (xu.1, xu.2, perm)) ((law lam D).prod (Measure.pi fun _ : Fin J₀ => frameHaar))) :
    Integrable g (factoryMeasure lam D J₀ L_rate r) ∧
    (∫ w, g w ∂factoryMeasure lam D J₀ L_rate r) =
      ∑ perm : Equiv.Perm (Fin D), interchangeProb L_rate r perm *
        ∫ xu, g (xu.1, xu.2, perm)
          ∂((law lam D).prod (Measure.pi fun _ : Fin J₀ => frameHaar)) := by
  haveI : IsProbabilityMeasure (law lam D) := WallInverse.probability hl hD
  haveI : IsProbabilityMeasure (Measure.pi fun _ : Fin J₀ => frameHaar (I := Fin (D / J₀))) :=
    Measure.pi.instIsProbabilityMeasure _
  let μH : Measure (Fin J₀ → Matrix.unitaryGroup (Fin (D / J₀)) ℂ) := Measure.pi fun _ => frameHaar
  have hdec : factoryMeasure lam D J₀ L_rate r =
      ∑ perm : Equiv.Perm (Fin D), ENNReal.ofReal (interchangeProb L_rate r perm) •
        ((law lam D).prod (μH.prod (Measure.dirac perm))) := by
    refine Measure.ext fun S hS => ?_
    rw [Measure.finset_sum_apply]
    have hinner : ∀ X, (μH.prod (interchangeMeasure D L_rate r)) (Prod.mk X ⁻¹' S) =
        ∑ perm : Equiv.Perm (Fin D), ENNReal.ofReal (interchangeProb L_rate r perm) *
          (μH.prod (Measure.dirac perm)) (Prod.mk X ⁻¹' S) := fun X => by
      have hSX : MeasurableSet (Prod.mk X ⁻¹' S) := hS.preimage measurable_prodMk_left
      rw [Measure.prod_apply hSX, interchangeMeasure]
      have hU : ∀ U₀, (Measure.sum fun perm => ENNReal.ofReal (interchangeProb L_rate r perm) • Measure.dirac perm)
          (Prod.mk U₀ ⁻¹' (Prod.mk X ⁻¹' S)) =
          ∑ perm : Equiv.Perm (Fin D), ENNReal.ofReal (interchangeProb L_rate r perm) *
            (Measure.dirac perm) (Prod.mk U₀ ⁻¹' (Prod.mk X ⁻¹' S)) := fun U₀ => by
        rw [Measure.sum_apply _ (hSX.preimage measurable_prodMk_left), tsum_fintype]
        simp only [Measure.smul_apply, smul_eq_mul]
      rw [lintegral_congr hU]
      rw [lintegral_finset_sum _ fun perm _ => Measurable.const_mul
        (measurable_measure_prodMk_left hSX) _]
      refine Finset.sum_congr rfl fun perm _ => ?_
      rw [lintegral_const_mul _ (measurable_measure_prodMk_left hSX), Measure.prod_apply hSX]
    rw [factoryMeasure, Measure.prod_apply hS]
    rw [lintegral_congr hinner]
    rw [lintegral_finset_sum _ fun perm _ => Measurable.const_mul (measurable_measure_prodMk_left hS) _]
    refine Finset.sum_congr rfl fun perm _ => ?_
    rw [lintegral_const_mul _ (measurable_measure_prodMk_left hS), Measure.smul_apply, smul_eq_mul,
      Measure.prod_apply hS]
  have hterm_eq : ∀ perm : Equiv.Perm (Fin D),
      Integrable g ((law lam D).prod (μH.prod (Measure.dirac perm))) ∧
      (∫ w, g w ∂(law lam D).prod (μH.prod (Measure.dirac perm))) =
        ∫ xu, g (xu.1, xu.2, perm) ∂(law lam D).prod μH := fun perm => by
    let φ : (Fin D → ℝ) × (Fin J₀ → Matrix.unitaryGroup (Fin (D / J₀)) ℂ) → FactorySpace D J₀ :=
      fun xu => (xu.1, xu.2, perm)
    have hφm : Measurable φ := measurable_fst.prodMk (measurable_snd.prodMk measurable_const)
    have hmap : ((law lam D).prod μH).map φ = (law lam D).prod (μH.prod (Measure.dirac perm)) := by
      refine Measure.ext fun S hS => ?_
      rw [Measure.map_apply hφm hS, Measure.prod_apply (hφm hS), Measure.prod_apply hS]
      refine lintegral_congr fun X => ?_
      have hSX : MeasurableSet (Prod.mk X ⁻¹' S) := hS.preimage measurable_prodMk_left
      rw [Measure.prod_apply hSX]
      simp_rw [Measure.dirac_apply' _ (hSX.preimage measurable_prodMk_left)]
      rw [show (fun x => (Prod.mk x ⁻¹' (Prod.mk X ⁻¹' S)).indicator (1 : Equiv.Perm (Fin D) → ℝ≥0∞) perm) =
          (Prod.mk X ⁻¹' (φ ⁻¹' S)).indicator 1 from funext fun x => by
            by_cases hx : (X, x, perm) ∈ S <;> simp [φ, hx],
        lintegral_indicator_one ((hφm hS).preimage measurable_prodMk_left)]
    rw [← hmap]
    refine ⟨(integrable_map_measure hg_meas.aestronglyMeasurable hφm.aemeasurable).mpr (hg_perm perm),
      integral_map hφm.aemeasurable hg_meas.aestronglyMeasurable⟩
  rw [hdec]
  have hmi : ∀ perm, Integrable g (ENNReal.ofReal (interchangeProb L_rate r perm) •
      ((law lam D).prod (μH.prod (Measure.dirac perm)))) := fun perm =>
    (hterm_eq perm).1.smul_measure ENNReal.ofReal_ne_top
  refine ⟨integrable_finset_sum_measure.mpr fun perm _ => hmi perm, ?_⟩
  rw [integral_finset_sum_measure fun perm _ => hmi perm]
  refine Finset.sum_congr rfl fun perm _ => ?_
  rw [integral_smul_measure, ENNReal.toReal_ofReal (interchangeProb_nonneg hL r perm),
    smul_eq_mul, (hterm_eq perm).2]

/-- Almost-everywhere transfer from fixed-permutation fibres to `emitterLaw`. -/
theorem emitterLaw_ae_of_perm {lam b₀ : ℝ} (hl : 0 < lam) (h₀ : 0 < b₀)
    (P : ℕ → ℝ → ℝ → ℝ) (hP : ∀ n, Measurable (Function.uncurry (P n)))
    {d J₀ J : ℕ} {L_rate : ℝ} (r : Fin (2 ^ d) → Fin (2 ^ d) → ℝ)
    (wSpec : (Fin (2 ^ d) → ℝ) → Fin (2 ^ d) → ℝ) (hwSpec : Measurable wSpec)
    (hJ₀ : 0 < J₀) (hJ : 0 < J)
    (q0 : FactorySpace (2 ^ d) J₀ → Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ) (hq0 : Measurable q0)
    {S : Set (EmitterState (2 ^ d))} (hS : MeasurableSet S)
    (hae : ∀ perm : Equiv.Perm (Fin (2 ^ d)),
      ∀ᵐ s ∂permSampleMeasure lam (2 ^ d) J₀ J hJ₀ hJ perm,
        permToEmitter hl h₀ P wSpec hJ₀ hJ q0 perm s ∈ S) :
    ∀ᵐ x ∂emitterLaw hl h₀ P L_rate r wSpec hJ₀ hJ q0, x ∈ S := by
  rw [ae_iff, emitterLaw]
  change (Measure.sum _) Sᶜ = 0
  rw [Measure.sum_apply _ hS.compl]
  refine ENNReal.tsum_eq_zero.mpr fun perm => ?_
  rw [Measure.smul_apply, smul_eq_mul,
    Measure.map_apply (permToEmitter_measurable hl h₀ P hP wSpec hwSpec hJ₀ hJ q0 hq0 perm) hS.compl]
  have h0 := ae_iff.mp (hae perm)
  rw [show permToEmitter hl h₀ P wSpec hJ₀ hJ q0 perm ⁻¹' Sᶜ =
      {s | ¬ permToEmitter hl h₀ P wSpec hJ₀ hJ q0 perm s ∈ S} from rfl, h0, mul_zero]

end CouplingAndLaw

/-! ### Section 4: Uniform Entrywise Moments and Fixed-`D` `MemLp O 4` -/

section MomentsAndMemLp

/-- Crude Frobenius upper bound `‖A‖ ≤ ∑ i, ∑ j, ‖A i j‖` for complex matrices. -/
theorem l2_opNorm_le_sum_abs {D : ℕ} (A : Matrix (Fin D) (Fin D) ℂ) :
    ‖A‖ ≤ ∑ i : Fin D, ∑ j : Fin D, ‖A i j‖ := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) fun x => ?_
  have hcoord : ∀ j : Fin D, ‖x.ofLp j‖ ≤ ‖x‖ := fun j => PiLp.norm_apply_le x j
  have hl2_le_l1 : ∀ v : EuclideanSpace ℂ (Fin D), ‖v‖ ≤ ∑ i : Fin D, ‖v.ofLp i‖ := fun v => by
    rw [← Real.sqrt_sq (norm_nonneg v), EuclideanSpace.norm_sq_eq]
    exact Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun _ _ => norm_nonneg _,
      Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => norm_nonneg _⟩
  calc ‖Matrix.toEuclideanLin A x‖
      ≤ ∑ i : Fin D, ‖(Matrix.toEuclideanLin A x).ofLp i‖ := hl2_le_l1 _
    _ ≤ ∑ i : Fin D, ∑ j : Fin D, ‖A i j‖ * ‖x‖ := by
        refine Finset.sum_le_sum fun i _ => ?_
        simp only [Matrix.toEuclideanLin_apply, Matrix.mulVec, dotProduct]
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => by
          rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hcoord j) (norm_nonneg _))
    _ = (∑ i : Fin D, ∑ j : Fin D, ‖A i j‖) * ‖x‖ := by
        simp_rw [← Finset.sum_mul]

/-- Uniform pointwise-in-`(X, U₀, V)` fourth-moment bound on `pairAmp` over `SoftClock.iid`. -/
theorem pairAmp_fourth_moment_bound {lam b₀ : ℝ} (hl : 0 < lam) (h₀ : 0 < b₀)
    (P : ℕ → ℝ → ℝ → ℝ) {D : ℕ} (hD : 1 ≤ D) (X w : Fin D → ℝ) (p q : Fin D)
    {C_all : ℝ} (hCa : 0 ≤ C_all)
    (hwind : |wind lam (sourceImage lam b₀) X (w p) (w q)| ≤ C_all)
    (hscale : |pairAmpScale hl h₀ P w p q| ≤ 2) :
    let K := 8 * (2 * (1 + C_all)) ^ 4 + 384 * varianceBill hl b₀ ^ 2
    Integrable (fun Z_pair => |pairAmp hl h₀ P X w Z_pair p q| ^ 2) (SoftClock.iid (Fin D × Fin D)) ∧
    Integrable (fun Z_pair => |pairAmp hl h₀ P X w Z_pair p q| ^ 4) (SoftClock.iid (Fin D × Fin D)) ∧
    (∫ Z_pair, |pairAmp hl h₀ P X w Z_pair p q| ^ 4 ∂SoftClock.iid (Fin D × Fin D)) ≤ K := by
  dsimp only
  haveI : IsProbabilityMeasure (SoftClock.iid (Fin D × Fin D)) := by unfold SoftClock.iid; infer_instance
  have hDge1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have hDinv : (D : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hDge1
  have hdet : |pairAmpDet hl h₀ P X w p q| ≤ 2 * (1 + C_all) := by
    unfold pairAmpDet; rw [abs_mul]
    exact mul_le_mul hscale ((abs_add_le _ _).trans (by rw [abs_one]; linarith)) (abs_nonneg _) (by norm_num)
  have hpw : ∀ Z_pair, |pairAmp hl h₀ P X w Z_pair p q| ≤
      2 * (1 + C_all) + 2 * |sampleField hl h₀ (nativeLocations w) Z_pair (p, q)| := fun Z_pair => by
    rw [pairAmp_eq_det_add]
    refine (abs_add_le _ _).trans (add_le_add hdet ?_)
    have hDnn : (0 : ℝ) ≤ (D : ℝ) := Nat.cast_nonneg D
    rw [abs_mul, abs_mul, abs_of_nonneg (inv_nonneg.mpr hDnn)]
    have hcoeff : |pairAmpScale hl h₀ P w p q| * (D : ℝ)⁻¹ ≤ 2 := by
      have : |pairAmpScale hl h₀ P w p q| * (D : ℝ)⁻¹ ≤ 2 * 1 :=
        mul_le_mul hscale hDinv (inv_nonneg.mpr hDnn) (by norm_num)
      linarith
    exact mul_le_mul_of_nonneg_right hcoeff (abs_nonneg _)
  have hm_pa : Measurable (fun Z_pair => pairAmp hl h₀ P X w Z_pair p q) := by
    unfold pairAmp sampleField
    refine measurable_const.mul (measurable_const.add (Measurable.div_const ?_ _))
    exact Finset.measurable_sum _ fun k _ => measurable_const.mul (measurable_pi_apply k)
  obtain ⟨hi2, hi4, _, hmom4⟩ := draw_moments_le (sampleVector hl h₀ (nativeLocations w)) (p, q)
    (show ‖sampleVector hl h₀ (nativeLocations w) (p, q)‖ ^ 2 ≤ varianceBill hl b₀ from
      transfer_sq hl h₀ (w p) (w q))
  have hpow4 : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → (a + b) ^ 4 ≤ 8 * a ^ 4 + 8 * b ^ 4 := fun a b ha hb => by
    nlinarith [sq_nonneg (a - b), sq_nonneg (a ^ 2 - b ^ 2)]
  have hmaj4 : Integrable (fun Z_pair => 8 * (2 * (1 + C_all)) ^ 4 +
      128 * sampleField hl h₀ (nativeLocations w) Z_pair (p, q) ^ 4) (SoftClock.iid (Fin D × Fin D)) :=
    (integrable_const _).add (hi4.const_mul 128)
  have hpa4_le : ∀ Z_pair, ‖|pairAmp hl h₀ P X w Z_pair p q| ^ 4‖ ≤
      8 * (2 * (1 + C_all)) ^ 4 + 128 * sampleField hl h₀ (nativeLocations w) Z_pair (p, q) ^ 4 := fun Z_pair => by
    rw [Real.norm_of_nonneg (by positivity)]
    refine (pow_le_pow_left₀ (abs_nonneg _) (hpw Z_pair) 4).trans ?_
    refine (hpow4 _ _ (by positivity) (by positivity)).trans ?_
    have hsf4 : |sampleField hl h₀ (nativeLocations w) Z_pair (p, q)| ^ 4 =
        sampleField hl h₀ (nativeLocations w) Z_pair (p, q) ^ 4 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
    rw [show (2 * |sampleField hl h₀ (nativeLocations w) Z_pair (p, q)|) ^ 4 =
        16 * |sampleField hl h₀ (nativeLocations w) Z_pair (p, q)| ^ 4 by ring, hsf4]
    linarith
  have hint4 : Integrable (fun Z_pair => |pairAmp hl h₀ P X w Z_pair p q| ^ 4) (SoftClock.iid (Fin D × Fin D)) :=
    hmaj4.mono' (hm_pa.abs.pow_const 4).aestronglyMeasurable (ae_of_all _ hpa4_le)
  have hint2 : Integrable (fun Z_pair => |pairAmp hl h₀ P X w Z_pair p q| ^ 2) (SoftClock.iid (Fin D × Fin D)) := by
    refine ((integrable_const 1).add hint4).mono' (hm_pa.abs.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun Z_pair => ?_)
    rw [Real.norm_of_nonneg (by positivity), Pi.add_apply]
    nlinarith [sq_nonneg (|pairAmp hl h₀ P X w Z_pair p q| ^ 2 - 1)]
  refine ⟨hint2, hint4, ?_⟩
  refine (integral_mono hint4 hmaj4 fun z => by
    have := hpa4_le z; rwa [Real.norm_of_nonneg (by positivity)] at this).trans ?_
  have hi4' : Integrable (fun z => 128 * sampleField hl h₀ (nativeLocations w) z (p, q) ^ 4)
      (SoftClock.iid (Fin D × Fin D)) := hi4.const_mul 128
  rw [integral_add (integrable_const _) hi4', integral_const, probReal_univ, one_smul, integral_const_mul]
  exact add_le_add le_rfl ((mul_le_mul_of_nonneg_left hmom4 (by norm_num)).trans_eq (by ring))

/-- Fixed-`D` `Integrable ‖O‖⁴` on each fixed-permutation fibre `permSampleMeasure`. -/
theorem permSample_coupling_norm_pow_four_integrable {lam b₀ : ℝ} (hl : 0 < lam) (h₀ : 0 < b₀)
    (P : ℕ → ℝ → ℝ → ℝ) (hP : ∀ n, Measurable (Function.uncurry (P n)))
    {d J₀ J : ℕ} (hd : 1 ≤ d)
    (wSpec : (Fin (2 ^ d) → ℝ) → Fin (2 ^ d) → ℝ) (hwSpec : Measurable wSpec)
    (hJ₀ : 0 < J₀) (hJ : 0 < J)
    (q0 : FactorySpace (2 ^ d) J₀ → Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ) (hq0 : Measurable q0)
    {M_ceil C_all : ℝ} (hCa : 0 ≤ C_all)
    (hceil : ∀ ω, Joint.Core (asBlocks (jointSlot (2 ^ d) J₀ J hJ₀ hJ ω.2.2) (q0 ω)) ((2 ^ d : ℕ) : ℝ) M_ceil)
    (hch : ∀ᵐ X ∂law lam (2 ^ d), ∀ k, |wSpec X k| ≤ chamber lam)
    (hwind : ∀ (X : Fin (2 ^ d) → ℝ), order lam X → ∀ x y, |x| ≤ chamber lam → |y| ≤ chamber lam →
      |wind lam (sourceImage lam b₀) X x y| ≤ C_all)
    (hscale : ∀ w : Fin (2 ^ d) → ℝ, (∀ p, |w p| ≤ chamber lam) →
      ∀ p q, |pairAmpScale hl h₀ P w p q| ≤ 2)
    (perm : Equiv.Perm (Fin (2 ^ d))) :
    Integrable (fun s => ‖(permToEmitter hl h₀ P wSpec hJ₀ hJ q0 perm s).2‖ ^ 4)
      (permSampleMeasure lam (2 ^ d) J₀ J hJ₀ hJ perm) := by
  have hDpos : 0 < 2 ^ d := Nat.two_pow_pos d
  have hD1 : 1 ≤ 2 ^ d := hDpos
  have hD2 : 2 ≤ 2 ^ d := le_trans (by norm_num : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by norm_num) hd)
  obtain ⟨M_G, hMG, hG_bd⟩ := emitterGKernel_chamber_bound hl
  obtain ⟨c_d, hcd, hcd_fl⟩ := diagCellMass_floor hl
  set sc := |selectedBohrCouplingScale (canonicalHeatQ lam)|
  let D := 2 ^ d
  have hD_ge1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD1
  have hpow4 : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → (a + b) ^ 4 ≤ 8 * a ^ 4 + 8 * b ^ 4 := fun a b ha hb => by
    nlinarith [sq_nonneg (a - b), sq_nonneg (a ^ 2 - b ^ 2)]
  let f : EmitterState D → ℝ := fun x => ‖x.2‖ ^ 4
  haveI : IsProbabilityMeasure (law lam D) := WallInverse.probability hl hD2
  haveI : IsProbabilityMeasure (Measure.pi fun _ : Fin J₀ => frameHaar (I := Fin (D / J₀))) :=
    Measure.pi.instIsProbabilityMeasure _
  haveI : IsProbabilityMeasure (Joint.joint (FibreOf (jointSlot D J₀ J hJ₀ hJ perm))) := by
    unfold Joint.joint; exact Measure.pi.instIsProbabilityMeasure _
  haveI : IsProbabilityMeasure (SoftClock.iid (Fin D × Fin D)) := by unfold SoftClock.iid; infer_instance
  haveI : IsProbabilityMeasure (SoftClock.iid (Fin D)) := by unfold SoftClock.iid; infer_instance
  haveI : IsProbabilityMeasure softBohrUniform := soft_bohr_uniform_probability
  haveI : IsProbabilityMeasure (fieldMeasure D) := fieldMeasure_isProbability D
  haveI : IsProbabilityMeasure (permSampleMeasure lam D J₀ J hJ₀ hJ perm) :=
    permSampleMeasure_isProbability hl hD2 hJ₀ hJ perm
  let sl := jointSlot D J₀ J hJ₀ hJ perm
  let W := PermSample D J₀ J hJ₀ hJ perm
  let μW := permSampleMeasure lam D J₀ J hJ₀ hJ perm
  have hm_f : Measurable (fun s : W => f (permToEmitter hl h₀ P wSpec hJ₀ hJ q0 perm s)) :=
    (measurable_snd.norm.pow_const 4).comp (permToEmitter_measurable hl h₀ P hP wSpec hwSpec hJ₀ hJ q0 hq0 perm)
  -- Bound ‖O‖⁴ ≤ D⁶ * ∑ p, ∑ q, ‖O p q‖⁴ by Jensen on finite sum
  have hO_ent_int : ∀ p q : Fin D,
      Integrable (fun s : W => ‖(permToEmitter hl h₀ P wSpec hJ₀ hJ q0 perm s).2 p q‖ ^ 4) μW := by
    intro p q
    have hme : Measurable (fun s : W => ‖(permToEmitter hl h₀ P wSpec hJ₀ hJ q0 perm s).2 p q‖ ^ 4) := by
      have hc : Continuous (fun M : Matrix (Fin D) (Fin D) ℂ => ‖M p q‖ ^ 4) :=
        ((continuous_id : Continuous (id : Matrix (Fin D) (Fin D) ℂ → Matrix (Fin D) (Fin D) ℂ)).matrix_elem p q).norm.pow 4
      exact hc.measurable.comp (measurable_snd.comp (permToEmitter_measurable hl h₀ P hP wSpec hwSpec hJ₀ hJ q0 hq0 perm))
    by_cases hpq : p = q
    · subst hpq
      let K_d := (sc * M_G / Real.sqrt c_d) ^ 4
      have hZ_int : Integrable (fun s : W => K_d *
          SoftClock.draw (SoftClock.diagonalVector hl h₀ hDpos) s.2.2.1 p ^ 4) μW := by
        obtain ⟨_, hi4, _, _⟩ := draw_moments_le (SoftClock.diagonalVector hl h₀ hDpos) p
          (SoftClock.diagonal_le hl h₀ hDpos p)
        have h1 : Integrable (fun y : (Fin D → ℝ) × ℝ =>
            SoftClock.draw (SoftClock.diagonalVector hl h₀ hDpos) y.1 p ^ 4)
            ((SoftClock.iid (Fin D)).prod softBohrUniform) := hi4.comp_fst softBohrUniform
        have h2 : Integrable (fun fld : FieldSpace D =>
            SoftClock.draw (SoftClock.diagonalVector hl h₀ hDpos) fld.2.1 p ^ 4) (fieldMeasure D) :=
          h1.comp_snd (SoftClock.iid (Fin D × Fin D))
        exact (h2.comp_snd _).const_mul K_d
      refine hZ_int.mono' hme.aestronglyMeasurable ?_
      have hch_W : ∀ᵐ s : W ∂μW, ∀ k, |wSpec s.1.1.1 k| ≤ chamber lam :=
        Measure.quasiMeasurePreserving_fst.ae
          (Measure.quasiMeasurePreserving_fst.ae (Measure.quasiMeasurePreserving_fst.ae hch))
      refine hch_W.mono fun s hs => ?_
      rw [Real.norm_of_nonneg (by positivity)]
      unfold permToEmitter emitterCoupling selectedBohrCoupling fullPhysMat fullPhysLin fullPhysConst
        offDiagMat fullDiagMat
      simp only [Matrix.smul_apply, smul_eq_mul, Matrix.add_apply, Matrix.diagonal_apply_eq, ↓reduceIte,
        mul_zero, zero_add, add_zero, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div]
      have hG_le : |nativeGKernel lam (wSpec s.1.1.1 p) (wSpec s.1.1.1 p)| ≤ M_G := by
        rw [abs_of_nonneg (hG_bd _ _ (hs p) (hs p)).1]; exact (hG_bd _ _ (hs p) (hs p)).2
      have hden : Real.sqrt c_d ≤ |Real.sqrt ((D : ℝ) * diagCellMass hl hDpos p)| := by
        rw [abs_of_nonneg (Real.sqrt_nonneg _)]
        exact Real.sqrt_le_sqrt (by nlinarith [hcd_fl hDpos p])
      have hsc_le : sc * |nativeGKernel lam (wSpec s.1.1.1 p) (wSpec s.1.1.1 p)| *
          (|SoftClock.draw (SoftClock.diagonalVector hl h₀ hDpos) s.2.2.1 p| /
            |Real.sqrt ((D : ℝ) * diagCellMass hl hDpos p)|) ≤
          (sc * M_G / Real.sqrt c_d) * |SoftClock.draw (SoftClock.diagonalVector hl h₀ hDpos) s.2.2.1 p| := by
        have hd1 : |SoftClock.draw (SoftClock.diagonalVector hl h₀ hDpos) s.2.2.1 p| /
            |Real.sqrt ((D : ℝ) * diagCellMass hl hDpos p)| ≤
            |SoftClock.draw (SoftClock.diagonalVector hl h₀ hDpos) s.2.2.1 p| / Real.sqrt c_d :=
          div_le_div_of_nonneg_left (abs_nonneg _) (Real.sqrt_pos.mpr hcd) hden
        calc sc * |nativeGKernel lam (wSpec s.1.1.1 p) (wSpec s.1.1.1 p)| *
              (|SoftClock.draw (SoftClock.diagonalVector hl h₀ hDpos) s.2.2.1 p| /
                |Real.sqrt ((D : ℝ) * diagCellMass hl hDpos p)|)
            ≤ sc * M_G * (|SoftClock.draw (SoftClock.diagonalVector hl h₀ hDpos) s.2.2.1 p| / Real.sqrt c_d) := by
              gcongr
          _ = _ := by ring
      rw [← mul_assoc]
      calc (sc * |nativeGKernel lam (wSpec s.1.1.1 p) (wSpec s.1.1.1 p)| *
              (|SoftClock.draw (SoftClock.diagonalVector hl h₀ hDpos) s.2.2.1 p| /
                |Real.sqrt ((D : ℝ) * diagCellMass hl hDpos p)|)) ^ 4 ≤
            ((sc * M_G / Real.sqrt c_d) *
              |SoftClock.draw (SoftClock.diagonalVector hl h₀ hDpos) s.2.2.1 p|) ^ 4 :=
            pow_le_pow_left₀ (by positivity) hsc_le 4
        _ = K_d * SoftClock.draw (SoftClock.diagonalVector hl h₀ hDpos) s.2.2.1 p ^ 4 := by
            rw [mul_pow, show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]; dsimp only [K_d]; ring
    · -- Off-diagonal `p ≠ q`: integrate `|O p q|⁴` via Tonelli (`lintegral_prod`)
      refine ⟨hme.aestronglyMeasurable, ?_⟩
      unfold HasFiniteIntegral μW permSampleMeasure
      rw [lintegral_prod _ hme.enorm.aemeasurable]
      let A := sc * M_G * Real.sqrt M_ceil
      let C_conn := 2 * sc
      let C_pa4 := 8 * (2 * (1 + C_all)) ^ 4 + 384 * varianceBill hl b₀ ^ 2
      let B_tot := 8 * A ^ 4 * C_pa4 + 8 * C_conn ^ 4
      have hB_nn : 0 ≤ B_tot := by positivity
      have hX_good : ∀ᵐ X ∂law lam D, order lam X ∧ ∀ k, |wSpec X k| ≤ chamber lam :=
        (WallInverse.inside lam D).and hch
      let μBase := ((law lam D).prod (Measure.pi fun _ : Fin J₀ => frameHaar (I := Fin (D / J₀)))).prod
        (Joint.joint (FibreOf sl))
      have hbase_good : ∀ᵐ y ∂μBase, order lam y.1.1 ∧ ∀ k, |wSpec y.1.1 k| ≤ chamber lam :=
        Measure.quasiMeasurePreserving_fst.ae (Measure.quasiMeasurePreserving_fst.ae hX_good)
      have hζ_ae : ∀ᵐ fld ∂fieldMeasure D, fld.2.2 ∈ Icc (1 : ℝ) 2 :=
        Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_snd.ae
          (ae_restrict_mem measurableSet_Icc))
      have hinner : ∀ᵐ y ∂μBase,
          (∫⁻ fld, ‖‖(permToEmitter hl h₀ P wSpec hJ₀ hJ q0 perm (y, fld)).2 p q‖ ^ 4‖ₑ ∂fieldMeasure D) ≤
            ENNReal.ofReal B_tot := by
        refine hbase_good.mono fun y ⟨hord, hwy⟩ => ?_
        obtain ⟨_, hpa_i4, hpa_m4⟩ := pairAmp_fourth_moment_bound hl h₀ P hD1 y.1.1 (wSpec y.1.1) p q hCa
          (hwind y.1.1 hord _ _ (hwy p) (hwy q)) (hscale (wSpec y.1.1) hwy p q)
        have hpa_fld_i4 : Integrable (fun fld : FieldSpace D =>
            |pairAmp hl h₀ P y.1.1 (wSpec y.1.1) fld.1 p q| ^ 4) (fieldMeasure D) :=
          hpa_i4.comp_fst _
        have hmaj_i : Integrable (fun fld : FieldSpace D =>
            8 * A ^ 4 * |pairAmp hl h₀ P y.1.1 (wSpec y.1.1) fld.1 p q| ^ 4 + 8 * C_conn ^ 4) (fieldMeasure D) :=
          (hpa_fld_i4.const_mul _).add (integrable_const _)
        have hle_ae : ∀ᵐ fld ∂fieldMeasure D,
            ‖‖(permToEmitter hl h₀ P wSpec hJ₀ hJ q0 perm (y, fld)).2 p q‖ ^ 4‖ₑ ≤
              ENNReal.ofReal (8 * A ^ 4 * |pairAmp hl h₀ P y.1.1 (wSpec y.1.1) fld.1 p q| ^ 4 + 8 * C_conn ^ 4) := by
          refine hζ_ae.mono fun fld hζ => ?_
          rw [Real.enorm_eq_ofReal (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hoff := emitterCoupling_offDiag_eq hl h₀ P hDpos sl y.1.1 (wSpec y.1.1) y.2 fld
            (q0 (y.1.1, y.1.2, perm)) hpq (hwy p) (hwy q)
          have hpre_le : ‖emitterCouplingPre hl h₀ P sl y.1.1 (wSpec y.1.1) y.2 fld.1
              (q0 (y.1.1, y.1.2, perm)) p q‖ ≤ A * |pairAmp hl h₀ P y.1.1 (wSpec y.1.1) fld.1 p q| := by
            unfold emitterCouplingPre selectedBohrCoupling fullPhysLin offDiagMat
            simp only [Matrix.smul_apply, smul_eq_mul, hpq, ↓reduceIte, norm_mul, Complex.norm_real, Real.norm_eq_abs]
            have hG1 := hG_bd _ _ (hwy p) (hwy q)
            have hB1 := blockFrameConj_entry_norm_le sl y.2 (q0 (y.1.1, y.1.2, perm))
              (hceil (y.1.1, y.1.2, perm)) p q
            rw [abs_of_nonneg hG1.1, ← mul_assoc, ← mul_assoc]
            calc sc * nativeGKernel lam (wSpec y.1.1 p) (wSpec y.1.1 q) *
                  |pairAmp hl h₀ P y.1.1 (wSpec y.1.1) fld.1 p q| *
                    ‖blockFrameConj sl y.2 (q0 (y.1.1, y.1.2, perm)) p q‖
                ≤ sc * M_G * |pairAmp hl h₀ P y.1.1 (wSpec y.1.1) fld.1 p q| * Real.sqrt M_ceil := by
                  gcongr; exact hG1.2
              _ = A * |pairAmp hl h₀ P y.1.1 (wSpec y.1.1) fld.1 p q| := by ring
          have hadd_le : ‖((selectedBohrCouplingScale (canonicalHeatQ lam) *
              (Real.exp (-(D : ℝ)) / (D : ℝ) * fld.2.2) : ℝ) : ℂ)‖ ≤ C_conn := by
            have hζ_nn : 0 ≤ fld.2.2 := by linarith [hζ.1]
            have hDp : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hDpos
            rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul, abs_div,
              abs_of_pos (Real.exp_pos (-(D : ℝ))), abs_of_pos hDp, abs_of_nonneg hζ_nn]
            have hexp : Real.exp (-(D : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [Nat.cast_nonneg (α := ℝ) D])
            have hdiv : Real.exp (-(D : ℝ)) / (D : ℝ) ≤ 1 :=
              (div_le_one (Nat.cast_pos.mpr hDpos)).mpr (hexp.trans hD_ge1)
            calc |selectedBohrCouplingScale (canonicalHeatQ lam)| * (Real.exp (-(D : ℝ)) / (D : ℝ) * fld.2.2)
                ≤ |selectedBohrCouplingScale (canonicalHeatQ lam)| * (1 * 2) := by gcongr; exact hζ.2
              _ = C_conn := by dsimp only [C_conn, sc]; ring
          have htri : ‖(permToEmitter hl h₀ P wSpec hJ₀ hJ q0 perm (y, fld)).2 p q‖ ≤
              A * |pairAmp hl h₀ P y.1.1 (wSpec y.1.1) fld.1 p q| + C_conn := by
            change ‖emitterCoupling hl h₀ P hDpos sl y.1.1 (wSpec y.1.1) y.2 fld (q0 (y.1.1, y.1.2, perm)) p q‖ ≤ _
            rw [hoff]; exact (norm_add_le _ _).trans (add_le_add hpre_le hadd_le)
          refine (pow_le_pow_left₀ (norm_nonneg _) htri 4).trans ?_
          refine (hpow4 _ _ (by positivity) (by positivity)).trans ?_
          rw [mul_pow]; linarith
        refine (lintegral_mono_ae hle_ae).trans ?_
        rw [← ofReal_integral_eq_lintegral_ofReal hmaj_i (ae_of_all _ fun _ => by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [integral_add (hpa_fld_i4.const_mul _) (integrable_const _), integral_const_mul,
          integral_const, probReal_univ, one_smul]
        have hcomp_eq : (∫ fld : FieldSpace D, |pairAmp hl h₀ P y.1.1 (wSpec y.1.1) fld.1 p q| ^ 4 ∂fieldMeasure D) =
            ∫ Z_pair, |pairAmp hl h₀ P y.1.1 (wSpec y.1.1) Z_pair p q| ^ 4 ∂SoftClock.iid (Fin D × Fin D) := by
          unfold fieldMeasure; rw [integral_prod _ hpa_fld_i4]
          simp only [integral_const, probReal_univ, one_smul]
        rw [hcomp_eq]; dsimp only [B_tot]; gcongr
      refine (lintegral_mono_ae hinner).trans_lt ?_
      rw [lintegral_const, measure_univ, mul_one]
      exact ENNReal.ofReal_lt_top
  have hsum_int : Integrable (fun s : W => ∑ r : Fin D × Fin D,
      ‖(permToEmitter hl h₀ P wSpec hJ₀ hJ q0 perm s).2 r.1 r.2‖ ^ 4) μW :=
    integrable_finset_sum _ fun r _ => hO_ent_int r.1 r.2
  refine (hsum_int.const_mul ((D : ℝ) ^ 8)).mono' hm_f.aestronglyMeasurable (ae_of_all _ fun s => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have h1 := l2_opNorm_le_sum_abs (permToEmitter hl h₀ P wSpec hJ₀ hJ q0 perm s).2
  rw [← Fintype.sum_prod_type'] at h1
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 4
  have hcs1 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin D × Fin D)))
    (f := fun r => ‖(permToEmitter hl h₀ P wSpec hJ₀ hJ q0 perm s).2 r.1 r.2‖)
  have hcs2 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin D × Fin D)))
    (f := fun r => ‖(permToEmitter hl h₀ P wSpec hJ₀ hJ q0 perm s).2 r.1 r.2‖ ^ 2)
  have hcard : ((Finset.univ : Finset (Fin D × Fin D)).card : ℝ) = (D : ℝ) ^ 2 := by
    simp [sq]
  rw [hcard] at hcs1 hcs2
  have h4_le : (∑ r : Fin D × Fin D, ‖(permToEmitter hl h₀ P wSpec hJ₀ hJ q0 perm s).2 r.1 r.2‖) ^ 4 ≤
      (D : ℝ) ^ 6 * ∑ r : Fin D × Fin D, ‖(permToEmitter hl h₀ P wSpec hJ₀ hJ q0 perm s).2 r.1 r.2‖ ^ 4 := by
    have hsum_nn : 0 ≤ (∑ r : Fin D × Fin D, ‖(permToEmitter hl h₀ P wSpec hJ₀ hJ q0 perm s).2 r.1 r.2‖) ^ 2 := sq_nonneg _
    have hp := pow_le_pow_left₀ hsum_nn hcs1 2
    rw [show ((∑ r : Fin D × Fin D, ‖(permToEmitter hl h₀ P wSpec hJ₀ hJ q0 perm s).2 r.1 r.2‖) ^ 2) ^ 2 =
        (∑ r : Fin D × Fin D, ‖(permToEmitter hl h₀ P wSpec hJ₀ hJ q0 perm s).2 r.1 r.2‖) ^ 4 by ring, mul_pow] at hp
    refine hp.trans ((mul_le_mul_of_nonneg_left hcs2 (by positivity)).trans ?_)
    have hpow : ∀ x : ℝ, (x ^ 2) ^ 2 = x ^ 4 := fun _ => by ring
    simp_rw [hpow]; rw [← mul_assoc]; exact le_of_eq (by ring)
  exact h2.trans (h4_le.trans (mul_le_mul_of_nonneg_right
    (by nlinarith [pow_nonneg (show (0 : ℝ) ≤ D by positivity) 6, sq_nonneg ((D : ℝ) - 1)])
    (Finset.sum_nonneg fun _ _ => by positivity)))

/-- Convert `Integrable (‖f ·‖ ^ 4)` to `MemLp f 4`. -/
theorem memLp_four_of_integrable_norm_pow_four {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} {f : α → E} (hf : AEStronglyMeasurable f μ)
    (hi : Integrable (fun x => ‖f x‖ ^ 4) μ) : MemLp f 4 μ := by
  refine ⟨hf, ?_⟩
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num : (4 : ℝ≥0∞) ≠ 0) ENNReal.ofNat_ne_top]
  simp only [ENNReal.toReal_ofNat]
  refine ENNReal.rpow_lt_top_of_nonneg (by norm_num) ?_
  have hfin := hi.hasFiniteIntegral
  rw [hasFiniteIntegral_iff_enorm] at hfin
  refine (lt_of_eq_of_lt ?_ hfin).ne
  refine lintegral_congr fun x => ?_
  rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast, enorm_pow, enorm_norm]

/-- Fixed-`D` `MemLp O 4` on each fixed-permutation fibre `permSampleMeasure`. -/
theorem permSample_coupling_memLp_four {lam b₀ : ℝ} (hl : 0 < lam) (h₀ : 0 < b₀)
    (P : ℕ → ℝ → ℝ → ℝ) (hP : ∀ n, Measurable (Function.uncurry (P n)))
    {d J₀ J : ℕ} (hd : 1 ≤ d)
    (wSpec : (Fin (2 ^ d) → ℝ) → Fin (2 ^ d) → ℝ) (hwSpec : Measurable wSpec)
    (hJ₀ : 0 < J₀) (hJ : 0 < J)
    (q0 : FactorySpace (2 ^ d) J₀ → Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ) (hq0 : Measurable q0)
    {M_ceil C_all : ℝ} (hCa : 0 ≤ C_all)
    (hceil : ∀ ω, Joint.Core (asBlocks (jointSlot (2 ^ d) J₀ J hJ₀ hJ ω.2.2) (q0 ω)) ((2 ^ d : ℕ) : ℝ) M_ceil)
    (hch : ∀ᵐ X ∂law lam (2 ^ d), ∀ k, |wSpec X k| ≤ chamber lam)
    (hwind : ∀ (X : Fin (2 ^ d) → ℝ), order lam X → ∀ x y, |x| ≤ chamber lam → |y| ≤ chamber lam →
      |wind lam (sourceImage lam b₀) X x y| ≤ C_all)
    (hscale : ∀ w : Fin (2 ^ d) → ℝ, (∀ p, |w p| ≤ chamber lam) →
      ∀ p q, |pairAmpScale hl h₀ P w p q| ≤ 2)
    (perm : Equiv.Perm (Fin (2 ^ d))) :
    MemLp (fun s => (permToEmitter hl h₀ P wSpec hJ₀ hJ q0 perm s).2) 4
      (permSampleMeasure lam (2 ^ d) J₀ J hJ₀ hJ perm) :=
  memLp_four_of_integrable_norm_pow_four
    (measurable_snd.comp (permToEmitter_measurable hl h₀ P hP wSpec hwSpec hJ₀ hJ q0 hq0 perm)).aestronglyMeasurable
    (permSample_coupling_norm_pow_four_integrable hl h₀ P hP hd wSpec hwSpec hJ₀ hJ q0 hq0 hCa hceil hch hwind hscale perm)

/-- Fixed-`D` `MemLp O 4` for `emitterLaw` on the eventual chamber-bounded tail. -/
theorem emitterCoupling_memLp_four {lam b₀ : ℝ} (hl : 0 < lam) (h₀ : 0 < b₀)
    (P : ℕ → ℝ → ℝ → ℝ) (hP : ∀ n, Measurable (Function.uncurry (P n)))
    {d J₀ J : ℕ} (hd : 1 ≤ d) {L_rate : ℝ} (hL : 0 ≤ L_rate) (r : Fin (2 ^ d) → Fin (2 ^ d) → ℝ)
    (wSpec : (Fin (2 ^ d) → ℝ) → Fin (2 ^ d) → ℝ) (hwSpec : Measurable wSpec)
    (hJ₀ : 0 < J₀) (hJ : 0 < J)
    (q0 : FactorySpace (2 ^ d) J₀ → Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ) (hq0 : Measurable q0)
    {M_ceil C_all : ℝ} (hCa : 0 ≤ C_all)
    (hceil : ∀ ω, Joint.Core (asBlocks (jointSlot (2 ^ d) J₀ J hJ₀ hJ ω.2.2) (q0 ω)) ((2 ^ d : ℕ) : ℝ) M_ceil)
    (hch : ∀ᵐ X ∂law lam (2 ^ d), ∀ k, |wSpec X k| ≤ chamber lam)
    (hwind : ∀ (X : Fin (2 ^ d) → ℝ), order lam X → ∀ x y, |x| ≤ chamber lam → |y| ≤ chamber lam →
      |wind lam (sourceImage lam b₀) X x y| ≤ C_all)
    (hscale : ∀ w : Fin (2 ^ d) → ℝ, (∀ p, |w p| ≤ chamber lam) →
      ∀ p q, |pairAmpScale hl h₀ P w p q| ≤ 2) :
    MemLp (fun x : EmitterState (2 ^ d) => x.2) 4
      (emitterLaw hl h₀ P L_rate r wSpec hJ₀ hJ q0) :=
  memLp_four_of_integrable_norm_pow_four measurable_snd.aestronglyMeasurable
    (integrable_and_integral_emitterLaw hl h₀ P hP hL r wSpec hwSpec hJ₀ hJ q0 hq0
      (measurable_snd.norm.pow_const 4)
      (permSample_coupling_norm_pow_four_integrable hl h₀ P hP hd wSpec hwSpec hJ₀ hJ q0 hq0 hCa hceil hch hwind hscale)).1

end MomentsAndMemLp

end SixBirdsBH.Replica.Gravitational.WallChart
