import SixBirdsBH.Replica.Gravitational.BohrRetainedChannels
import SixBirdsBH.Replica.Gravitational.BohrDecoderNorm

/-! The completed radiation-only decoder and its reference-uniform error
on the actual retained finite instrument. -/
noncomputable section
open Matrix Finset SixBirdsQGGR SixBirdsBH.Recovery SixBirdsBH.Replica.Scrambling SixBirdsBH.Evaporation
open scoped Matrix BigOperators Kronecker ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace SixBirdsBH.Replica.Gravitational

variable {I R : Type*} [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]

theorem bohr_polar_decoded_trace_bound {Q : Type*} [Fintype Q] [DecidableEq Q]
    (ground : I) {η : ℝ} (hη₀ : 0 ≤ η) (hη₁ : η < 1)
    (M : KrausFamily I R I)
    (hlo : (1 - η) • (1 : Matrix I I ℂ) ≤ (M.op ground)ᴴ * M.op ground)
    (hhi : (M.op ground)ᴴ * M.op ground ≤ 1) (X : Matrix (Q × I) (Q × I) ℂ) :
    let A := M.op ground
    let hA := (bohr_polar_ground_gram_bounds A hη₀ hη₁ hlo hhi).1
    let D := bohrPolarDecoder A hA ground
    traceNorm (krausMap (((M.comp D).withReference Q).op) X - X) ≤
      (2 * (1 - Real.sqrt (1 - η)) + η) * traceNorm X := by
  let A := M.op ground
  let S := CFC.sqrt (Aᴴ * A)
  let hA := (bohr_polar_ground_gram_bounds A hη₀ hη₁ hlo hhi).1
  let D := bohrPolarDecoder A hA ground
  let C := M.comp D
  let k₀ : I × Option R := (ground, none)
  let Fail := {k : I × Option R // k ≠ k₀}
  have hS : Sᴴ = S := ((CFC.sqrt_nonneg (Aᴴ * A)).posSemidef.isHermitian).eq
  have hSS : S * S = Aᴴ * A := CFC.sqrt_mul_sqrt_self _ hA.posSemidef.nonneg
  have hpass : C.op k₀ = S := bohr_polar_decoder_ground_branch A hA ground
  let F (k : Fail) : Matrix I I ℂ := C.op k.val
  have hF : (∑ k, (F k)ᴴ * F k) ≤ η • (1 : Matrix I I ℂ) := by
    have hsum : (∑ k : Fail, (F k)ᴴ * F k) =
        ∑ k ∈ univ.erase k₀, (C.op k)ᴴ * C.op k :=
      (Finset.sum_subtype (p := fun k : I × Option R => k ≠ k₀) (univ.erase k₀)
        (fun _ => by simp) (fun k => (C.op k)ᴴ * C.op k)).symm
    have htotal := Finset.sum_erase_add (s := (univ : Finset (I × Option R)))
      (fun k => (C.op k)ᴴ * C.op k) (mem_univ k₀)
    dsimp only at htotal
    rw [C.complete, hpass, hS, hSS] at htotal
    rw [hsum, eq_sub_of_add_eq htotal]
    apply Matrix.le_iff.mpr
    convert Matrix.le_iff.mp hlo using 1
    rw [sub_smul, one_smul]
    abel
  let L := (1 : Matrix Q Q ℂ) ⊗ₖ S
  let FQ (k : Fail) := (1 : Matrix Q Q ℂ) ⊗ₖ F k
  have hfull : krausMap (C.withReference Q).op X = L * X * Lᴴ + krausMap FQ X := by
    have hsum : (∑ k : Fail, FQ k * X * (FQ k)ᴴ) =
        ∑ k ∈ univ.erase k₀, (C.withReference Q).op k * X * ((C.withReference Q).op k)ᴴ :=
      (Finset.sum_subtype (p := fun k : I × Option R => k ≠ k₀) (univ.erase k₀)
        (fun _ => by simp)
        (fun k => (C.withReference Q).op k * X * ((C.withReference Q).op k)ᴴ)).symm
    unfold krausMap
    rw [hsum, add_comm, ← Finset.sum_erase_add (s := (univ : Finset (I × Option R))) _
      (mem_univ k₀)]
    congr 1
    change (1 ⊗ₖ C.op k₀) * X * (1 ⊗ₖ C.op k₀)ᴴ = _
    rw [hpass]
  obtain ⟨_, hSn, hdn⟩ := bohr_polar_ground_gram_bounds A hη₀ hη₁ hlo hhi
  change traceNorm (krausMap (C.withReference Q).op X - X) ≤ _
  rw [hfull]
  exact bohr_flagged_recovery_reference_bound S F hS hSn hdn hη₀ hF X

/-- The ideal polar decoder runs on the retained radiation alone. Both
the source Gram and the decoded channel refer to the same finite history.
The error covers arbitrary trace-class matrix inputs and finite references. -/
theorem bohr_retained_ideal_decoder_error (E : I → ℝ) (O : Matrix I I ℂ) (g Ω : ℝ)
    {δ η : ℝ} (hδ : 0 ≤ δ) (hs : Function.Injective E) (ground : I) (n : ℕ)
    (hη₀ : 0 ≤ η) (hη₁ : η < 1)
    (hPop : ∀ i, bohrExcitedPopulation ground
      (bohrTickDensity E O g Ω hδ (SixBirdsBH.Evaporation.basisState i) n) ≤ η) :
    let M := bohrRetainedRadiationChannel E O g Ω hδ n
    ∃ D : KrausFamily (BohrRadiation E n) I (Option (BohrRadiation E n)),
      ∀ (r : ℕ) (X : Matrix (Fin r × I) (Fin r × I) ℂ),
        traceNorm (krausMap (((M.comp D).withReference (Fin r)).op) X - X) ≤
          (2 * (1 - Real.sqrt (1 - η)) + η) * traceNorm X := by
  let M := bohrRetainedRadiationChannel E O g Ω hδ n
  obtain ⟨hlo, hhi⟩ := bohr_retained_ground_gram E O g Ω hδ hs ground n hPop
  let A := M.op ground
  let hA := (bohr_polar_ground_gram_bounds A hη₀ hη₁ hlo hhi).1
  let D := bohrPolarDecoder A hA ground
  refine ⟨D, fun _ X => ?_⟩
  exact bohr_polar_decoded_trace_bound ground hη₀ hη₁ M hlo hhi X

omit [DecidableEq I] in
private theorem bohr_unit_reference_marginal (ρ : Density I) :
    bohrBodyMarginal ((basisState ()).tensor ρ) = ρ := by
  apply density_ext
  ext i j
  simp [bohrBodyMarginal, Density.reindex, Density.marginalRight, partialTraceRight, Density.tensor,
    basisState, Density.pure, Matrix.vecMulVec_apply]

/-- At any fixed simple draw of the stated PLUS source, a source-known
ideal radiation-only decoder has diamond error at most a geometrically
vanishing bound. The decoder uses no input-dependent choices. -/
theorem plus_bohr_ideal_decoder_error {D : ℕ} (hD : 2 ≤ D) (E : Fin D → ℝ)
    (B : Matrix (Fin D) (Fin D) ℂ) {q Φ g Ω ξ cap δ : ℝ}
    (hq₀ : 0 < q) (hq₁ : q < 1) (hΦ : 0 < Φ) (hg : 0 < g) (hΩ : 0 < Ω)
    (hξ : ξ ∈ Set.Icc 1 2) (hcap : 0 ≤ cap) (hE : ∀ i, E i ∈ Set.Icc 0 cap)
    (hδ : 0 < δ) (hs : Function.Injective (plusBohrEnergy E Φ ξ)) {n : ℕ} (hn : 0 < n) :
    let Ep := plusBohrEnergy E Φ ξ
    let O := selectedBohrCoupling q (plusBohrCoupling B)
    let C := g ^ 2 * ‖O‖ ^ 2
    let κ := plusBohrGroundRate D q Φ g Ω cap
    let θ := min (1 / 2) (κ * (δ / (1 + δ * C)))
    let M := bohrRetainedRadiationChannel Ep O g Ω hδ.le n
    0 < θ ∧ θ ≤ 1 / 2 ∧
      ∃ decoder : KrausFamily (BohrRadiation Ep n) (Fin D) (Option (BohrRadiation Ep n)),
        ∀ (r : ℕ) (X : Matrix (Fin r × Fin D) (Fin r × Fin D) ℂ),
          traceNorm (krausMap (((M.comp decoder).withReference (Fin r)).op) X - X) ≤
            3 * (1 - θ) ^ n * traceNorm X := by
  dsimp only
  let Ep := plusBohrEnergy E Φ ξ
  let O := selectedBohrCoupling q (plusBohrCoupling B)
  let θ := min (1 / 2) (plusBohrGroundRate D q Φ g Ω cap *
    (δ / (1 + δ * (g ^ 2 * ‖O‖ ^ 2))))
  let η := (1 - θ) ^ n
  let z : Fin D := ⟨0, by omega⟩
  have hAbs (ρ : Density (Fin D)) : 0 < θ ∧ θ ≤ 1 / 2 ∧
      bohrExcitedPopulation z (bohrTickDensity Ep O g Ω hδ.le ρ n) ≤ η := by
    have h := plus_bohr_excited_population_bound hD E B hq₀ hq₁ hΦ hg hΩ hξ hcap hE hδ hs
      ((basisState ()).tensor ρ) n
    dsimp only at h
    rw [bohr_tick_reference_marginal, bohr_unit_reference_marginal] at h
    exact h
  obtain ⟨hθ₀, hθ₁, _⟩ := hAbs (basisState z)
  have hq : 0 ≤ 1 - θ := by linarith
  have hη₀ : 0 ≤ η := pow_nonneg hq _
  have hη₁ : η < 1 := pow_lt_one₀ hq (by linarith) hn.ne'
  obtain ⟨Drec, hDrec⟩ := bohr_retained_ideal_decoder_error Ep O g Ω hδ.le hs z n hη₀ hη₁
    (fun i => (hAbs (basisState i)).2.2)
  refine ⟨hθ₀, hθ₁, Drec, fun r X => (hDrec r X).trans ?_⟩
  have hz : 1 - η ≤ Real.sqrt (1 - η) := Real.le_sqrt_of_sq_le
    (by nlinarith only [mul_nonneg hη₀ (sub_nonneg.mpr hη₁.le)])
  exact mul_le_mul_of_nonneg_right (by linarith [hz]) (traceNorm_nonneg_all X)

/-- On each admitted simple PLUS draw, for every positive tolerance all
sufficiently late ticks have a radiation-only decoder within that diamond
tolerance, uniformly in the input and reference. -/
theorem plus_bohr_ideal_decoder_eventually {D : ℕ} (hD : 2 ≤ D) (E : Fin D → ℝ)
    (B : Matrix (Fin D) (Fin D) ℂ) {q Φ g Ω ξ cap δ τ : ℝ}
    (hq₀ : 0 < q) (hq₁ : q < 1) (hΦ : 0 < Φ) (hg : 0 < g) (hΩ : 0 < Ω)
    (hξ : ξ ∈ Set.Icc 1 2) (hcap : 0 ≤ cap) (hE : ∀ i, E i ∈ Set.Icc 0 cap)
    (hδ : 0 < δ) (hs : Function.Injective (plusBohrEnergy E Φ ξ)) (hτ : 0 < τ) :
    let Ep := plusBohrEnergy E Φ ξ
    let O := selectedBohrCoupling q (plusBohrCoupling B)
    ∃ N : ℕ, ∀ n ≥ N,
      ∃ decoder : KrausFamily (BohrRadiation Ep n) (Fin D) (Option (BohrRadiation Ep n)),
        ∀ (r : ℕ) (X : Matrix (Fin r × Fin D) (Fin r × Fin D) ℂ),
          traceNorm (krausMap (KrausFamily.withReference (Fin r)
            ((bohrRetainedRadiationChannel Ep O g Ω hδ.le n).comp decoder)).op X - X) ≤
            τ * traceNorm X := by
  let O := selectedBohrCoupling q (plusBohrCoupling B)
  let θ := min (1 / 2) (plusBohrGroundRate D q Φ g Ω cap *
    (δ / (1 + δ * (g ^ 2 * ‖O‖ ^ 2))))
  have h := plus_bohr_ideal_decoder_error hD E B hq₀ hq₁ hΦ hg hΩ hξ hcap hE hδ hs Nat.one_pos
  have hp : 0 < θ := h.1
  have hu : θ ≤ 1 / 2 := h.2.1
  have hlim : Filter.Tendsto (fun n : ℕ => 3 * (1 - θ) ^ n) Filter.atTop (nhds 0) := by
    have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ 1 - θ by linarith)
      (show 1 - θ < 1 by linarith)
    simpa using ht.const_mul (3 : ℝ)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp hlim).2 τ hτ)
  refine ⟨max N 1, fun n hn => ?_⟩
  have hn₀ : 0 < n := (le_max_right N 1).trans hn
  obtain ⟨_, _, decoder, hdec⟩ := plus_bohr_ideal_decoder_error hD E B
    hq₀ hq₁ hΦ hg hΩ hξ hcap hE hδ hs hn₀
  exact ⟨decoder, fun r X => (hdec r X).trans
    (mul_le_mul_of_nonneg_right (hN n ((le_max_left N 1).trans hn)).le (traceNorm_nonneg_all X))⟩

#print axioms bohr_retained_ideal_decoder_error
#print axioms plus_bohr_ideal_decoder_error
#print axioms plus_bohr_ideal_decoder_eventually

end SixBirdsBH.Replica.Gravitational
