import SixBirdsBH.Replica.Gravitational.WallChartNativeForm

/-!
# M4B.3 Exact 12-Cactus Cancellation and Uniform `L²` Coercivity of `T_{full,0}`

Establishes the exact 12-cactus cancellation identity at `θ = 0` connecting the projected
three-color cubic norm to the four-term native response form `nativeFourTermForm hl 0`, and
deduces uniform head-independent `L²` coercivity of `cyclicTOp hl h 0` on `HermCyclicHead h`:

1. `pi_integral_fin5` and `qLaw_pi_perm_eq`: permutation invariance of iterated `qLaw` integrals.
2. `synchronizedTrace_cubicBasis_inner`: exact 12-cactus expansion of
   `τ((cubicBasisWord 1 1 1 q d)^* * cubicBasisWord 1 1 1 q e)` into
   `(1 / 16) * nativeFourTermForm hl 0 (F_d d) (F_d e) + ∫∫ a₀(F_d d) * a₀(F_d e) dμ²`.
3. `projected_cubic_eq_nativeFourTermForm_zero`: exact cancellation
   `16 * ‖cubicWordNat q ψ - proj1B q ψ‖₂² = nativeFourTermForm hl 0 (dressedCubicKernel lam ψ) (dressedCubicKernel lam ψ)`.
4. `nativeFourTermForm_zero_dressed_coercive`: immediate transfer of `cubic_projected_coercive_eta3`
   giving `16 * (1 - q^4)^3 * ‖dressedCubicKernel lam ψ‖_{L²(μ⁴)}² ≤ nativeFourTermForm hl 0 F_ψ F_ψ`.
5. `nativeFourTermForm_zero_head_coercive` and `cyclicTOp_zero_coercive`: uniform approximation
   of `G(x₃, x₀) · evalHead4Real lam u` by finite `CubicProfile` partial sums of `nativeG_chebRep hl`
   combined with `WallInverse.kernel_floor hl` to obtain a head-independent coercivity constant
   `c₀ = 16 * (1 - q^4)^3 * k_min^4 > 0` for `rawTOp hl h 0` and `cyclicTOp hl h 0` on
   `HermCyclicHead h`.
-/

noncomputable section

open Matrix Filter MeasureTheory Set Real Polynomial Polynomial.Chebyshev
open scoped ENNReal NNReal Topology BigOperators ComplexConjugate

open SixBirdsBH.Replica
open SixBirdsBH.Replica.Gravitational
open SixBirdsBH.Replica.Gravitational.Quenched
open SixBirdsBH.Replica.Gravitational.Pinch
open SixBirdsBH.Replica.Gravitational.WallInverse
open SixBirdsBH.Replica.Gravitational.WallFactory
open SixBirdsBH.Replica.Gravitational.WallCoarse
open SixBirdsBH.Replica.Gravitational.WallChart
open BohrSpectralQuantiles BohrBeyEquilibrium BohrThermalEmissionContinuumReturn

namespace SixBirdsBH.Replica.Gravitational.WallChart

set_option maxHeartbeats 600000

section TwelveCactusCoercivityPartB

/-! ### 1. Permutation invariance of `qLaw` product integrals & `pi_integral_fin5` -/

/-- Exact permutation invariance of `Measure.pi (fun _ : Fin n => qLaw hl)` integrals. -/
theorem qLaw_pi_perm_eq {lam : ℝ} (hl : 0 < lam) {n : ℕ} (σ : Equiv.Perm (Fin n))
    (f : (Fin n → ℝ) → ℝ) :
    (∫ xs : Fin n → ℝ, f (xs ∘ σ) ∂(Measure.pi fun _ : Fin n => (qLaw hl : Measure ℝ))) =
      ∫ xs : Fin n → ℝ, f xs ∂(Measure.pi fun _ : Fin n => (qLaw hl : Measure ℝ)) := by
  let μ : Measure ℝ := qLaw hl
  haveI : SigmaFinite μ := inferInstance
  let e : (Fin n → ℝ) ≃ᵐ (Fin n → ℝ) := MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) σ.symm
  have hmp : MeasurePreserving e (Measure.pi fun _ : Fin n => μ) (Measure.pi fun _ : Fin n => μ) :=
    MeasureTheory.measurePreserving_piCongrLeft (fun _ : Fin n => μ) σ.symm
  have he : ∀ xs : Fin n → ℝ, e xs = xs ∘ σ := by
    intro xs; funext i
    simp [e, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft, Function.comp]
  have hrew : (fun xs : Fin n → ℝ => f (xs ∘ σ)) = fun xs => f (e xs) := by
    funext xs; rw [he]
  rw [hrew]
  exact hmp.integral_comp' f

private theorem continuous_piFinSuccAbove_symm_const {n : ℕ} (x₀ : ℝ) :
    Continuous (fun ys : Fin n → ℝ =>
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm (x₀, ys)) := by
  refine continuous_pi fun i => ?_
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa [MeasurableEquiv.piFinSuccAbove] using (continuous_const : Continuous fun _ : Fin n → ℝ => x₀)
  · simpa [MeasurableEquiv.piFinSuccAbove] using (continuous_apply j : Continuous fun ys : Fin n → ℝ => ys j)

/-- Evaluate a `Measure.pi` integral on `Fin 1 → ℝ` as a 1-variable `qLaw` integral. -/
theorem pi_integral_fin1 {lam : ℝ} (hl : 0 < lam) {f : (Fin 1 → ℝ) → ℝ} :
    (∫ xs : Fin 1 → ℝ, f xs ∂(Measure.pi fun _ : Fin 1 => (qLaw hl : Measure ℝ))) =
      ∫ x₀, f (fun _ => x₀) ∂(qLaw hl : Measure ℝ) := by
  let μ : Measure ℝ := qLaw hl
  haveI : IsProbabilityMeasure μ := inferInstance
  let e : (Fin 1 → ℝ) ≃ᵐ ℝ := MeasurableEquiv.funUnique (Fin 1) ℝ
  have hmp : MeasurePreserving e (Measure.pi fun _ : Fin 1 => μ) μ :=
    MeasureTheory.measurePreserving_eval (fun _ : Fin 1 => μ) (0 : Fin 1)
  have h1 := hmp.integral_comp' (g := fun x₀ : ℝ => f (fun _ => x₀))
  have hrew : (fun xs : Fin 1 → ℝ => f (fun _ => e xs)) = f := by
    funext xs; congr 1; funext i; fin_cases i; rfl
  simpa only [hrew] using h1

/-- Evaluate a `Measure.pi` integral on `Fin 2 → ℝ` as an iterated 2-variable `qLaw` integral. -/
theorem pi_integral_fin2 {lam : ℝ} (hl : 0 < lam) {f : (Fin 2 → ℝ) → ℝ}
    (hf : ContinuousOn f (Set.pi Set.univ fun _ : Fin 2 => Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam))) :
    (∫ xs : Fin 2 → ℝ, f xs ∂(Measure.pi fun _ : Fin 2 => (qLaw hl : Measure ℝ))) =
      ∫ x₀, ∫ x₁, f ![x₀, x₁] ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ) := by
  let μ : Measure ℝ := qLaw hl
  haveI : IsProbabilityMeasure μ := inferInstance
  let e : (Fin 2 → ℝ) ≃ᵐ (ℝ × (Fin 1 → ℝ)) := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 => ℝ) 0
  have hmp := MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin 2 => μ) 0
  have hint := qLaw_pi_integrable_of_continuousOn hl hf
  have h1 := hmp.integral_comp' (g := fun p : ℝ × (Fin 1 → ℝ) => f (e.symm p))
  simp only [e, MeasurableEquiv.symm_apply_apply] at h1
  have hcomp : (fun p : ℝ × (Fin 1 → ℝ) => f (e.symm p)) ∘ e = f :=
    funext fun x => congrArg f (e.symm_apply_apply x)
  rw [h1, MeasureTheory.integral_prod _ ((hmp.integrable_comp_emb e.measurableEmbedding).mp (by rwa [hcomp]))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x₀ => ?_)
  change (∫ ys : Fin 1 → ℝ, f (e.symm (x₀, ys)) ∂(Measure.pi fun _ : Fin 1 => (qLaw hl : Measure ℝ))) = _
  rw [pi_integral_fin1 hl]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x₁ => ?_)
  dsimp only; congr 1; funext i; fin_cases i <;> rfl

/-- Evaluate a `Measure.pi` integral on `Fin 3 → ℝ` as an iterated 3-variable `qLaw` integral. -/
theorem pi_integral_fin3 {lam : ℝ} (hl : 0 < lam) {f : (Fin 3 → ℝ) → ℝ}
    (hf : ContinuousOn f (Set.pi Set.univ fun _ : Fin 3 => Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam))) :
    (∫ xs : Fin 3 → ℝ, f xs ∂(Measure.pi fun _ : Fin 3 => (qLaw hl : Measure ℝ))) =
      ∫ x₀, ∫ x₁, ∫ x₂, f ![x₀, x₁, x₂] ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ) := by
  let μ : Measure ℝ := qLaw hl
  haveI : IsProbabilityMeasure μ := inferInstance
  let e : (Fin 3 → ℝ) ≃ᵐ (ℝ × (Fin 2 → ℝ)) := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
  have hmp := MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin 3 => μ) 0
  have hint := qLaw_pi_integrable_of_continuousOn hl hf
  have h1 := hmp.integral_comp' (g := fun p : ℝ × (Fin 2 → ℝ) => f (e.symm p))
  simp only [e, MeasurableEquiv.symm_apply_apply] at h1
  have hcomp : (fun p : ℝ × (Fin 2 → ℝ) => f (e.symm p)) ∘ e = f :=
    funext fun x => congrArg f (e.symm_apply_apply x)
  rw [h1, MeasureTheory.integral_prod _ ((hmp.integrable_comp_emb e.measurableEmbedding).mp (by rwa [hcomp]))]
  refine integral_congr_ae ?_
  filter_upwards [qLaw_ae_mem_Icc hl] with x₀ hx₀
  have hf2 : ContinuousOn (fun ys : Fin 2 → ℝ => f (e.symm (x₀, ys)))
      (Set.pi Set.univ fun _ : Fin 2 => Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) := by
    refine hf.comp (continuous_piFinSuccAbove_symm_const x₀).continuousOn fun ys hys i _ => ?_
    fin_cases i
    · simpa [e, MeasurableEquiv.piFinSuccAbove] using hx₀
    · simpa [e, MeasurableEquiv.piFinSuccAbove] using hys 0 (Set.mem_univ _)
    · simpa [e, MeasurableEquiv.piFinSuccAbove] using hys 1 (Set.mem_univ _)
  change (∫ ys : Fin 2 → ℝ, f (e.symm (x₀, ys)) ∂(Measure.pi fun _ : Fin 2 => (qLaw hl : Measure ℝ))) = _
  rw [pi_integral_fin2 hl hf2]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x₁ =>
    integral_congr_ae (Filter.Eventually.of_forall fun x₂ => ?_))
  dsimp only; congr 1; funext i; fin_cases i <;> rfl

/-- Evaluate a `Measure.pi` integral on `Fin 4 → ℝ` as an iterated 4-variable `qLaw` integral. -/
theorem pi_integral_fin4 {lam : ℝ} (hl : 0 < lam) {f : (Fin 4 → ℝ) → ℝ}
    (hf : ContinuousOn f (Set.pi Set.univ fun _ : Fin 4 => Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam))) :
    (∫ xs : Fin 4 → ℝ, f xs ∂(Measure.pi fun _ : Fin 4 => (qLaw hl : Measure ℝ))) =
      ∫ x₀, ∫ x₁, ∫ x₂, ∫ x₃, f ![x₀, x₁, x₂, x₃]
        ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ) := by
  let μ : Measure ℝ := qLaw hl
  haveI : IsProbabilityMeasure μ := inferInstance
  let e : (Fin 4 → ℝ) ≃ᵐ (ℝ × (Fin 3 → ℝ)) := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) 0
  have hmp := MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin 4 => μ) 0
  have hint := qLaw_pi_integrable_of_continuousOn hl hf
  have h1 := hmp.integral_comp' (g := fun p : ℝ × (Fin 3 → ℝ) => f (e.symm p))
  simp only [e, MeasurableEquiv.symm_apply_apply] at h1
  have hcomp : (fun p : ℝ × (Fin 3 → ℝ) => f (e.symm p)) ∘ e = f :=
    funext fun x => congrArg f (e.symm_apply_apply x)
  rw [h1, MeasureTheory.integral_prod _ ((hmp.integrable_comp_emb e.measurableEmbedding).mp (by rwa [hcomp]))]
  refine integral_congr_ae ?_
  filter_upwards [qLaw_ae_mem_Icc hl] with x₀ hx₀
  have hf3 : ContinuousOn (fun ys : Fin 3 → ℝ => f (e.symm (x₀, ys)))
      (Set.pi Set.univ fun _ : Fin 3 => Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) := by
    refine hf.comp (continuous_piFinSuccAbove_symm_const x₀).continuousOn fun ys hys i _ => ?_
    fin_cases i
    · simpa [e, MeasurableEquiv.piFinSuccAbove] using hx₀
    · simpa [e, MeasurableEquiv.piFinSuccAbove] using hys 0 (Set.mem_univ _)
    · simpa [e, MeasurableEquiv.piFinSuccAbove] using hys 1 (Set.mem_univ _)
    · simpa [e, MeasurableEquiv.piFinSuccAbove] using hys 2 (Set.mem_univ _)
  change (∫ ys : Fin 3 → ℝ, f (e.symm (x₀, ys)) ∂(Measure.pi fun _ : Fin 3 => (qLaw hl : Measure ℝ))) = _
  rw [pi_integral_fin3 hl hf3]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x₁ =>
    integral_congr_ae (Filter.Eventually.of_forall fun x₂ =>
      integral_congr_ae (Filter.Eventually.of_forall fun x₃ => ?_)))
  dsimp only; congr 1; funext i; fin_cases i <;> rfl

/-- Iterated-integral unpacking for `Fin 5 → ℝ` on continuous functions over `[-a, a]⁵`. -/
theorem pi_integral_fin5 {lam : ℝ} (hl : 0 < lam) {f : (Fin 5 → ℝ) → ℝ}
    (hf : ContinuousOn f (Set.pi Set.univ fun _ : Fin 5 => Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam))) :
    (∫ xs : Fin 5 → ℝ, f xs ∂(Measure.pi fun _ : Fin 5 => (qLaw hl : Measure ℝ))) =
      ∫ x₀, ∫ x₁, ∫ x₂, ∫ x₃, ∫ x₄, f ![x₀, x₁, x₂, x₃, x₄]
        ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ)
        ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ) := by
  let μ : Measure ℝ := qLaw hl
  haveI : IsProbabilityMeasure μ := inferInstance
  let e : (Fin 5 → ℝ) ≃ᵐ (ℝ × (Fin 4 → ℝ)) := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 5 => ℝ) 0
  have hmp := MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin 5 => μ) 0
  have hint := qLaw_pi_integrable_of_continuousOn hl hf
  have h1 := hmp.integral_comp' (g := fun p : ℝ × (Fin 4 → ℝ) => f (e.symm p))
  simp only [e, MeasurableEquiv.symm_apply_apply] at h1
  have hcomp : (fun p : ℝ × (Fin 4 → ℝ) => f (e.symm p)) ∘ e = f :=
    funext fun x => congrArg f (e.symm_apply_apply x)
  rw [h1, MeasureTheory.integral_prod _ ((hmp.integrable_comp_emb e.measurableEmbedding).mp (by rwa [hcomp]))]
  refine integral_congr_ae ?_
  filter_upwards [qLaw_ae_mem_Icc hl] with x₀ hx₀
  have hf4 : ContinuousOn (fun ys : Fin 4 → ℝ => f (e.symm (x₀, ys)))
      (Set.pi Set.univ fun _ : Fin 4 => Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) := by
    refine hf.comp (continuous_piFinSuccAbove_symm_const x₀).continuousOn fun ys hys i _ => ?_
    fin_cases i
    · simpa [e, MeasurableEquiv.piFinSuccAbove] using hx₀
    · simpa [e, MeasurableEquiv.piFinSuccAbove] using hys 0 (Set.mem_univ _)
    · simpa [e, MeasurableEquiv.piFinSuccAbove] using hys 1 (Set.mem_univ _)
    · simpa [e, MeasurableEquiv.piFinSuccAbove] using hys 2 (Set.mem_univ _)
    · simpa [e, MeasurableEquiv.piFinSuccAbove] using hys 3 (Set.mem_univ _)
  change (∫ ys : Fin 4 → ℝ, f (e.symm (x₀, ys)) ∂(Measure.pi fun _ : Fin 4 => (qLaw hl : Measure ℝ))) = _
  rw [pi_integral_fin4 hl hf4]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x₁ =>
    integral_congr_ae (Filter.Eventually.of_forall fun x₂ =>
      integral_congr_ae (Filter.Eventually.of_forall fun x₃ =>
        integral_congr_ae (Filter.Eventually.of_forall fun x₄ => ?_))))
  dsimp only; congr 1; funext i; fin_cases i <;> rfl

/-- Iterated-integral unpacking for `Fin 6 → ℝ` on continuous functions over `[-a, a]⁶`. -/
theorem pi_integral_fin6 {lam : ℝ} (hl : 0 < lam) {f : (Fin 6 → ℝ) → ℝ}
    (hf : ContinuousOn f (Set.pi Set.univ fun _ : Fin 6 => Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam))) :
    (∫ xs : Fin 6 → ℝ, f xs ∂(Measure.pi fun _ : Fin 6 => (qLaw hl : Measure ℝ))) =
      ∫ x₀, ∫ x₁, ∫ x₂, ∫ x₃, ∫ x₄, ∫ x₅, f ![x₀, x₁, x₂, x₃, x₄, x₅]
        ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ)
        ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ) := by
  let μ : Measure ℝ := qLaw hl
  haveI : IsProbabilityMeasure μ := inferInstance
  let e : (Fin 6 → ℝ) ≃ᵐ (ℝ × (Fin 5 → ℝ)) := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 6 => ℝ) 0
  have hmp := MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin 6 => μ) 0
  have hint := qLaw_pi_integrable_of_continuousOn hl hf
  have h1 := hmp.integral_comp' (g := fun p : ℝ × (Fin 5 → ℝ) => f (e.symm p))
  simp only [e, MeasurableEquiv.symm_apply_apply] at h1
  have hcomp : (fun p : ℝ × (Fin 5 → ℝ) => f (e.symm p)) ∘ e = f :=
    funext fun x => congrArg f (e.symm_apply_apply x)
  rw [h1, MeasureTheory.integral_prod _ ((hmp.integrable_comp_emb e.measurableEmbedding).mp (by rwa [hcomp]))]
  refine integral_congr_ae ?_
  filter_upwards [qLaw_ae_mem_Icc hl] with x₀ hx₀
  have hf5 : ContinuousOn (fun ys : Fin 5 → ℝ => f (e.symm (x₀, ys)))
      (Set.pi Set.univ fun _ : Fin 5 => Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) := by
    refine hf.comp (continuous_piFinSuccAbove_symm_const x₀).continuousOn fun ys hys i _ => ?_
    fin_cases i
    · simpa [e, MeasurableEquiv.piFinSuccAbove] using hx₀
    · simpa [e, MeasurableEquiv.piFinSuccAbove] using hys 0 (Set.mem_univ _)
    · simpa [e, MeasurableEquiv.piFinSuccAbove] using hys 1 (Set.mem_univ _)
    · simpa [e, MeasurableEquiv.piFinSuccAbove] using hys 2 (Set.mem_univ _)
    · simpa [e, MeasurableEquiv.piFinSuccAbove] using hys 3 (Set.mem_univ _)
    · simpa [e, MeasurableEquiv.piFinSuccAbove] using hys 4 (Set.mem_univ _)
  change (∫ ys : Fin 5 → ℝ, f (e.symm (x₀, ys)) ∂(Measure.pi fun _ : Fin 5 => (qLaw hl : Measure ℝ))) = _
  rw [pi_integral_fin5 hl hf5]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x₁ =>
    integral_congr_ae (Filter.Eventually.of_forall fun x₂ =>
      integral_congr_ae (Filter.Eventually.of_forall fun x₃ =>
        integral_congr_ae (Filter.Eventually.of_forall fun x₄ =>
          integral_congr_ae (Filter.Eventually.of_forall fun x₅ => ?_)))))
  dsimp only; congr 1; funext i; fin_cases i <;> rfl

/-- Curried `Measure.pi` unpacking on `Fin 4 → ℝ` (avoids `![...] i` mismatch in `rw`). -/
theorem pi_integral_fin4_curried {lam : ℝ} (hl : 0 < lam) {f : ℝ → ℝ → ℝ → ℝ → ℝ}
    (hf : ContinuousOn (fun xs : Fin 4 → ℝ => f (xs 0) (xs 1) (xs 2) (xs 3))
      (Set.pi Set.univ fun _ : Fin 4 => Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam))) :
    (∫ xs : Fin 4 → ℝ, f (xs 0) (xs 1) (xs 2) (xs 3) ∂(Measure.pi fun _ : Fin 4 => (qLaw hl : Measure ℝ))) =
      ∫ x₀, ∫ x₁, ∫ x₂, ∫ x₃, f x₀ x₁ x₂ x₃
        ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ) := by
  rw [pi_integral_fin4 hl hf]; rfl

/-- Curried `Measure.pi` unpacking on `Fin 5 → ℝ` (avoids `![...] i` mismatch in `rw`). -/
theorem pi_integral_fin5_curried {lam : ℝ} (hl : 0 < lam) {f : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ}
    (hf : ContinuousOn (fun xs : Fin 5 → ℝ => f (xs 0) (xs 1) (xs 2) (xs 3) (xs 4))
      (Set.pi Set.univ fun _ : Fin 5 => Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam))) :
    (∫ xs : Fin 5 → ℝ, f (xs 0) (xs 1) (xs 2) (xs 3) (xs 4) ∂(Measure.pi fun _ : Fin 5 => (qLaw hl : Measure ℝ))) =
      ∫ x₀, ∫ x₁, ∫ x₂, ∫ x₃, ∫ x₄, f x₀ x₁ x₂ x₃ x₄
        ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ)
        ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ) := by
  rw [pi_integral_fin5 hl hf]; rfl

/-- Curried `Measure.pi` unpacking on `Fin 6 → ℝ` (avoids `![...] i` mismatch in `rw`). -/
theorem pi_integral_fin6_curried {lam : ℝ} (hl : 0 < lam) {f : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ}
    (hf : ContinuousOn (fun xs : Fin 6 → ℝ => f (xs 0) (xs 1) (xs 2) (xs 3) (xs 4) (xs 5))
      (Set.pi Set.univ fun _ : Fin 6 => Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam))) :
    (∫ xs : Fin 6 → ℝ, f (xs 0) (xs 1) (xs 2) (xs 3) (xs 4) (xs 5) ∂(Measure.pi fun _ : Fin 6 => (qLaw hl : Measure ℝ))) =
      ∫ x₀, ∫ x₁, ∫ x₂, ∫ x₃, ∫ x₄, ∫ x₅, f x₀ x₁ x₂ x₃ x₄ x₅
        ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ)
        ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ) := by
  rw [pi_integral_fin6 hl hf]; rfl

/-- Helper: continuity of a coordinate projection composed with a continuous function on `Icc^n`. -/
theorem continuousOn_coord_Icc {lam : ℝ} {n : ℕ} (i : Fin n) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam))) :
    ContinuousOn (fun xs : Fin n → ℝ => g (xs i))
      (Set.pi Set.univ fun _ : Fin n => Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) := by
  have hmap : Continuous (fun xs : Fin n → ℝ => xs i) := continuous_apply i
  have hc := hg.comp hmap.continuousOn
    (fun (xs : Fin n → ℝ) (h : xs ∈ Set.pi Set.univ fun _ : Fin n => Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) =>
      h i (Set.mem_univ _))
  exact hc

/-- Helper: continuity of a 2-variable function on `Icc × Icc` pulled back to two coords of `Icc^n`. -/
theorem continuousOn_pair_coord_Icc {lam : ℝ} {n : ℕ} (i j : Fin n) {g : ℝ → ℝ → ℝ}
    (hg : ContinuousOn (fun p : ℝ × ℝ => g p.1 p.2)
      (Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) ×ˢ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam))) :
    ContinuousOn (fun xs : Fin n → ℝ => g (xs i) (xs j))
      (Set.pi Set.univ fun _ : Fin n => Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) := by
  have hmap : Continuous (fun xs : Fin n → ℝ => (xs i, xs j)) :=
    (continuous_apply i).prodMk (continuous_apply j)
  have hc := hg.comp hmap.continuousOn
    (fun (xs : Fin n → ℝ) (h : xs ∈ Set.pi Set.univ fun _ : Fin n => Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) =>
      ⟨h i (Set.mem_univ _), h j (Set.mem_univ _)⟩)
  exact hc

/-- Helper: continuity of a 4-variable function on `Icc⁴` pulled back to 4 coords of `Icc^n`. -/
theorem continuousOn_quad_coord_Icc {lam : ℝ} {n : ℕ} (i₀ i₁ i₂ i₃ : Fin n)
    {g : ℝ → ℝ → ℝ → ℝ → ℝ}
    (hg : ContinuousOn (fun xs : Fin 4 → ℝ => g (xs 0) (xs 1) (xs 2) (xs 3))
      (Set.pi Set.univ fun _ : Fin 4 => Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam))) :
    ContinuousOn (fun xs : Fin n → ℝ => g (xs i₀) (xs i₁) (xs i₂) (xs i₃))
      (Set.pi Set.univ fun _ : Fin n => Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) := by
  let idxs : Fin 4 → Fin n := ![i₀, i₁, i₂, i₃]
  have hmap : Continuous (fun xs : Fin n → ℝ => fun k : Fin 4 => xs (idxs k)) :=
    continuous_pi fun k => continuous_apply (idxs k)
  have hc := hg.comp hmap.continuousOn
    (fun (xs : Fin n → ℝ) (h : xs ∈ Set.pi Set.univ fun _ : Fin n => Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam))
      (k : Fin 4) _ => h (idxs k) (Set.mem_univ _))
  exact hc

/-- Helper: continuity of a 2-tuple function on `Icc²` evaluated at `![xs i₀, xs i₁]`. -/
theorem continuousOn_vec2_Icc {lam : ℝ} {n : ℕ} (i₀ i₁ : Fin n)
    {g : (Fin 2 → ℝ) → ℝ}
    (hg : ContinuousOn g (Set.pi Set.univ fun _ : Fin 2 => Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam))) :
    ContinuousOn (fun xs : Fin n → ℝ => g ![xs i₀, xs i₁])
      (Set.pi Set.univ fun _ : Fin n => Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) := by
  have hmap : Continuous (fun xs : Fin n → ℝ => (![xs i₀, xs i₁] : Fin 2 → ℝ)) :=
    continuous_pi fun j => by fin_cases j; exact continuous_apply i₀; exact continuous_apply i₁
  have hc := hg.comp hmap.continuousOn
    (fun (xs : Fin n → ℝ) (h : xs ∈ Set.pi Set.univ fun _ : Fin n => Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam))
      (j : Fin 2) _ => by fin_cases j; exact h i₀ (Set.mem_univ _); exact h i₁ (Set.mem_univ _))
  exact hc

/-- Helper: continuity of a 4-tuple function on `Icc⁴` evaluated at `![xs i₀, xs i₁, xs i₂, xs i₃]`. -/
theorem continuousOn_vec4_Icc {lam : ℝ} {n : ℕ} (i₀ i₁ i₂ i₃ : Fin n)
    {g : (Fin 4 → ℝ) → ℝ}
    (hg : ContinuousOn g (Set.pi Set.univ fun _ : Fin 4 => Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam))) :
    ContinuousOn (fun xs : Fin n → ℝ => g ![xs i₀, xs i₁, xs i₂, xs i₃])
      (Set.pi Set.univ fun _ : Fin n => Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) := by
  have hmap : Continuous (fun xs : Fin n → ℝ => (![xs i₀, xs i₁, xs i₂, xs i₃] : Fin 4 → ℝ)) :=
    continuous_pi fun j => by
      fin_cases j
      · exact continuous_apply i₀
      · exact continuous_apply i₁
      · exact continuous_apply i₂
      · exact continuous_apply i₃
  have hc := hg.comp hmap.continuousOn
    (fun (xs : Fin n → ℝ) (h : xs ∈ Set.pi Set.univ fun _ : Fin n => Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam))
      (j : Fin 4) _ => by
      fin_cases j
      · exact h i₀ (Set.mem_univ _)
      · exact h i₁ (Set.mem_univ _)
      · exact h i₂ (Set.mem_univ _)
      · exact h i₃ (Set.mem_univ _))
  exact hc

/-! ### 2. Exact 12-Cactus Cancellation on Basis Words and General `CubicProfile`s -/

/-- Dressed 4-variable kernel of a single basis multi-index `d : Fin 4 → ℕ`. -/
def cubicBasisDressed (lam : ℝ) (d : Fin 4 → ℕ) (x₀ x₁ x₂ x₃ : ℝ) : ℝ :=
  nativeGKernel lam x₀ x₁ * nativeGKernel lam x₁ x₂ * nativeGKernel lam x₂ x₃ *
    ((qHermitePoly (canonicalHeatQ lam) (d 0)).eval x₀ *
     (qHermitePoly (canonicalHeatQ lam) (d 1)).eval x₁ *
     (qHermitePoly (canonicalHeatQ lam) (d 2)).eval x₂ *
     (qHermitePoly (canonicalHeatQ lam) (d 3)).eval x₃)

theorem cubicBasisDressed_continuousOn {lam : ℝ} (hl : 0 < lam) (d : Fin 4 → ℕ) :
    ContinuousOn (fun xs : Fin 4 → ℝ => cubicBasisDressed lam d (xs 0) (xs 1) (xs 2) (xs 3))
      (Set.pi Set.univ fun _ : Fin 4 => Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) := by
  have hG := nativeGKernel_continuousOn_prod hl
  have hg01 := continuousOn_pair_coord_Icc (n := 4) 0 1 hG
  have hg12 := continuousOn_pair_coord_Icc (n := 4) 1 2 hG
  have hg23 := continuousOn_pair_coord_Icc (n := 4) 2 3 hG
  have hp0 := continuousOn_coord_Icc (lam := lam) (n := 4) 0 (qHermitePoly (canonicalHeatQ lam) (d 0)).continuous.continuousOn
  have hp1 := continuousOn_coord_Icc (lam := lam) (n := 4) 1 (qHermitePoly (canonicalHeatQ lam) (d 1)).continuous.continuousOn
  have hp2 := continuousOn_coord_Icc (lam := lam) (n := 4) 2 (qHermitePoly (canonicalHeatQ lam) (d 2)).continuous.continuousOn
  have hp3 := continuousOn_coord_Icc (lam := lam) (n := 4) 3 (qHermitePoly (canonicalHeatQ lam) (d 3)).continuous.continuousOn
  exact ((hg01.mul hg12).mul hg23).mul (((hp0.mul hp1).mul hp2).mul hp3)

/-- The three pieces of `nativeA0Kernel hl F`: `aNC1`, `aNC2`, `aConn`. -/
def nativeANC1 {lam : ℝ} (hl : 0 < lam) (F : ℝ → ℝ → ℝ → ℝ → ℝ) (x₀ x₃ : ℝ) : ℝ :=
  ∫ u, F x₀ u x₀ x₃ ∂(qLaw hl : Measure ℝ)

def nativeANC2 {lam : ℝ} (hl : 0 < lam) (F : ℝ → ℝ → ℝ → ℝ → ℝ) (x₀ x₃ : ℝ) : ℝ :=
  ∫ v, F x₀ x₃ v x₃ ∂(qLaw hl : Measure ℝ)

def nativeAConn {lam : ℝ} (hl : 0 < lam) (F : ℝ → ℝ → ℝ → ℝ → ℝ) (x₀ x₃ : ℝ) : ℝ :=
  ∫ u, ∫ v, F x₀ u v x₃ * nativeQCumulantDensity hl ![x₀, u, v, x₃]
    ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ)

theorem nativeA0Kernel_eq_add_pieces {lam : ℝ} (hl : 0 < lam) (F : ℝ → ℝ → ℝ → ℝ → ℝ) (x₀ x₃ : ℝ) :
    nativeA0Kernel hl F x₀ x₃ =
      nativeANC1 hl F x₀ x₃ + nativeANC2 hl F x₀ x₃ + nativeAConn hl F x₀ x₃ := rfl

theorem nativeANC1_continuousOn {lam : ℝ} (hl : 0 < lam) {F : ℝ → ℝ → ℝ → ℝ → ℝ}
    (hF : ContinuousOn (fun xs : Fin 4 → ℝ => F (xs 0) (xs 1) (xs 2) (xs 3))
      (Set.pi Set.univ fun _ : Fin 4 => Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam))) :
    ContinuousOn (fun p : ℝ × ℝ => nativeANC1 hl F p.1 p.2)
      (Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) ×ˢ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) := by
  let I := Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)
  refine qLaw_integral_continuousOn hl (isCompact_Icc.prod isCompact_Icc) (g := fun p u => F p.1 u p.1 p.2) ?_
  have hmap : Continuous (fun z : (ℝ × ℝ) × ℝ => (![z.1.1, z.2, z.1.1, z.1.2] : Fin 4 → ℝ)) :=
    continuous_pi fun i => by
      fin_cases i
      · exact continuous_fst.comp continuous_fst
      · exact continuous_snd
      · exact continuous_fst.comp continuous_fst
      · exact continuous_snd.comp continuous_fst
  have hc := hF.comp hmap.continuousOn
    (fun (z : (ℝ × ℝ) × ℝ) (hz : z ∈ (I ×ˢ I) ×ˢ I) (i : Fin 4) _ => by
      fin_cases i; exact hz.1.1; exact hz.2; exact hz.1.1; exact hz.1.2)
  exact hc

theorem nativeANC2_continuousOn {lam : ℝ} (hl : 0 < lam) {F : ℝ → ℝ → ℝ → ℝ → ℝ}
    (hF : ContinuousOn (fun xs : Fin 4 → ℝ => F (xs 0) (xs 1) (xs 2) (xs 3))
      (Set.pi Set.univ fun _ : Fin 4 => Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam))) :
    ContinuousOn (fun p : ℝ × ℝ => nativeANC2 hl F p.1 p.2)
      (Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) ×ˢ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) := by
  let I := Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)
  refine qLaw_integral_continuousOn hl (isCompact_Icc.prod isCompact_Icc) (g := fun p v => F p.1 p.2 v p.2) ?_
  have hmap : Continuous (fun z : (ℝ × ℝ) × ℝ => (![z.1.1, z.1.2, z.2, z.1.2] : Fin 4 → ℝ)) :=
    continuous_pi fun i => by
      fin_cases i
      · exact continuous_fst.comp continuous_fst
      · exact continuous_snd.comp continuous_fst
      · exact continuous_snd
      · exact continuous_snd.comp continuous_fst
  have hc := hF.comp hmap.continuousOn
    (fun (z : (ℝ × ℝ) × ℝ) (hz : z ∈ (I ×ˢ I) ×ˢ I) (i : Fin 4) _ => by
      fin_cases i; exact hz.1.1; exact hz.1.2; exact hz.2; exact hz.1.2)
  exact hc

theorem nativeAConn_continuousOn {lam : ℝ} (hl : 0 < lam) {F : ℝ → ℝ → ℝ → ℝ → ℝ}
    (hF : ContinuousOn (fun xs : Fin 4 → ℝ => F (xs 0) (xs 1) (xs 2) (xs 3))
      (Set.pi Set.univ fun _ : Fin 4 => Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam))) :
    ContinuousOn (fun p : ℝ × ℝ => nativeAConn hl F p.1 p.2)
      (Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) ×ˢ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) := by
  have h0 := nativeA0Kernel_continuousOn hl hF
  have h1 := nativeANC1_continuousOn hl hF
  have h2 := nativeANC2_continuousOn hl hF
  exact ((h0.sub h1).sub h2).congr fun p _ => by
    rw [nativeA0Kernel_eq_add_pieces]; ring

/-- **Exact 12-cactus identity on basis words `(d, e)`:**
`τ((W_d)^* W_e) = (1/16) * nativeFourTermForm hl 0 (F_d d) (F_d e) + ∫∫ a₀(F_d d) * a₀(F_d e) dμ²`. -/
theorem synchronizedTrace_cubicBasis_inner {lam : ℝ} (hl : 0 < lam) (d e : Fin 4 → ℕ) :
    synchronizedTrace (nativeQ (canonicalHeatQ lam))
      (star (cubicBasisWord (c := 2) 1 1 1 (canonicalHeatQ lam) d) *
        cubicBasisWord (c := 2) 1 1 1 (canonicalHeatQ lam) e) =
      (1 / 16 : ℝ) * nativeFourTermForm hl 0 (cubicBasisDressed lam d) (cubicBasisDressed lam e) +
      ∫ x₀, ∫ x₃, nativeA0Kernel hl (cubicBasisDressed lam d) x₀ x₃ *
        nativeA0Kernel hl (cubicBasisDressed lam e) x₀ x₃
        ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ) := by
  let q := canonicalHeatQ lam
  let μ : Measure ℝ := qLaw hl
  haveI : IsProbabilityMeasure μ := inferInstance
  let I := Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)
  let K2 := I ×ˢ I
  let Fd := cubicBasisDressed lam d
  let Fe := cubicBasisDressed lam e
  have hFd_c := cubicBasisDressed_continuousOn hl d
  have hFe_c := cubicBasisDressed_continuousOn hl e
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hq1 : q ≤ 1 := (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hl)).le
  have hstar : ∀ Q : Polynomial ℝ, star (evalPolyA (c := 2) Q) = evalPolyA Q := fun Q => by
    rw [evalPolyA, Polynomial.aeval_eq_sum_range, star_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [star_smul_sync, star_pow, genA, FreeAlgebra.star_ι]
  let ps : Fin 6 → Polynomial ℝ :=
    ![qHermitePoly q (d 3) * qHermitePoly q (e 3),
      qHermitePoly q (d 2),
      qHermitePoly q (d 1),
      qHermitePoly q (d 0) * qHermitePoly q (e 0),
      qHermitePoly q (e 1),
      qHermitePoly q (e 2)]
  -- Step 1: Cyclic trace reduction to the 6-`B` word `ps`.
  have hword : synchronizedTrace (nativeQ q)
      (star (cubicBasisWord (c := 2) 1 1 1 q d) * cubicBasisWord (c := 2) 1 1 1 q e) =
      synchronizedTrace (nativeQ q)
        ((List.ofFn fun i : Fin 6 => evalPolyA (c := 2) (ps i) * FreeAlgebra.ι ℝ (1 : Fin 2)).prod) := by
    unfold cubicBasisWord
    simp only [← evalPolyA_qHermitePoly, StarMul.star_mul, hstar, FreeAlgebra.star_ι]
    have h1 : (evalPolyA (c := 2) (qHermitePoly q (d 3)) *
          (FreeAlgebra.ι ℝ (1 : Fin 2) *
            (evalPolyA (qHermitePoly q (d 2)) *
              (FreeAlgebra.ι ℝ (1 : Fin 2) *
                (evalPolyA (qHermitePoly q (d 1)) *
                  (FreeAlgebra.ι ℝ (1 : Fin 2) * evalPolyA (qHermitePoly q (d 0)))))))) *
          (evalPolyA (qHermitePoly q (e 0)) * FreeAlgebra.ι ℝ (1 : Fin 2) *
            evalPolyA (qHermitePoly q (e 1)) * FreeAlgebra.ι ℝ (1 : Fin 2) *
            evalPolyA (qHermitePoly q (e 2)) * FreeAlgebra.ι ℝ (1 : Fin 2) *
            evalPolyA (qHermitePoly q (e 3))) =
        (evalPolyA (qHermitePoly q (d 3)) * FreeAlgebra.ι ℝ (1 : Fin 2) *
          evalPolyA (qHermitePoly q (d 2)) * FreeAlgebra.ι ℝ (1 : Fin 2) *
          evalPolyA (qHermitePoly q (d 1)) * FreeAlgebra.ι ℝ (1 : Fin 2) *
          evalPolyA (qHermitePoly q (d 0) * qHermitePoly q (e 0)) * FreeAlgebra.ι ℝ (1 : Fin 2) *
          evalPolyA (qHermitePoly q (e 1)) * FreeAlgebra.ι ℝ (1 : Fin 2) *
          evalPolyA (qHermitePoly q (e 2)) * FreeAlgebra.ι ℝ (1 : Fin 2)) *
          evalPolyA (qHermitePoly q (e 3)) := by
      simp only [evalPolyA, map_mul, mul_assoc]
    rw [h1, synchronized_trace_cyclic (nativeQ q) (nativeQ_mem_Icc hq0 hq1) (nativeQ_symm q)]
    congr 1
    have hcomm : evalPolyA (c := 2) (qHermitePoly q (e 3)) * evalPolyA (qHermitePoly q (d 3)) =
        evalPolyA (qHermitePoly q (d 3) * qHermitePoly q (e 3)) := by
      unfold evalPolyA; rw [← map_mul, mul_comm]
    simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one,
      ps, Matrix.cons_val_zero, Matrix.cons_val_succ, mul_assoc]
    rw [← mul_assoc (evalPolyA (qHermitePoly q (e 3))), hcomm]
  rw [hword, synchronizedTrace_abPoly_eq_sum_cactus hl ps,
    sum_nativeCactusVal_six hl (nativeBCumulantDensity_continuousOn hl)
      (fun r hr => nativeBCumulantDensity_odd_eq_zero hl hr) _
      (fun i => (Polynomial.continuous _).continuousOn)]
  -- Continuity building blocks for `pi_integral_fin*` re-orderings
  have hQ4_c := (nativeQCumulant_chebRep hl 4).continuousOn_Icc hl (chebR_gt_one hl)
  have hQ6_c := (nativeQCumulant_chebRep hl 6).continuousOn_Icc hl (chebR_gt_one hl)
  have hB2_c := nativeBCumulantDensity_continuousOn hl 2
  have hB4_c := nativeBCumulantDensity_continuousOn hl 4
  have hB6_c := nativeBCumulantDensity_continuousOn hl 6
  have hps_c : ∀ i : Fin 6, ContinuousOn (fun x => (ps i).eval x) I :=
    fun i => (Polynomial.continuous _).continuousOn
  have hG_c := nativeGKernel_continuousOn_prod hl
  -- Helper: `aNC1`, `aNC2`, `aConn` pieces for `Fd` and `Fe`
  let a1d := nativeANC1 hl Fd
  let a2d := nativeANC2 hl Fd
  let acd := nativeAConn hl Fd
  let a1e := nativeANC1 hl Fe
  let a2e := nativeANC2 hl Fe
  let ace := nativeAConn hl Fe
  have ha1d_c := nativeANC1_continuousOn hl hFd_c
  have ha2d_c := nativeANC2_continuousOn hl hFd_c
  have hacd_c := nativeAConn_continuousOn hl hFd_c
  have ha1e_c := nativeANC1_continuousOn hl hFe_c
  have ha2e_c := nativeANC2_continuousOn hl hFe_c
  have hace_c := nativeAConn_continuousOn hl hFe_c
  -- Helper: `∫ x₀, ∫ x₃, f x₀ x₃ * g x₀ x₃` shorthand
  -- (1) Term 1 = B_term + ∫∫ acd * ace
  have hT1 : (∫ z₀, ∫ z₁, ∫ z₂, ∫ z₃, ∫ z₄, ∫ z₅,
        nativeBCumulantDensity hl ![z₀, z₁, z₂, z₃, z₄, z₅] *
          (ps 0).eval z₀ * (ps 1).eval z₁ * (ps 2).eval z₂ *
          (ps 3).eval z₃ * (ps 4).eval z₄ * (ps 5).eval z₅ ∂μ ∂μ ∂μ ∂μ ∂μ ∂μ) =
      (∫ x₀, ∫ x₁, ∫ x₂, ∫ x₃, ∫ y₁, ∫ y₂,
        Fd x₀ x₁ x₂ x₃ * Fe x₀ y₁ y₂ x₃ * nativeOmegaTheta hl 0 ![x₀, x₁, x₂, x₃, y₁, y₂]
        ∂μ ∂μ ∂μ ∂μ ∂μ ∂μ) +
      (∫ x₀, ∫ x₃, acd x₀ x₃ * ace x₀ x₃ ∂μ ∂μ) := by
    -- First rewrite LHS to `(x₀, x₁, x₂, x₃, y₁, y₂)` order via `qLaw_pi_perm_eq`!
    have hxs6 : ∀ xs : Fin 6 → ℝ, (![xs 0, xs 1, xs 2, xs 3, xs 4, xs 5] : Fin 6 → ℝ) = xs :=
      fun xs => by funext i; fin_cases i <;> rfl
    have hL_cont : ContinuousOn (fun xs : Fin 6 → ℝ =>
        nativeBCumulantDensity hl ![xs 0, xs 1, xs 2, xs 3, xs 4, xs 5] * (ps 0).eval (xs 0) * (ps 1).eval (xs 1) *
        (ps 2).eval (xs 2) * (ps 3).eval (xs 3) * (ps 4).eval (xs 4) * (ps 5).eval (xs 5))
        (Set.pi Set.univ fun _ : Fin 6 => I) :=
      (((((((hB6_c.mul (continuousOn_coord_Icc 0 (hps_c 0))).mul
        (continuousOn_coord_Icc 1 (hps_c 1))).mul (continuousOn_coord_Icc 2 (hps_c 2))).mul
        (continuousOn_coord_Icc 3 (hps_c 3))).mul (continuousOn_coord_Icc 4 (hps_c 4))).mul
        (continuousOn_coord_Icc 5 (hps_c 5)))).congr fun xs _ => by simp only [Pi.mul_apply]; rw [hxs6]
    have hL_pi : (∫ z₀, ∫ z₁, ∫ z₂, ∫ z₃, ∫ z₄, ∫ z₅,
        nativeBCumulantDensity hl ![z₀, z₁, z₂, z₃, z₄, z₅] *
          (ps 0).eval z₀ * (ps 1).eval z₁ * (ps 2).eval z₂ *
          (ps 3).eval z₃ * (ps 4).eval z₄ * (ps 5).eval z₅ ∂μ ∂μ ∂μ ∂μ ∂μ ∂μ) =
        ∫ xs : Fin 6 → ℝ, Fd (xs 0) (xs 1) (xs 2) (xs 3) * Fe (xs 0) (xs 4) (xs 5) (xs 3) *
          nativeQCumulantDensity hl ![xs 0, xs 1, xs 2, xs 3, xs 5, xs 4]
          ∂(Measure.pi fun _ : Fin 6 => μ) := by
      rw [← pi_integral_fin6_curried hl (f := fun z₀ z₁ z₂ z₃ z₄ z₅ =>
        nativeBCumulantDensity hl ![z₀, z₁, z₂, z₃, z₄, z₅] * (ps 0).eval z₀ * (ps 1).eval z₁ *
          (ps 2).eval z₂ * (ps 3).eval z₃ * (ps 4).eval z₄ * (ps 5).eval z₅) hL_cont]
      let σ : Equiv.Perm (Fin 6) :=
        ⟨![3, 2, 1, 0, 4, 5], ![3, 2, 1, 0, 4, 5], by decide, by decide⟩
      rw [← qLaw_pi_perm_eq hl σ]
      refine integral_congr_ae ?_
      filter_upwards [qLaw_pi_ae_mem_Icc hl 6] with xs hxs
      have hxs' : (xs ∘ σ) = ![xs 3, xs 2, xs 1, xs 0, xs 4, xs 5] := by
        funext i; fin_cases i <;> rfl
      rw [hxs']
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
      have h5 : (![xs 3, xs 2, xs 1, xs 0, xs 4, xs 5] : Fin 6 → ℝ) 5 = xs 5 := rfl
      rw [h5, nativeBCumulant_six_eq_Q hl (hxs 3) (hxs 2) (hxs 1) (hxs 0) (hxs 4) (hxs 5)]
      have hQeq : nativeQCumulantDensity hl ![xs 3, xs 2, xs 1, xs 0, xs 4, xs 5] =
          nativeQCumulantDensity hl ![xs 0, xs 1, xs 2, xs 3, xs 5, xs 4] := by
        rw [nativeQCumulant_six_rev hl, ← nativeQCumulant_six_cyc_shift hl, ← nativeQCumulant_six_cyc_shift hl]
      rw [hQeq]
      dsimp only [Fd, Fe, cubicBasisDressed, ps]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Polynomial.eval_mul]
      have hp5 : (![qHermitePoly q (d 3) * qHermitePoly q (e 3), qHermitePoly q (d 2), qHermitePoly q (d 1),
        qHermitePoly q (d 0) * qHermitePoly q (e 0), qHermitePoly q (e 1), qHermitePoly q (e 2)] : Fin 6 → Polynomial ℝ) 5 =
        qHermitePoly q (e 2) := rfl
      rw [hp5, nativeGKernel_symm lam (xs 3) (xs 2), nativeGKernel_symm lam (xs 2) (xs 1),
        nativeGKernel_symm lam (xs 1) (xs 0)]
      ring
    -- Also unpack `∫ x₀, ∫ x₃, acd x₀ x₃ * ace x₀ x₃` as a 6-fold `Measure.pi` integral!
    have hR2_cont : ContinuousOn (fun xs : Fin 6 → ℝ =>
        Fd (xs 0) (xs 1) (xs 2) (xs 3) * Fe (xs 0) (xs 4) (xs 5) (xs 3) *
        (nativeQCumulantDensity hl ![xs 0, xs 1, xs 2, xs 3] *
          nativeQCumulantDensity hl ![xs 0, xs 4, xs 5, xs 3]))
        (Set.pi Set.univ fun _ : Fin 6 => I) :=
      ((continuousOn_quad_coord_Icc 0 1 2 3 hFd_c).mul (continuousOn_quad_coord_Icc 0 4 5 3 hFe_c)).mul
        ((continuousOn_vec4_Icc 0 1 2 3 hQ4_c).mul (continuousOn_vec4_Icc 0 4 5 3 hQ4_c))
    have hR2_pi : (∫ x₀, ∫ x₃, acd x₀ x₃ * ace x₀ x₃ ∂μ ∂μ) =
        ∫ xs : Fin 6 → ℝ,
          Fd (xs 0) (xs 1) (xs 2) (xs 3) * Fe (xs 0) (xs 4) (xs 5) (xs 3) *
            (nativeQCumulantDensity hl ![xs 0, xs 1, xs 2, xs 3] *
              nativeQCumulantDensity hl ![xs 0, xs 4, xs 5, xs 3])
          ∂(Measure.pi fun _ : Fin 6 => μ) := by
      rw [pi_integral_fin6_curried hl (f := fun x₀ x₁ x₂ x₃ y₁ y₂ =>
        Fd x₀ x₁ x₂ x₃ * Fe x₀ y₁ y₂ x₃ *
          (nativeQCumulantDensity hl ![x₀, x₁, x₂, x₃] * nativeQCumulantDensity hl ![x₀, y₁, y₂, x₃])) hR2_cont]
      have hswap : (∫ x₀, ∫ x₁, ∫ x₂, ∫ x₃, ∫ y₁, ∫ y₂,
          Fd x₀ x₁ x₂ x₃ * Fe x₀ y₁ y₂ x₃ *
            (nativeQCumulantDensity hl ![x₀, x₁, x₂, x₃] *
              nativeQCumulantDensity hl ![x₀, y₁, y₂, x₃]) ∂μ ∂μ ∂μ ∂μ ∂μ ∂μ) =
          ∫ x₀, ∫ x₃, ∫ x₁, ∫ x₂, ∫ y₁, ∫ y₂,
            Fd x₀ x₁ x₂ x₃ * Fe x₀ y₁ y₂ x₃ *
              (nativeQCumulantDensity hl ![x₀, x₁, x₂, x₃] *
                nativeQCumulantDensity hl ![x₀, y₁, y₂, x₃]) ∂μ ∂μ ∂μ ∂μ ∂μ ∂μ := by
        rw [← pi_integral_fin6_curried hl (f := fun x₀ x₁ x₂ x₃ y₁ y₂ =>
          Fd x₀ x₁ x₂ x₃ * Fe x₀ y₁ y₂ x₃ *
            (nativeQCumulantDensity hl ![x₀, x₁, x₂, x₃] * nativeQCumulantDensity hl ![x₀, y₁, y₂, x₃])) hR2_cont]
        let τ : Equiv.Perm (Fin 6) :=
          ⟨![0, 2, 3, 1, 4, 5], ![0, 3, 1, 2, 4, 5], by decide, by decide⟩
        rw [← qLaw_pi_perm_eq hl τ]
        have hcont' : ContinuousOn (fun xs : Fin 6 → ℝ =>
            Fd (xs 0) (xs 2) (xs 3) (xs 1) * Fe (xs 0) (xs 4) (xs 5) (xs 1) *
            (nativeQCumulantDensity hl ![xs 0, xs 2, xs 3, xs 1] *
              nativeQCumulantDensity hl ![xs 0, xs 4, xs 5, xs 1]))
            (Set.pi Set.univ fun _ : Fin 6 => I) :=
          ((continuousOn_quad_coord_Icc 0 2 3 1 hFd_c).mul (continuousOn_quad_coord_Icc 0 4 5 1 hFe_c)).mul
            ((continuousOn_vec4_Icc 0 2 3 1 hQ4_c).mul (continuousOn_vec4_Icc 0 4 5 1 hQ4_c))
        have heq_f : (fun xs : Fin 6 → ℝ =>
            Fd ((xs ∘ τ) 0) ((xs ∘ τ) 1) ((xs ∘ τ) 2) ((xs ∘ τ) 3) *
            Fe ((xs ∘ τ) 0) ((xs ∘ τ) 4) ((xs ∘ τ) 5) ((xs ∘ τ) 3) *
            (nativeQCumulantDensity hl ![(xs ∘ τ) 0, (xs ∘ τ) 1, (xs ∘ τ) 2, (xs ∘ τ) 3] *
              nativeQCumulantDensity hl ![(xs ∘ τ) 0, (xs ∘ τ) 4, (xs ∘ τ) 5, (xs ∘ τ) 3])) =
            fun xs => Fd (xs 0) (xs 2) (xs 3) (xs 1) * Fe (xs 0) (xs 4) (xs 5) (xs 1) *
              (nativeQCumulantDensity hl ![xs 0, xs 2, xs 3, xs 1] *
                nativeQCumulantDensity hl ![xs 0, xs 4, xs 5, xs 1]) := by
          funext xs; rfl
        rw [heq_f, pi_integral_fin6_curried hl (f := fun x₀ x₃ x₁ x₂ y₁ y₂ =>
          Fd x₀ x₁ x₂ x₃ * Fe x₀ y₁ y₂ x₃ *
            (nativeQCumulantDensity hl ![x₀, x₁, x₂, x₃] * nativeQCumulantDensity hl ![x₀, y₁, y₂, x₃])) hcont']
      rw [hswap]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x₀ =>
        integral_congr_ae (Filter.Eventually.of_forall fun x₃ => ?_))
      dsimp only [acd, ace, nativeAConn]
      rw [← integral_mul_const]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x₁ => ?_)
      dsimp only; rw [← integral_mul_const]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x₂ => ?_)
      dsimp only; rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y₁ => ?_)
      dsimp only; rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y₂ => by ring)
    -- And unpack `B_term` as a 6-fold `Measure.pi` integral!
    have hR1_cont : ContinuousOn (fun xs : Fin 6 → ℝ =>
        Fd (xs 0) (xs 1) (xs 2) (xs 3) * Fe (xs 0) (xs 4) (xs 5) (xs 3) *
          nativeOmegaTheta hl 0 ![xs 0, xs 1, xs 2, xs 3, xs 4, xs 5])
        (Set.pi Set.univ fun _ : Fin 6 => I) := by
      have hOm : ContinuousOn (nativeOmegaTheta hl 0) (Set.pi Set.univ fun _ : Fin 6 => I) :=
        ((nativeOmegaRaw_chebRep hl).continuousOn_Icc hl (chebR_gt_one hl)).congr fun xs hxs =>
          nativeOmegaTheta_zero hl (fun i => hxs i (Set.mem_univ _))
      exact (((continuousOn_quad_coord_Icc 0 1 2 3 hFd_c).mul (continuousOn_quad_coord_Icc 0 4 5 3 hFe_c)).mul hOm).congr
        fun xs _ => by simp only [Pi.mul_apply]; rw [hxs6]
    rw [hL_pi, hR2_pi, ← pi_integral_fin6_curried hl (f := fun x₀ x₁ x₂ x₃ y₁ y₂ =>
        Fd x₀ x₁ x₂ x₃ * Fe x₀ y₁ y₂ x₃ * nativeOmegaTheta hl 0 ![x₀, x₁, x₂, x₃, y₁, y₂]) hR1_cont,
      ← integral_add (qLaw_pi_integrable_of_continuousOn hl hR1_cont)
        (qLaw_pi_integrable_of_continuousOn hl hR2_cont)]
    refine integral_congr_ae ?_
    filter_upwards [qLaw_pi_ae_mem_Icc hl 6] with xs hxs
    rw [hxs6 xs, nativeOmegaTheta_zero hl hxs]
    unfold nativeOmegaRaw; ring
  -- (2) Term 2 = ∫∫ acd * a2e
  have hT2 : (∫ z₀, ∫ z₁, ∫ z₂, ∫ z₃,
        nativeBCumulantDensity hl ![z₀, z₁, z₂, z₃] *
          (ps 0).eval z₀ * (ps 1).eval z₁ * (ps 2).eval z₂ * (ps 3).eval z₃ *
          ((ps 4).eval z₀ * ∫ z₅, nativeBCumulantDensity hl ![z₀, z₅] * (ps 5).eval z₅ ∂μ)
        ∂μ ∂μ ∂μ ∂μ) =
      ∫ x₀, ∫ x₃, acd x₀ x₃ * a2e x₀ x₃ ∂μ ∂μ := by
    have hL_cont : ContinuousOn (fun xs : Fin 5 → ℝ =>
        nativeBCumulantDensity hl ![xs 0, xs 1, xs 2, xs 3] *
          (ps 0).eval (xs 0) * (ps 1).eval (xs 1) * (ps 2).eval (xs 2) * (ps 3).eval (xs 3) *
          (ps 4).eval (xs 0) * nativeBCumulantDensity hl ![xs 0, xs 4] * (ps 5).eval (xs 4))
        (Set.pi Set.univ fun _ : Fin 5 => I) :=
      (((((((continuousOn_vec4_Icc 0 1 2 3 hB4_c).mul (continuousOn_coord_Icc 0 (hps_c 0))).mul
        (continuousOn_coord_Icc 1 (hps_c 1))).mul (continuousOn_coord_Icc 2 (hps_c 2))).mul
        (continuousOn_coord_Icc 3 (hps_c 3))).mul (continuousOn_coord_Icc 0 (hps_c 4))).mul
        (continuousOn_vec2_Icc 0 4 hB2_c)).mul (continuousOn_coord_Icc 4 (hps_c 5))
    have hL_pull : (∫ z₀, ∫ z₁, ∫ z₂, ∫ z₃,
          nativeBCumulantDensity hl ![z₀, z₁, z₂, z₃] *
            (ps 0).eval z₀ * (ps 1).eval z₁ * (ps 2).eval z₂ * (ps 3).eval z₃ *
            ((ps 4).eval z₀ * ∫ z₅, nativeBCumulantDensity hl ![z₀, z₅] * (ps 5).eval z₅ ∂μ)
          ∂μ ∂μ ∂μ ∂μ) =
        ∫ z₀, ∫ z₁, ∫ z₂, ∫ z₃, ∫ z₅,
          nativeBCumulantDensity hl ![z₀, z₁, z₂, z₃] *
            (ps 0).eval z₀ * (ps 1).eval z₁ * (ps 2).eval z₂ * (ps 3).eval z₃ *
            (ps 4).eval z₀ * nativeBCumulantDensity hl ![z₀, z₅] * (ps 5).eval z₅
          ∂μ ∂μ ∂μ ∂μ ∂μ := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun z₀ =>
        integral_congr_ae (Filter.Eventually.of_forall fun z₁ =>
          integral_congr_ae (Filter.Eventually.of_forall fun z₂ =>
            integral_congr_ae (Filter.Eventually.of_forall fun z₃ => ?_))))
      dsimp only; rw [← integral_const_mul, ← integral_const_mul]
      exact integral_congr_ae (Filter.Eventually.of_forall fun z₅ => by ring)
    have hR_cont : ContinuousOn (fun xs : Fin 5 → ℝ =>
        (Fd (xs 0) (xs 2) (xs 3) (xs 1) * nativeQCumulantDensity hl ![xs 0, xs 2, xs 3, xs 1]) *
          Fe (xs 0) (xs 1) (xs 4) (xs 1))
        (Set.pi Set.univ fun _ : Fin 5 => I) :=
      ((continuousOn_quad_coord_Icc 0 2 3 1 hFd_c).mul (continuousOn_vec4_Icc 0 2 3 1 hQ4_c)).mul
        (continuousOn_quad_coord_Icc 0 1 4 1 hFe_c)
    have hR_pull : (∫ x₀, ∫ x₃, acd x₀ x₃ * a2e x₀ x₃ ∂μ ∂μ) =
        ∫ x₀, ∫ x₃, ∫ u, ∫ v, ∫ y₂,
          (Fd x₀ u v x₃ * nativeQCumulantDensity hl ![x₀, u, v, x₃]) * Fe x₀ x₃ y₂ x₃
          ∂μ ∂μ ∂μ ∂μ ∂μ := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun x₀ =>
        integral_congr_ae (Filter.Eventually.of_forall fun x₃ => ?_))
      dsimp only [acd, a2e, nativeAConn, nativeANC2]
      rw [← integral_mul_const]
      refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
      dsimp only; rw [← integral_mul_const]
      refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
      dsimp only; rw [← integral_const_mul]
    rw [hL_pull, hR_pull,
      ← pi_integral_fin5_curried hl (f := fun z₀ z₁ z₂ z₃ z₅ =>
        nativeBCumulantDensity hl ![z₀, z₁, z₂, z₃] *
          (ps 0).eval z₀ * (ps 1).eval z₁ * (ps 2).eval z₂ * (ps 3).eval z₃ *
          (ps 4).eval z₀ * nativeBCumulantDensity hl ![z₀, z₅] * (ps 5).eval z₅) hL_cont,
      ← pi_integral_fin5_curried hl (f := fun x₀ x₃ u v y₂ =>
        (Fd x₀ u v x₃ * nativeQCumulantDensity hl ![x₀, u, v, x₃]) * Fe x₀ x₃ y₂ x₃) hR_cont]
    let σ : Equiv.Perm (Fin 5) :=
      ⟨![1, 3, 2, 0, 4], ![3, 0, 2, 1, 4], by decide, by decide⟩
    rw [← qLaw_pi_perm_eq hl σ]
    refine integral_congr_ae ?_
    filter_upwards [qLaw_pi_ae_mem_Icc hl 5] with xs hxs
    change nativeBCumulantDensity hl ![xs 1, xs 3, xs 2, xs 0] *
        (ps 0).eval (xs 1) * (ps 1).eval (xs 3) * (ps 2).eval (xs 2) * (ps 3).eval (xs 0) *
        (ps 4).eval (xs 1) * nativeBCumulantDensity hl ![xs 1, xs 4] * (ps 5).eval (xs 4) = _
    rw [nativeBCumulant_four_eq_Q hl (hxs 1) (hxs 3) (hxs 2) (hxs 0),
      nativeBCumulantDensity_two_eq_mehler hl (hxs 1) (hxs 4), ← nativeGKernel_sq hl (hxs 1) (hxs 4)]
    have hQeq : nativeQCumulantDensity hl ![xs 1, xs 3, xs 2, xs 0] =
        nativeQCumulantDensity hl ![xs 0, xs 2, xs 3, xs 1] := by
      rw [nativeQCumulant_four_rev hl]
    rw [hQeq]
    dsimp only [Fd, Fe, cubicBasisDressed, ps]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Polynomial.eval_mul]
    have hp5 : (![qHermitePoly q (d 3) * qHermitePoly q (e 3), qHermitePoly q (d 2), qHermitePoly q (d 1),
      qHermitePoly q (d 0) * qHermitePoly q (e 0), qHermitePoly q (e 1), qHermitePoly q (e 2)] : Fin 6 → Polynomial ℝ) 5 =
      qHermitePoly q (e 2) := rfl
    rw [hp5, nativeGKernel_symm lam (xs 1) (xs 3), nativeGKernel_symm lam (xs 3) (xs 2),
      nativeGKernel_symm lam (xs 2) (xs 0), nativeGKernel_symm lam (xs 4) (xs 1)]
    ring
  -- (3) Term 3 = ∫∫ acd * a1e
  have hT3 : (∫ z₀, ∫ z₁, ∫ z₂, ∫ z₅,
        nativeBCumulantDensity hl ![z₀, z₁, z₂, z₅] *
          (ps 0).eval z₀ * (ps 1).eval z₁ * (ps 2).eval z₂ * (ps 5).eval z₅ *
          ((ps 3).eval z₅ * ∫ z₄, nativeBCumulantDensity hl ![z₅, z₄] * (ps 4).eval z₄ ∂μ)
        ∂μ ∂μ ∂μ ∂μ) =
      ∫ x₀, ∫ x₃, acd x₀ x₃ * a1e x₀ x₃ ∂μ ∂μ := by
    have hL_cont : ContinuousOn (fun xs : Fin 5 → ℝ =>
        nativeBCumulantDensity hl ![xs 0, xs 1, xs 2, xs 3] *
          (ps 0).eval (xs 0) * (ps 1).eval (xs 1) * (ps 2).eval (xs 2) * (ps 5).eval (xs 3) *
          (ps 3).eval (xs 3) * nativeBCumulantDensity hl ![xs 3, xs 4] * (ps 4).eval (xs 4))
        (Set.pi Set.univ fun _ : Fin 5 => I) :=
      (((((((continuousOn_vec4_Icc 0 1 2 3 hB4_c).mul (continuousOn_coord_Icc 0 (hps_c 0))).mul
        (continuousOn_coord_Icc 1 (hps_c 1))).mul (continuousOn_coord_Icc 2 (hps_c 2))).mul
        (continuousOn_coord_Icc 3 (hps_c 5))).mul (continuousOn_coord_Icc 3 (hps_c 3))).mul
        (continuousOn_vec2_Icc 3 4 hB2_c)).mul (continuousOn_coord_Icc 4 (hps_c 4))
    have hL_pull : (∫ z₀, ∫ z₁, ∫ z₂, ∫ z₅,
          nativeBCumulantDensity hl ![z₀, z₁, z₂, z₅] *
            (ps 0).eval z₀ * (ps 1).eval z₁ * (ps 2).eval z₂ * (ps 5).eval z₅ *
            ((ps 3).eval z₅ * ∫ z₄, nativeBCumulantDensity hl ![z₅, z₄] * (ps 4).eval z₄ ∂μ)
          ∂μ ∂μ ∂μ ∂μ) =
        ∫ z₀, ∫ z₁, ∫ z₂, ∫ z₅, ∫ z₄,
          nativeBCumulantDensity hl ![z₀, z₁, z₂, z₅] *
            (ps 0).eval z₀ * (ps 1).eval z₁ * (ps 2).eval z₂ * (ps 5).eval z₅ *
            (ps 3).eval z₅ * nativeBCumulantDensity hl ![z₅, z₄] * (ps 4).eval z₄
          ∂μ ∂μ ∂μ ∂μ ∂μ := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun z₀ =>
        integral_congr_ae (Filter.Eventually.of_forall fun z₁ =>
          integral_congr_ae (Filter.Eventually.of_forall fun z₂ =>
            integral_congr_ae (Filter.Eventually.of_forall fun z₅ => ?_))))
      dsimp only; rw [← integral_const_mul, ← integral_const_mul]
      exact integral_congr_ae (Filter.Eventually.of_forall fun z₄ => by ring)
    have hR_cont : ContinuousOn (fun xs : Fin 5 → ℝ =>
        (Fd (xs 0) (xs 2) (xs 3) (xs 1) * nativeQCumulantDensity hl ![xs 0, xs 2, xs 3, xs 1]) *
          Fe (xs 0) (xs 4) (xs 0) (xs 1))
        (Set.pi Set.univ fun _ : Fin 5 => I) :=
      ((continuousOn_quad_coord_Icc 0 2 3 1 hFd_c).mul (continuousOn_vec4_Icc 0 2 3 1 hQ4_c)).mul
        (continuousOn_quad_coord_Icc 0 4 0 1 hFe_c)
    have hR_pull : (∫ x₀, ∫ x₃, acd x₀ x₃ * a1e x₀ x₃ ∂μ ∂μ) =
        ∫ x₀, ∫ x₃, ∫ u, ∫ v, ∫ y₁,
          (Fd x₀ u v x₃ * nativeQCumulantDensity hl ![x₀, u, v, x₃]) * Fe x₀ y₁ x₀ x₃
          ∂μ ∂μ ∂μ ∂μ ∂μ := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun x₀ =>
        integral_congr_ae (Filter.Eventually.of_forall fun x₃ => ?_))
      dsimp only [acd, a1e, nativeAConn, nativeANC1]
      rw [← integral_mul_const]
      refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
      dsimp only; rw [← integral_mul_const]
      refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
      dsimp only; rw [← integral_const_mul]
    rw [hL_pull, hR_pull,
      ← pi_integral_fin5_curried hl (f := fun z₀ z₁ z₂ z₅ z₄ =>
        nativeBCumulantDensity hl ![z₀, z₁, z₂, z₅] *
          (ps 0).eval z₀ * (ps 1).eval z₁ * (ps 2).eval z₂ * (ps 5).eval z₅ *
          (ps 3).eval z₅ * nativeBCumulantDensity hl ![z₅, z₄] * (ps 4).eval z₄) hL_cont,
      ← pi_integral_fin5_curried hl (f := fun x₀ x₃ u v y₁ =>
        (Fd x₀ u v x₃ * nativeQCumulantDensity hl ![x₀, u, v, x₃]) * Fe x₀ y₁ x₀ x₃) hR_cont]
    let σ : Equiv.Perm (Fin 5) :=
      ⟨![1, 3, 2, 0, 4], ![3, 0, 2, 1, 4], by decide, by decide⟩
    rw [← qLaw_pi_perm_eq hl σ]
    refine integral_congr_ae ?_
    filter_upwards [qLaw_pi_ae_mem_Icc hl 5] with xs hxs
    change nativeBCumulantDensity hl ![xs 1, xs 3, xs 2, xs 0] *
        (ps 0).eval (xs 1) * (ps 1).eval (xs 3) * (ps 2).eval (xs 2) * (ps 5).eval (xs 0) *
        (ps 3).eval (xs 0) * nativeBCumulantDensity hl ![xs 0, xs 4] * (ps 4).eval (xs 4) = _
    rw [nativeBCumulant_four_eq_Q hl (hxs 1) (hxs 3) (hxs 2) (hxs 0),
      nativeBCumulantDensity_two_eq_mehler hl (hxs 0) (hxs 4), ← nativeGKernel_sq hl (hxs 0) (hxs 4)]
    have hQeq : nativeQCumulantDensity hl ![xs 1, xs 3, xs 2, xs 0] =
        nativeQCumulantDensity hl ![xs 0, xs 2, xs 3, xs 1] := by
      rw [nativeQCumulant_four_rev hl]
    rw [hQeq]
    dsimp only [Fd, Fe, cubicBasisDressed, ps]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Polynomial.eval_mul]
    have hp5 : (![qHermitePoly q (d 3) * qHermitePoly q (e 3), qHermitePoly q (d 2), qHermitePoly q (d 1),
      qHermitePoly q (d 0) * qHermitePoly q (e 0), qHermitePoly q (e 1), qHermitePoly q (e 2)] : Fin 6 → Polynomial ℝ) 5 =
      qHermitePoly q (e 2) := rfl
    rw [hp5, nativeGKernel_symm lam (xs 1) (xs 3), nativeGKernel_symm lam (xs 3) (xs 2),
      nativeGKernel_symm lam (xs 2) (xs 0), nativeGKernel_symm lam (xs 4) (xs 0)]
    ring
  -- (4) Term 4 = A2_term
  have hT4 : (∫ z₀, ∫ z₁, ∫ z₄, ∫ z₅,
        nativeBCumulantDensity hl ![z₀, z₁, z₄, z₅] *
          (ps 0).eval z₀ * (ps 1).eval z₁ * (ps 4).eval z₄ * (ps 5).eval z₅ *
          ((ps 2).eval z₄ * ∫ z₃, nativeBCumulantDensity hl ![z₄, z₃] * (ps 3).eval z₃ ∂μ)
        ∂μ ∂μ ∂μ ∂μ) =
      ∫ x₀, ∫ x₁, ∫ x₂, ∫ x₃, ∫ y₂,
        Fd x₀ x₁ x₂ x₃ * Fe x₀ x₁ y₂ x₃ * nativeK4Theta hl 0 ![x₁, x₂, x₃, y₂]
        ∂μ ∂μ ∂μ ∂μ ∂μ := by
    have hL_cont : ContinuousOn (fun xs : Fin 5 → ℝ =>
        nativeBCumulantDensity hl ![xs 0, xs 1, xs 2, xs 3] *
          (ps 0).eval (xs 0) * (ps 1).eval (xs 1) * (ps 4).eval (xs 2) * (ps 5).eval (xs 3) *
          (ps 2).eval (xs 2) * nativeBCumulantDensity hl ![xs 2, xs 4] * (ps 3).eval (xs 4))
        (Set.pi Set.univ fun _ : Fin 5 => I) :=
      (((((((continuousOn_vec4_Icc 0 1 2 3 hB4_c).mul (continuousOn_coord_Icc 0 (hps_c 0))).mul
        (continuousOn_coord_Icc 1 (hps_c 1))).mul (continuousOn_coord_Icc 2 (hps_c 4))).mul
        (continuousOn_coord_Icc 3 (hps_c 5))).mul (continuousOn_coord_Icc 2 (hps_c 2))).mul
        (continuousOn_vec2_Icc 2 4 hB2_c)).mul (continuousOn_coord_Icc 4 (hps_c 3))
    have hL_pull : (∫ z₀, ∫ z₁, ∫ z₄, ∫ z₅,
          nativeBCumulantDensity hl ![z₀, z₁, z₄, z₅] *
            (ps 0).eval z₀ * (ps 1).eval z₁ * (ps 4).eval z₄ * (ps 5).eval z₅ *
            ((ps 2).eval z₄ * ∫ z₃, nativeBCumulantDensity hl ![z₄, z₃] * (ps 3).eval z₃ ∂μ)
          ∂μ ∂μ ∂μ ∂μ) =
        ∫ z₀, ∫ z₁, ∫ z₄, ∫ z₅, ∫ z₃,
          nativeBCumulantDensity hl ![z₀, z₁, z₄, z₅] *
            (ps 0).eval z₀ * (ps 1).eval z₁ * (ps 4).eval z₄ * (ps 5).eval z₅ *
            (ps 2).eval z₄ * nativeBCumulantDensity hl ![z₄, z₃] * (ps 3).eval z₃
          ∂μ ∂μ ∂μ ∂μ ∂μ := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun z₀ =>
        integral_congr_ae (Filter.Eventually.of_forall fun z₁ =>
          integral_congr_ae (Filter.Eventually.of_forall fun z₄ =>
            integral_congr_ae (Filter.Eventually.of_forall fun z₅ => ?_))))
      dsimp only; rw [← integral_const_mul, ← integral_const_mul]
      exact integral_congr_ae (Filter.Eventually.of_forall fun z₃ => by ring)
    have hK4_c : ContinuousOn (nativeK4Theta hl 0) (Set.pi Set.univ fun _ : Fin 4 => I) :=
      hQ4_c.congr fun xs hxs => nativeK4Theta_zero hl (fun i => hxs i (Set.mem_univ _))
    have hR_cont : ContinuousOn (fun xs : Fin 5 → ℝ =>
        Fd (xs 0) (xs 1) (xs 2) (xs 3) * Fe (xs 0) (xs 1) (xs 4) (xs 3) *
          nativeK4Theta hl 0 ![xs 1, xs 2, xs 3, xs 4])
        (Set.pi Set.univ fun _ : Fin 5 => I) :=
      ((continuousOn_quad_coord_Icc 0 1 2 3 hFd_c).mul (continuousOn_quad_coord_Icc 0 1 4 3 hFe_c)).mul
        (continuousOn_vec4_Icc 1 2 3 4 hK4_c)
    rw [hL_pull,
      ← pi_integral_fin5_curried hl (f := fun z₀ z₁ z₄ z₅ z₃ =>
        nativeBCumulantDensity hl ![z₀, z₁, z₄, z₅] *
          (ps 0).eval z₀ * (ps 1).eval z₁ * (ps 4).eval z₄ * (ps 5).eval z₅ *
          (ps 2).eval z₄ * nativeBCumulantDensity hl ![z₄, z₃] * (ps 3).eval z₃) hL_cont,
      ← pi_integral_fin5_curried hl (f := fun x₀ x₁ x₂ x₃ y₂ =>
        Fd x₀ x₁ x₂ x₃ * Fe x₀ x₁ y₂ x₃ * nativeK4Theta hl 0 ![x₁, x₂, x₃, y₂]) hR_cont]
    let σ : Equiv.Perm (Fin 5) :=
      ⟨![3, 2, 1, 4, 0], ![4, 2, 1, 0, 3], by decide, by decide⟩
    rw [← qLaw_pi_perm_eq hl σ]
    refine integral_congr_ae ?_
    filter_upwards [qLaw_pi_ae_mem_Icc hl 5] with xs hxs
    change nativeBCumulantDensity hl ![xs 3, xs 2, xs 1, xs 4] *
        (ps 0).eval (xs 3) * (ps 1).eval (xs 2) * (ps 4).eval (xs 1) * (ps 5).eval (xs 4) *
        (ps 2).eval (xs 1) * nativeBCumulantDensity hl ![xs 1, xs 0] * (ps 3).eval (xs 0) = _
    rw [nativeBCumulant_four_eq_Q hl (hxs 3) (hxs 2) (hxs 1) (hxs 4),
      nativeBCumulantDensity_two_eq_mehler hl (hxs 1) (hxs 0), ← nativeGKernel_sq hl (hxs 1) (hxs 0),
      nativeK4Theta_zero hl (fun i => by fin_cases i; exact hxs 1; exact hxs 2; exact hxs 3; exact hxs 4)]
    have hQeq : nativeQCumulantDensity hl ![xs 3, xs 2, xs 1, xs 4] =
        nativeQCumulantDensity hl ![xs 1, xs 2, xs 3, xs 4] := by
      rw [nativeQCumulant_four_rev hl, ← nativeQCumulant_four_cyc_shift hl]
    rw [hQeq]
    dsimp only [Fd, Fe, cubicBasisDressed, ps]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Polynomial.eval_mul]
    have hp5 : (![qHermitePoly q (d 3) * qHermitePoly q (e 3), qHermitePoly q (d 2), qHermitePoly q (d 1),
      qHermitePoly q (d 0) * qHermitePoly q (e 0), qHermitePoly q (e 1), qHermitePoly q (e 2)] : Fin 6 → Polynomial ℝ) 5 =
      qHermitePoly q (e 2) := rfl
    rw [hp5, nativeGKernel_symm lam (xs 3) (xs 2), nativeGKernel_symm lam (xs 2) (xs 1),
      nativeGKernel_symm lam (xs 1) (xs 0)]
    ring
  -- (5) Term 5 = ∫∫ a1d * ace
  have hT5 : (∫ z₀, ∫ z₃, ∫ z₄, ∫ z₅,
        nativeBCumulantDensity hl ![z₀, z₃, z₄, z₅] *
          (ps 0).eval z₀ * (ps 3).eval z₃ * (ps 4).eval z₄ * (ps 5).eval z₅ *
          ((ps 1).eval z₃ * ∫ z₂, nativeBCumulantDensity hl ![z₃, z₂] * (ps 2).eval z₂ ∂μ)
        ∂μ ∂μ ∂μ ∂μ) =
      ∫ x₀, ∫ x₃, a1d x₀ x₃ * ace x₀ x₃ ∂μ ∂μ := by
    have hL_cont : ContinuousOn (fun xs : Fin 5 → ℝ =>
        nativeBCumulantDensity hl ![xs 0, xs 1, xs 2, xs 3] *
          (ps 0).eval (xs 0) * (ps 3).eval (xs 1) * (ps 4).eval (xs 2) * (ps 5).eval (xs 3) *
          (ps 1).eval (xs 1) * nativeBCumulantDensity hl ![xs 1, xs 4] * (ps 2).eval (xs 4))
        (Set.pi Set.univ fun _ : Fin 5 => I) :=
      (((((((continuousOn_vec4_Icc 0 1 2 3 hB4_c).mul (continuousOn_coord_Icc 0 (hps_c 0))).mul
        (continuousOn_coord_Icc 1 (hps_c 3))).mul (continuousOn_coord_Icc 2 (hps_c 4))).mul
        (continuousOn_coord_Icc 3 (hps_c 5))).mul (continuousOn_coord_Icc 1 (hps_c 1))).mul
        (continuousOn_vec2_Icc 1 4 hB2_c)).mul (continuousOn_coord_Icc 4 (hps_c 2))
    have hL_pull : (∫ z₀, ∫ z₃, ∫ z₄, ∫ z₅,
          nativeBCumulantDensity hl ![z₀, z₃, z₄, z₅] *
            (ps 0).eval z₀ * (ps 3).eval z₃ * (ps 4).eval z₄ * (ps 5).eval z₅ *
            ((ps 1).eval z₃ * ∫ z₂, nativeBCumulantDensity hl ![z₃, z₂] * (ps 2).eval z₂ ∂μ)
          ∂μ ∂μ ∂μ ∂μ) =
        ∫ z₀, ∫ z₃, ∫ z₄, ∫ z₅, ∫ z₂,
          nativeBCumulantDensity hl ![z₀, z₃, z₄, z₅] *
            (ps 0).eval z₀ * (ps 3).eval z₃ * (ps 4).eval z₄ * (ps 5).eval z₅ *
            (ps 1).eval z₃ * nativeBCumulantDensity hl ![z₃, z₂] * (ps 2).eval z₂
          ∂μ ∂μ ∂μ ∂μ ∂μ := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun z₀ =>
        integral_congr_ae (Filter.Eventually.of_forall fun z₃ =>
          integral_congr_ae (Filter.Eventually.of_forall fun z₄ =>
            integral_congr_ae (Filter.Eventually.of_forall fun z₅ => ?_))))
      dsimp only; rw [← integral_const_mul, ← integral_const_mul]
      exact integral_congr_ae (Filter.Eventually.of_forall fun z₂ => by ring)
    have hR_cont : ContinuousOn (fun xs : Fin 5 → ℝ =>
        Fd (xs 0) (xs 4) (xs 0) (xs 1) *
          (Fe (xs 0) (xs 2) (xs 3) (xs 1) * nativeQCumulantDensity hl ![xs 0, xs 2, xs 3, xs 1]))
        (Set.pi Set.univ fun _ : Fin 5 => I) :=
      (continuousOn_quad_coord_Icc 0 4 0 1 hFd_c).mul
        ((continuousOn_quad_coord_Icc 0 2 3 1 hFe_c).mul (continuousOn_vec4_Icc 0 2 3 1 hQ4_c))
    have hR_pull : (∫ x₀, ∫ x₃, a1d x₀ x₃ * ace x₀ x₃ ∂μ ∂μ) =
        ∫ x₀, ∫ x₃, ∫ y₁, ∫ y₂, ∫ x₁,
          Fd x₀ x₁ x₀ x₃ * (Fe x₀ y₁ y₂ x₃ * nativeQCumulantDensity hl ![x₀, y₁, y₂, x₃])
          ∂μ ∂μ ∂μ ∂μ ∂μ := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun x₀ =>
        integral_congr_ae (Filter.Eventually.of_forall fun x₃ => ?_))
      dsimp only [a1d, ace, nativeANC1, nativeAConn]
      rw [mul_comm, ← integral_mul_const]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y₁ => ?_)
      dsimp only; rw [← integral_mul_const]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y₂ => ?_)
      dsimp only; rw [← integral_const_mul]
      exact integral_congr_ae (Filter.Eventually.of_forall fun x₁ => by ring)
    rw [hL_pull, hR_pull,
      ← pi_integral_fin5_curried hl (f := fun z₀ z₃ z₄ z₅ z₂ =>
        nativeBCumulantDensity hl ![z₀, z₃, z₄, z₅] *
          (ps 0).eval z₀ * (ps 3).eval z₃ * (ps 4).eval z₄ * (ps 5).eval z₅ *
          (ps 1).eval z₃ * nativeBCumulantDensity hl ![z₃, z₂] * (ps 2).eval z₂) hL_cont,
      ← pi_integral_fin5_curried hl (f := fun x₀ x₃ y₁ y₂ x₁ =>
        Fd x₀ x₁ x₀ x₃ * (Fe x₀ y₁ y₂ x₃ * nativeQCumulantDensity hl ![x₀, y₁, y₂, x₃])) hR_cont]
    let σ : Equiv.Perm (Fin 5) :=
      ⟨![1, 0, 2, 3, 4], ![1, 0, 2, 3, 4], by decide, by decide⟩
    rw [← qLaw_pi_perm_eq hl σ]
    refine integral_congr_ae ?_
    filter_upwards [qLaw_pi_ae_mem_Icc hl 5] with xs hxs
    change nativeBCumulantDensity hl ![xs 1, xs 0, xs 2, xs 3] *
        (ps 0).eval (xs 1) * (ps 3).eval (xs 0) * (ps 4).eval (xs 2) * (ps 5).eval (xs 3) *
        (ps 1).eval (xs 0) * nativeBCumulantDensity hl ![xs 0, xs 4] * (ps 2).eval (xs 4) = _
    rw [nativeBCumulant_four_eq_Q hl (hxs 1) (hxs 0) (hxs 2) (hxs 3),
      nativeBCumulantDensity_two_eq_mehler hl (hxs 0) (hxs 4), ← nativeGKernel_sq hl (hxs 0) (hxs 4)]
    have hQeq : nativeQCumulantDensity hl ![xs 1, xs 0, xs 2, xs 3] =
        nativeQCumulantDensity hl ![xs 0, xs 2, xs 3, xs 1] :=
      (nativeQCumulant_four_cyc_shift hl _ _ _ _).symm
    rw [hQeq]
    dsimp only [Fd, Fe, cubicBasisDressed, ps]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Polynomial.eval_mul]
    have hp5 : (![qHermitePoly q (d 3) * qHermitePoly q (e 3), qHermitePoly q (d 2), qHermitePoly q (d 1),
      qHermitePoly q (d 0) * qHermitePoly q (e 0), qHermitePoly q (e 1), qHermitePoly q (e 2)] : Fin 6 → Polynomial ℝ) 5 =
      qHermitePoly q (e 2) := rfl
    rw [hp5, nativeGKernel_symm lam (xs 1) (xs 0), nativeGKernel_symm lam (xs 4) (xs 0)]
    ring
  -- (6) Term 6 = ∫∫ a2d * (ace + a2e + a1e)
  have hT6 : (∫ z₀, ∫ z₁,
        nativeBCumulantDensity hl ![z₀, z₁] * (ps 0).eval z₀ * (ps 1).eval z₁ *
          sumCactusCondFn hl (nativeBCumulantDensity hl)
            ![fun x => (ps 2).eval x, fun x => (ps 3).eval x, fun x => (ps 4).eval x, fun x => (ps 5).eval x] z₀
        ∂μ ∂μ) =
      ∫ x₀, ∫ x₃, a2d x₀ x₃ * (ace x₀ x₃ + a2e x₀ x₃ + a1e x₀ x₃) ∂μ ∂μ := by
    -- Unfold `sumCactusCondFn_four` at `z₀ ∈ I` and integrate `z₁` first into `a2d`!
    have hstep : ∀ z₀ ∈ I,
        (∫ z₁, nativeBCumulantDensity hl ![z₀, z₁] * (ps 0).eval z₀ * (ps 1).eval z₁ *
          sumCactusCondFn hl (nativeBCumulantDensity hl)
            ![fun x => (ps 2).eval x, fun x => (ps 3).eval x, fun x => (ps 4).eval x, fun x => (ps 5).eval x] z₀ ∂μ) =
        ∫ x₀, a2d x₀ z₀ * (ace x₀ z₀ + a2e x₀ z₀ + a1e x₀ z₀) ∂μ := by
      intro z₀ hz₀
      rw [sumCactusCondFn_four hl (nativeBCumulantDensity_continuousOn hl)
        (fun r hr => nativeBCumulantDensity_odd_eq_zero hl hr) _
        (fun i => by fin_cases i; exact hps_c 2; exact hps_c 3; exact hps_c 4; exact hps_c 5) hz₀]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons]
      -- Pull the constant (in `z₁`) `sumCactusCondFn_four` factor out of `∫ z₁`
      rw [integral_mul_const]
      -- Now evaluate `∫ z₁, c₂(z₀, z₁) * ps₀(z₀) * ps₁(z₁) * ps₂(z₀)`!
      -- Notice every term in `sumCactusCondFn_four` has `(ps 2).eval z₀`, and `a2d x₀ z₀` has factor
      -- `G(x₀, z₀) * H_{d 0}(x₀) * H_{d 1}(z₀) * H_{d 3}(z₀) * ∫ z₁, G(z₀, z₁)² * H_{d 2}(z₁)`!
      -- Define `I_d(z₀) := ∫ z₁, c₂(z₀, z₁) * ps₁(z₁) ∂μ`!
      let Id := ∫ z₁, nativeBCumulantDensity hl ![z₀, z₁] * (ps 1).eval z₁ ∂μ
      have hInt_z1 : (∫ z₁, nativeBCumulantDensity hl ![z₀, z₁] * (ps 0).eval z₀ * (ps 1).eval z₁ ∂μ) =
          (ps 0).eval z₀ * Id := by
        dsimp only [Id]; rw [← integral_const_mul]
        exact integral_congr_ae (Filter.Eventually.of_forall fun z₁ => by ring)
      rw [hInt_z1]
      have ha2d_eq : ∀ x₀ ∈ I,
          a2d x₀ z₀ = nativeGKernel lam x₀ z₀ *
            (qHermitePoly q (d 0)).eval x₀ * (qHermitePoly q (d 1)).eval z₀ *
            (qHermitePoly q (d 3)).eval z₀ * Id := by
        intro x₀ hx₀
        dsimp only [a2d, nativeANC2, Fd, cubicBasisDressed, Id, ps]
        rw [← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [qLaw_ae_mem_Icc hl] with z₁ hz₁
        rw [nativeBCumulantDensity_two_eq_mehler hl hz₀ hz₁, ← nativeGKernel_sq hl hz₀ hz₁,
          nativeGKernel_symm lam z₁ z₀]
        simp only [Matrix.cons_val_one, Matrix.cons_val_zero, q]; ring
      -- Match each of the 3 summands of `sumCactusCondFn_four`!
      have hs1 : ((ps 0).eval z₀ * Id) * ((ps 2).eval z₀ *
            ∫ x₀, ∫ y₁, ∫ y₂, nativeBCumulantDensity hl ![z₀, x₀, y₁, y₂] *
              (ps 3).eval x₀ * (ps 4).eval y₁ * (ps 5).eval y₂ ∂μ ∂μ ∂μ) =
          ∫ x₀, a2d x₀ z₀ * ace x₀ z₀ ∂μ := by
        rw [← mul_assoc, ← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [qLaw_ae_mem_Icc hl] with x₀ hx₀
        rw [ha2d_eq x₀ hx₀]
        dsimp only [ace, nativeAConn, Fe, cubicBasisDressed]
        conv_lhs => rw [← integral_const_mul]
        conv_rhs => rw [← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [qLaw_ae_mem_Icc hl] with y₁ hy₁
        conv_lhs => rw [← integral_const_mul]
        conv_rhs => rw [← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [qLaw_ae_mem_Icc hl] with y₂ hy₂
        rw [nativeBCumulant_four_eq_Q hl hz₀ hx₀ hy₁ hy₂, nativeQCumulant_four_cyc_shift hl z₀ x₀ y₁ y₂]
        dsimp only [ps]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
          Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Polynomial.eval_mul]
        have hp5 : (![qHermitePoly q (d 3) * qHermitePoly q (e 3), qHermitePoly q (d 2), qHermitePoly q (d 1),
          qHermitePoly q (d 0) * qHermitePoly q (e 0), qHermitePoly q (e 1), qHermitePoly q (e 2)] : Fin 6 → Polynomial ℝ) 5 =
          qHermitePoly q (e 2) := rfl
        rw [hp5, nativeGKernel_symm lam z₀ x₀]; ring
      have hs2 : ((ps 0).eval z₀ * Id) * ((ps 2).eval z₀ * (ps 4).eval z₀ *
            (∫ x₀, nativeBCumulantDensity hl ![z₀, x₀] * (ps 3).eval x₀ ∂μ) *
            (∫ y₂, nativeBCumulantDensity hl ![z₀, y₂] * (ps 5).eval y₂ ∂μ)) =
          ∫ x₀, a2d x₀ z₀ * a2e x₀ z₀ ∂μ := by
        rw [show ((ps 0).eval z₀ * Id) * ((ps 2).eval z₀ * (ps 4).eval z₀ *
              (∫ x₀, nativeBCumulantDensity hl ![z₀, x₀] * (ps 3).eval x₀ ∂μ) *
              (∫ y₂, nativeBCumulantDensity hl ![z₀, y₂] * (ps 5).eval y₂ ∂μ)) =
            (((ps 0).eval z₀ * Id) * (ps 2).eval z₀ * (ps 4).eval z₀ *
              (∫ y₂, nativeBCumulantDensity hl ![z₀, y₂] * (ps 5).eval y₂ ∂μ)) *
              (∫ x₀, nativeBCumulantDensity hl ![z₀, x₀] * (ps 3).eval x₀ ∂μ) by ring]
        rw [← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [qLaw_ae_mem_Icc hl] with x₀ hx₀
        rw [ha2d_eq x₀ hx₀]
        dsimp only [a2e, nativeANC2, Fe, cubicBasisDressed]
        rw [show (((ps 0).eval z₀ * Id) * (ps 2).eval z₀ * (ps 4).eval z₀ *
              ∫ y₂, nativeBCumulantDensity hl ![z₀, y₂] * (ps 5).eval y₂ ∂μ) *
              (nativeBCumulantDensity hl ![z₀, x₀] * (ps 3).eval x₀) =
            (((ps 0).eval z₀ * Id) * (ps 2).eval z₀ * (ps 4).eval z₀ *
              nativeBCumulantDensity hl ![z₀, x₀] * (ps 3).eval x₀) *
              ∫ y₂, nativeBCumulantDensity hl ![z₀, y₂] * (ps 5).eval y₂ ∂μ by ring]
        conv_lhs => rw [← integral_const_mul]
        conv_rhs => rw [← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [qLaw_ae_mem_Icc hl] with y₂ hy₂
        rw [nativeBCumulantDensity_two_eq_mehler hl hz₀ hx₀, ← nativeGKernel_sq hl hz₀ hx₀,
          nativeBCumulantDensity_two_eq_mehler hl hz₀ hy₂, ← nativeGKernel_sq hl hz₀ hy₂]
        dsimp only [ps]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
          Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Polynomial.eval_mul]
        have hp5 : (![qHermitePoly q (d 3) * qHermitePoly q (e 3), qHermitePoly q (d 2), qHermitePoly q (d 1),
          qHermitePoly q (d 0) * qHermitePoly q (e 0), qHermitePoly q (e 1), qHermitePoly q (e 2)] : Fin 6 → Polynomial ℝ) 5 =
          qHermitePoly q (e 2) := rfl
        rw [hp5, nativeGKernel_symm lam z₀ x₀, nativeGKernel_symm lam y₂ z₀]; ring
      have hs3 : ((ps 0).eval z₀ * Id) * ((ps 2).eval z₀ *
            ∫ x₀, nativeBCumulantDensity hl ![z₀, x₀] * (ps 5).eval x₀ * (ps 3).eval x₀ *
              (∫ y₁, nativeBCumulantDensity hl ![x₀, y₁] * (ps 4).eval y₁ ∂μ) ∂μ) =
          ∫ x₀, a2d x₀ z₀ * a1e x₀ z₀ ∂μ := by
        rw [← mul_assoc, ← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [qLaw_ae_mem_Icc hl] with x₀ hx₀
        rw [ha2d_eq x₀ hx₀]
        dsimp only [a1e, nativeANC1, Fe, cubicBasisDressed]
        rw [show ((ps 0).eval z₀ * Id * (ps 2).eval z₀) *
              (nativeBCumulantDensity hl ![z₀, x₀] * (ps 5).eval x₀ * (ps 3).eval x₀ *
                ∫ y₁, nativeBCumulantDensity hl ![x₀, y₁] * (ps 4).eval y₁ ∂μ) =
            ((ps 0).eval z₀ * Id * (ps 2).eval z₀ *
              nativeBCumulantDensity hl ![z₀, x₀] * (ps 5).eval x₀ * (ps 3).eval x₀) *
              ∫ y₁, nativeBCumulantDensity hl ![x₀, y₁] * (ps 4).eval y₁ ∂μ by ring]
        conv_lhs => rw [← integral_const_mul]
        conv_rhs => rw [← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [qLaw_ae_mem_Icc hl] with y₁ hy₁
        rw [nativeBCumulantDensity_two_eq_mehler hl hz₀ hx₀, ← nativeGKernel_sq hl hz₀ hx₀,
          nativeBCumulantDensity_two_eq_mehler hl hx₀ hy₁, ← nativeGKernel_sq hl hx₀ hy₁]
        dsimp only [ps]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
          Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Polynomial.eval_mul]
        have hp5 : (![qHermitePoly q (d 3) * qHermitePoly q (e 3), qHermitePoly q (d 2), qHermitePoly q (d 1),
          qHermitePoly q (d 0) * qHermitePoly q (e 0), qHermitePoly q (e 1), qHermitePoly q (e 2)] : Fin 6 → Polynomial ℝ) 5 =
          qHermitePoly q (e 2) := rfl
        rw [hp5, nativeGKernel_symm lam z₀ x₀, nativeGKernel_symm lam y₁ x₀]; ring
      rw [mul_add, mul_add, hs1, hs2, hs3]
      have hm0 : Continuous (fun x₀ : ℝ => (x₀, z₀)) := continuous_id.prodMk continuous_const
      have h2d_0 : ContinuousOn (fun x₀ => a2d x₀ z₀) I := by
        have hc := ha2d_c.comp hm0.continuousOn (fun (x₀ : ℝ) (hx₀ : x₀ ∈ I) => ⟨hx₀, hz₀⟩); exact hc
      have hce_0 : ContinuousOn (fun x₀ => ace x₀ z₀) I := by
        have hc := hace_c.comp hm0.continuousOn (fun (x₀ : ℝ) (hx₀ : x₀ ∈ I) => ⟨hx₀, hz₀⟩); exact hc
      have h2e_0 : ContinuousOn (fun x₀ => a2e x₀ z₀) I := by
        have hc := ha2e_c.comp hm0.continuousOn (fun (x₀ : ℝ) (hx₀ : x₀ ∈ I) => ⟨hx₀, hz₀⟩); exact hc
      have h1e_0 : ContinuousOn (fun x₀ => a1e x₀ z₀) I := by
        have hc := ha1e_c.comp hm0.continuousOn (fun (x₀ : ℝ) (hx₀ : x₀ ∈ I) => ⟨hx₀, hz₀⟩); exact hc
      have hi1 : Integrable (fun x₀ => a2d x₀ z₀ * ace x₀ z₀) μ := qLaw_integrable_of_continuousOn hl (h2d_0.mul hce_0)
      have hi2 : Integrable (fun x₀ => a2d x₀ z₀ * a2e x₀ z₀) μ := qLaw_integrable_of_continuousOn hl (h2d_0.mul h2e_0)
      have hi3 : Integrable (fun x₀ => a2d x₀ z₀ * a1e x₀ z₀) μ := qLaw_integrable_of_continuousOn hl (h2d_0.mul h1e_0)
      have hi12 : Integrable (fun x₀ => a2d x₀ z₀ * ace x₀ z₀ + a2d x₀ z₀ * a2e x₀ z₀) μ := hi1.add hi2
      rw [← integral_add hi1 hi2, ← integral_add hi12 hi3]
      exact integral_congr_ae (Filter.Eventually.of_forall fun x₀ => by ring)
    rw [integral_congr_ae ((qLaw_ae_mem_Icc hl).mono hstep)]
    refine qLaw_integral_swap hl ?_
    have hsw : Continuous (fun p : ℝ × ℝ => (p.2, p.1)) := continuous_snd.prodMk continuous_fst
    have hsw_m : Set.MapsTo (fun p : ℝ × ℝ => (p.2, p.1)) K2 K2 := fun p hp => ⟨hp.2, hp.1⟩
    have hc1 : ContinuousOn (fun p : ℝ × ℝ => a2d p.2 p.1) K2 := by
      have hc := ha2d_c.comp hsw.continuousOn hsw_m; exact hc
    have hc2 : ContinuousOn (fun p : ℝ × ℝ => ace p.2 p.1 + a2e p.2 p.1 + a1e p.2 p.1) K2 := by
      have hc := ((hace_c.add ha2e_c).add ha1e_c).comp hsw.continuousOn hsw_m; exact hc
    exact hc1.mul hc2
  -- (7) Term 7 = ∫∫ a1d * a2e
  have hT7 : (∫ z₀, ∫ z₃,
        nativeBCumulantDensity hl ![z₀, z₃] * (ps 0).eval z₀ * (ps 3).eval z₃ *
          ((ps 1).eval z₃ * ∫ z₂, nativeBCumulantDensity hl ![z₃, z₂] * (ps 2).eval z₂ ∂μ) *
          ((ps 4).eval z₀ * ∫ z₅, nativeBCumulantDensity hl ![z₀, z₅] * (ps 5).eval z₅ ∂μ)
        ∂μ ∂μ) =
      ∫ x₀, ∫ x₃, a1d x₀ x₃ * a2e x₀ x₃ ∂μ ∂μ := by
    have hstep : ∀ z₀ ∈ I, ∀ z₃ ∈ I,
        nativeBCumulantDensity hl ![z₀, z₃] * (ps 0).eval z₀ * (ps 3).eval z₃ *
          ((ps 1).eval z₃ * ∫ z₂, nativeBCumulantDensity hl ![z₃, z₂] * (ps 2).eval z₂ ∂μ) *
          ((ps 4).eval z₀ * ∫ z₅, nativeBCumulantDensity hl ![z₀, z₅] * (ps 5).eval z₅ ∂μ) =
        a1d z₃ z₀ * a2e z₃ z₀ := by
      intro z₀ hz₀ z₃ hz₃
      dsimp only [a1d, a2e, nativeANC1, nativeANC2, Fd, Fe, cubicBasisDressed]
      rw [show (∫ u, nativeGKernel lam z₃ u * nativeGKernel lam u z₃ * nativeGKernel lam z₃ z₀ *
            ((qHermitePoly q (d 0)).eval z₃ * (qHermitePoly q (d 1)).eval u *
              (qHermitePoly q (d 2)).eval z₃ * (qHermitePoly q (d 3)).eval z₀) ∂μ) =
          (nativeGKernel lam z₃ z₀ * (qHermitePoly q (d 0)).eval z₃ * (qHermitePoly q (d 2)).eval z₃ *
            (qHermitePoly q (d 3)).eval z₀) *
            ∫ u, nativeBCumulantDensity hl ![z₃, u] * (ps 2).eval u ∂μ by
        rw [← integral_const_mul]; refine integral_congr_ae ?_
        filter_upwards [qLaw_ae_mem_Icc hl] with u hu
        rw [nativeBCumulantDensity_two_eq_mehler hl hz₃ hu, ← nativeGKernel_sq hl hz₃ hu,
          nativeGKernel_symm lam u z₃]
        dsimp only [ps]; simp only [Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; ring]
      rw [show (∫ v, nativeGKernel lam z₃ z₀ * nativeGKernel lam z₀ v * nativeGKernel lam v z₀ *
            ((qHermitePoly q (e 0)).eval z₃ * (qHermitePoly q (e 1)).eval z₀ *
              (qHermitePoly q (e 2)).eval v * (qHermitePoly q (e 3)).eval z₀) ∂μ) =
          (nativeGKernel lam z₃ z₀ * (qHermitePoly q (e 0)).eval z₃ * (qHermitePoly q (e 1)).eval z₀ *
            (qHermitePoly q (e 3)).eval z₀) *
            ∫ v, nativeBCumulantDensity hl ![z₀, v] * (ps 5).eval v ∂μ by
        rw [← integral_const_mul]; refine integral_congr_ae ?_
        filter_upwards [qLaw_ae_mem_Icc hl] with v hv
        rw [nativeBCumulantDensity_two_eq_mehler hl hz₀ hv, ← nativeGKernel_sq hl hz₀ hv,
          nativeGKernel_symm lam v z₀]
        dsimp only [ps]
        have hp5 : (![qHermitePoly q (d 3) * qHermitePoly q (e 3), qHermitePoly q (d 2), qHermitePoly q (d 1),
          qHermitePoly q (d 0) * qHermitePoly q (e 0), qHermitePoly q (e 1), qHermitePoly q (e 2)] : Fin 6 → Polynomial ℝ) 5 =
          qHermitePoly q (e 2) := rfl
        rw [hp5]; ring]
      rw [nativeBCumulantDensity_two_eq_mehler hl hz₀ hz₃, ← nativeGKernel_sq hl hz₀ hz₃,
        nativeGKernel_symm lam z₀ z₃]
      dsimp only [ps]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Polynomial.eval_mul]
      ring
    have heq7 : (∫ z₀, ∫ z₃,
          nativeBCumulantDensity hl ![z₀, z₃] * (ps 0).eval z₀ * (ps 3).eval z₃ *
            ((ps 1).eval z₃ * ∫ z₂, nativeBCumulantDensity hl ![z₃, z₂] * (ps 2).eval z₂ ∂μ) *
            ((ps 4).eval z₀ * ∫ z₅, nativeBCumulantDensity hl ![z₀, z₅] * (ps 5).eval z₅ ∂μ) ∂μ ∂μ) =
        ∫ z₀, ∫ z₃, a1d z₃ z₀ * a2e z₃ z₀ ∂μ ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [qLaw_ae_mem_Icc hl] with z₀ hz₀
      refine integral_congr_ae ?_
      filter_upwards [qLaw_ae_mem_Icc hl] with z₃ hz₃
      exact hstep z₀ hz₀ z₃ hz₃
    rw [heq7]
    refine qLaw_integral_swap hl ?_
    have hsw : Continuous (fun p : ℝ × ℝ => (p.2, p.1)) := continuous_snd.prodMk continuous_fst
    have hsw_m : Set.MapsTo (fun p : ℝ × ℝ => (p.2, p.1)) K2 K2 := fun p hp => ⟨hp.2, hp.1⟩
    have hc1 : ContinuousOn (fun p : ℝ × ℝ => a1d p.2 p.1) K2 := by
      have hc := ha1d_c.comp hsw.continuousOn hsw_m; exact hc
    have hc2 : ContinuousOn (fun p : ℝ × ℝ => a2e p.2 p.1) K2 := by
      have hc := ha2e_c.comp hsw.continuousOn hsw_m; exact hc
    exact hc1.mul hc2
  -- (8) Term 8 = A1_term + ∫∫ a1d * a1e + I_term
  have hT8 : (∫ z₀, ∫ z₅,
        nativeBCumulantDensity hl ![z₀, z₅] * (ps 0).eval z₀ * (ps 5).eval z₅ *
          sumCactusCondFn hl (nativeBCumulantDensity hl)
            ![fun x => (ps 1).eval x, fun x => (ps 2).eval x, fun x => (ps 3).eval x, fun x => (ps 4).eval x] z₅
        ∂μ ∂μ) =
      (∫ x₀, ∫ x₁, ∫ x₂, ∫ x₃, ∫ y₁,
        Fd x₀ x₁ x₂ x₃ * Fe x₀ y₁ x₂ x₃ * nativeK4Theta hl 0 ![x₀, x₁, x₂, y₁] ∂μ ∂μ ∂μ ∂μ ∂μ) +
      (∫ x₀, ∫ x₃, a1d x₀ x₃ * a1e x₀ x₃ ∂μ ∂μ) +
      (∫ x₀, ∫ x₁, ∫ x₂, ∫ x₃, Fd x₀ x₁ x₂ x₃ * Fe x₀ x₁ x₂ x₃ ∂μ ∂μ ∂μ ∂μ) := by
    -- Unfold `sumCactusCondFn_four` at `z₅ ∈ I` and split into 3 integrals `(8a) + (8b) + (8c)`!
    let t8a (z₀ z₅ : ℝ) : ℝ :=
      nativeBCumulantDensity hl ![z₀, z₅] * (ps 0).eval z₀ * (ps 5).eval z₅ *
        ((ps 1).eval z₅ * ∫ z₂, ∫ z₃, ∫ z₄,
          nativeBCumulantDensity hl ![z₅, z₂, z₃, z₄] * (ps 2).eval z₂ * (ps 3).eval z₃ * (ps 4).eval z₄ ∂μ ∂μ ∂μ)
    let t8b (z₀ z₅ : ℝ) : ℝ :=
      nativeBCumulantDensity hl ![z₀, z₅] * (ps 0).eval z₀ * (ps 5).eval z₅ *
        ((ps 1).eval z₅ * (ps 3).eval z₅ *
          (∫ z₂, nativeBCumulantDensity hl ![z₅, z₂] * (ps 2).eval z₂ ∂μ) *
          (∫ z₄, nativeBCumulantDensity hl ![z₅, z₄] * (ps 4).eval z₄ ∂μ))
    let t8c (z₀ z₅ : ℝ) : ℝ :=
      nativeBCumulantDensity hl ![z₀, z₅] * (ps 0).eval z₀ * (ps 5).eval z₅ *
        ((ps 1).eval z₅ * ∫ z₄, nativeBCumulantDensity hl ![z₅, z₄] * (ps 4).eval z₄ * (ps 2).eval z₄ *
          (∫ z₃, nativeBCumulantDensity hl ![z₄, z₃] * (ps 3).eval z₃ ∂μ) ∂μ)
    have hsplit_pt : ∀ z₀ ∈ I, ∀ z₅ ∈ I,
        nativeBCumulantDensity hl ![z₀, z₅] * (ps 0).eval z₀ * (ps 5).eval z₅ *
          sumCactusCondFn hl (nativeBCumulantDensity hl)
            ![fun x => (ps 1).eval x, fun x => (ps 2).eval x, fun x => (ps 3).eval x, fun x => (ps 4).eval x] z₅ =
        t8a z₀ z₅ + t8b z₀ z₅ + t8c z₀ z₅ := by
      intro z₀ _ z₅ hz₅
      rw [sumCactusCondFn_four hl (nativeBCumulantDensity_continuousOn hl)
        (fun r hr => nativeBCumulantDensity_odd_eq_zero hl hr) _
        (fun i => by fin_cases i; exact hps_c 1; exact hps_c 2; exact hps_c 3; exact hps_c 4) hz₅]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons, t8a, t8b, t8c]; ring
    -- Continuity of `t8a`, `t8b`, `t8c` on `K2`
    have hpre_c : ContinuousOn (fun p : ℝ × ℝ =>
        nativeBCumulantDensity hl ![p.1, p.2] * (ps 0).eval p.1 * (ps 5).eval p.2 * (ps 1).eval p.2) K2 := by
      have hm : Continuous (fun p : ℝ × ℝ => (![p.1, p.2] : Fin 2 → ℝ)) :=
        continuous_pi fun i => by fin_cases i; exact continuous_fst; exact continuous_snd
      have hB2p : ContinuousOn (fun p : ℝ × ℝ => nativeBCumulantDensity hl ![p.1, p.2]) K2 := by
        have hc := hB2_c.comp hm.continuousOn (fun (p : ℝ × ℝ) (hp : p ∈ K2) (i : Fin 2) _ => by
          fin_cases i; exact hp.1; exact hp.2); exact hc
      exact ((hB2p.mul ((ps 0).continuous.comp continuous_fst).continuousOn).mul
        ((ps 5).continuous.comp continuous_snd).continuousOn).mul
        ((ps 1).continuous.comp continuous_snd).continuousOn
    have h8a_c : ContinuousOn (fun p : ℝ × ℝ => t8a p.1 p.2) K2 := by
      have h3i : ContinuousOn (fun z₅ : ℝ => ∫ z₂, ∫ z₃, ∫ z₄,
          nativeBCumulantDensity hl ![z₅, z₂, z₃, z₄] * (ps 2).eval z₂ * (ps 3).eval z₃ * (ps 4).eval z₄ ∂μ ∂μ ∂μ) I := by
        refine qLaw_integral_continuousOn hl isCompact_Icc (g := fun z₅ z₂ => ∫ z₃, ∫ z₄,
          nativeBCumulantDensity hl ![z₅, z₂, z₃, z₄] * (ps 2).eval z₂ * (ps 3).eval z₃ * (ps 4).eval z₄ ∂μ ∂μ) ?_
        refine qLaw_integral_continuousOn hl (isCompact_Icc.prod isCompact_Icc) (g := fun q z₃ => ∫ z₄,
          nativeBCumulantDensity hl ![q.1, q.2, z₃, z₄] * (ps 2).eval q.2 * (ps 3).eval z₃ * (ps 4).eval z₄ ∂μ) ?_
        refine qLaw_integral_continuousOn hl ((isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc)
          (g := fun r z₄ => nativeBCumulantDensity hl ![r.1.1, r.1.2, r.2, z₄] * (ps 2).eval r.1.2 * (ps 3).eval r.2 * (ps 4).eval z₄) ?_
        have hmap : Continuous (fun w : ((ℝ × ℝ) × ℝ) × ℝ => (![w.1.1.1, w.1.1.2, w.1.2, w.2] : Fin 4 → ℝ)) :=
          continuous_pi fun i => by
            fin_cases i
            · exact continuous_fst.comp (continuous_fst.comp continuous_fst)
            · exact continuous_snd.comp (continuous_fst.comp continuous_fst)
            · exact continuous_snd.comp continuous_fst
            · exact continuous_snd
        have hB4w : ContinuousOn (fun w : ((ℝ × ℝ) × ℝ) × ℝ => nativeBCumulantDensity hl ![w.1.1.1, w.1.1.2, w.1.2, w.2])
            (((I ×ˢ I) ×ˢ I) ×ˢ I) := by
          have hc := hB4_c.comp hmap.continuousOn
            (fun (w : ((ℝ × ℝ) × ℝ) × ℝ) (hw : w ∈ ((I ×ˢ I) ×ˢ I) ×ˢ I) (i : Fin 4) _ => by
              fin_cases i; exact hw.1.1.1; exact hw.1.1.2; exact hw.1.2; exact hw.2)
          exact hc
        exact ((hB4w.mul ((ps 2).continuous.comp (continuous_snd.comp (continuous_fst.comp continuous_fst))).continuousOn).mul
          ((ps 3).continuous.comp (continuous_snd.comp continuous_fst)).continuousOn).mul
          ((ps 4).continuous.comp continuous_snd).continuousOn
      have h3p : ContinuousOn (fun p : ℝ × ℝ => ∫ z₂, ∫ z₃, ∫ z₄,
          nativeBCumulantDensity hl ![p.2, z₂, z₃, z₄] * (ps 2).eval z₂ * (ps 3).eval z₃ * (ps 4).eval z₄ ∂μ ∂μ ∂μ) K2 := by
        have hc := h3i.comp continuous_snd.continuousOn (fun (p : ℝ × ℝ) (hp : p ∈ K2) => hp.2); exact hc
      exact (hpre_c.mul h3p).congr fun p _ => by simp only [Pi.mul_apply]; dsimp only [t8a]; ring
    have h1i_c : ∀ j : Fin 6, ContinuousOn (fun z : ℝ => ∫ y, nativeBCumulantDensity hl ![z, y] * (ps j).eval y ∂μ) I := by
      intro j
      refine qLaw_integral_continuousOn hl isCompact_Icc (g := fun z y => nativeBCumulantDensity hl ![z, y] * (ps j).eval y) ?_
      have hm : Continuous (fun p : ℝ × ℝ => (![p.1, p.2] : Fin 2 → ℝ)) :=
        continuous_pi fun i => by fin_cases i; exact continuous_fst; exact continuous_snd
      have hB2p : ContinuousOn (fun p : ℝ × ℝ => nativeBCumulantDensity hl ![p.1, p.2]) K2 := by
        have hc := hB2_c.comp hm.continuousOn (fun (p : ℝ × ℝ) (hp : p ∈ K2) (i : Fin 2) _ => by
          fin_cases i; exact hp.1; exact hp.2); exact hc
      exact hB2p.mul ((ps j).continuous.comp continuous_snd).continuousOn
    have h8b_c : ContinuousOn (fun p : ℝ × ℝ => t8b p.1 p.2) K2 := by
      have hi2 : ContinuousOn (fun p : ℝ × ℝ => ∫ z₂, nativeBCumulantDensity hl ![p.2, z₂] * (ps 2).eval z₂ ∂μ) K2 := by
        have hc := (h1i_c 2).comp continuous_snd.continuousOn (fun (p : ℝ × ℝ) (hp : p ∈ K2) => hp.2); exact hc
      have hi4 : ContinuousOn (fun p : ℝ × ℝ => ∫ z₄, nativeBCumulantDensity hl ![p.2, z₄] * (ps 4).eval z₄ ∂μ) K2 := by
        have hc := (h1i_c 4).comp continuous_snd.continuousOn (fun (p : ℝ × ℝ) (hp : p ∈ K2) => hp.2); exact hc
      exact (((hpre_c.mul ((ps 3).continuous.comp continuous_snd).continuousOn).mul hi2).mul hi4).congr fun p _ => by
        simp only [Pi.mul_apply, Function.comp_apply]; dsimp only [t8b]; ring
    have h8c_c : ContinuousOn (fun p : ℝ × ℝ => t8c p.1 p.2) K2 := by
      have h2i : ContinuousOn (fun z₅ : ℝ => ∫ z₄, nativeBCumulantDensity hl ![z₅, z₄] * (ps 4).eval z₄ * (ps 2).eval z₄ *
          (∫ z₃, nativeBCumulantDensity hl ![z₄, z₃] * (ps 3).eval z₃ ∂μ) ∂μ) I := by
        refine qLaw_integral_continuousOn hl isCompact_Icc (g := fun z₅ z₄ =>
          nativeBCumulantDensity hl ![z₅, z₄] * (ps 4).eval z₄ * (ps 2).eval z₄ *
            (∫ z₃, nativeBCumulantDensity hl ![z₄, z₃] * (ps 3).eval z₃ ∂μ)) ?_
        have hm : Continuous (fun p : ℝ × ℝ => (![p.1, p.2] : Fin 2 → ℝ)) :=
          continuous_pi fun i => by fin_cases i; exact continuous_fst; exact continuous_snd
        have hB2p : ContinuousOn (fun p : ℝ × ℝ => nativeBCumulantDensity hl ![p.1, p.2]) K2 := by
          have hc := hB2_c.comp hm.continuousOn (fun (p : ℝ × ℝ) (hp : p ∈ K2) (i : Fin 2) _ => by
            fin_cases i; exact hp.1; exact hp.2); exact hc
        have hi3 : ContinuousOn (fun p : ℝ × ℝ => ∫ z₃, nativeBCumulantDensity hl ![p.2, z₃] * (ps 3).eval z₃ ∂μ) K2 := by
          have hc := (h1i_c 3).comp continuous_snd.continuousOn (fun (p : ℝ × ℝ) (hp : p ∈ K2) => hp.2); exact hc
        exact ((hB2p.mul ((ps 4).continuous.comp continuous_snd).continuousOn).mul
          ((ps 2).continuous.comp continuous_snd).continuousOn).mul hi3
      have h2p : ContinuousOn (fun p : ℝ × ℝ => ∫ z₄, nativeBCumulantDensity hl ![p.2, z₄] * (ps 4).eval z₄ * (ps 2).eval z₄ *
          (∫ z₃, nativeBCumulantDensity hl ![z₄, z₃] * (ps 3).eval z₃ ∂μ) ∂μ) K2 := by
        have hc := h2i.comp continuous_snd.continuousOn (fun (p : ℝ × ℝ) (hp : p ∈ K2) => hp.2); exact hc
      exact (hpre_c.mul h2p).congr fun p _ => by simp only [Pi.mul_apply]; dsimp only [t8c]; ring
    have hsplit_int : (∫ z₀, ∫ z₅,
          nativeBCumulantDensity hl ![z₀, z₅] * (ps 0).eval z₀ * (ps 5).eval z₅ *
            sumCactusCondFn hl (nativeBCumulantDensity hl)
              ![fun x => (ps 1).eval x, fun x => (ps 2).eval x, fun x => (ps 3).eval x, fun x => (ps 4).eval x] z₅
          ∂μ ∂μ) =
        (∫ z₀, ∫ z₅, t8a z₀ z₅ ∂μ ∂μ) + (∫ z₀, ∫ z₅, t8b z₀ z₅ ∂μ ∂μ) + (∫ z₀, ∫ z₅, t8c z₀ z₅ ∂μ ∂μ) := by
      have ho_a : Integrable (fun z₀ => ∫ z₅, t8a z₀ z₅ ∂μ) μ :=
        qLaw_integrable_of_continuousOn hl (qLaw_integral_continuousOn hl isCompact_Icc h8a_c)
      have ho_b : Integrable (fun z₀ => ∫ z₅, t8b z₀ z₅ ∂μ) μ :=
        qLaw_integrable_of_continuousOn hl (qLaw_integral_continuousOn hl isCompact_Icc h8b_c)
      have ho_c : Integrable (fun z₀ => ∫ z₅, t8c z₀ z₅ ∂μ) μ :=
        qLaw_integrable_of_continuousOn hl (qLaw_integral_continuousOn hl isCompact_Icc h8c_c)
      have ho_ab : Integrable (fun z₀ => (∫ z₅, t8a z₀ z₅ ∂μ) + (∫ z₅, t8b z₀ z₅ ∂μ)) μ := ho_a.add ho_b
      rw [← integral_add ho_a ho_b, ← integral_add ho_ab ho_c]
      refine integral_congr_ae ?_
      filter_upwards [qLaw_ae_mem_Icc hl] with z₀ hz₀
      have hm_z0 : Continuous (fun z₅ : ℝ => (z₀, z₅)) := continuous_const.prodMk continuous_id
      have hi_a : Integrable (fun z₅ => t8a z₀ z₅) μ := by
        have hc := h8a_c.comp hm_z0.continuousOn (fun (z₅ : ℝ) (hz₅ : z₅ ∈ I) => ⟨hz₀, hz₅⟩)
        exact qLaw_integrable_of_continuousOn hl hc
      have hi_b : Integrable (fun z₅ => t8b z₀ z₅) μ := by
        have hc := h8b_c.comp hm_z0.continuousOn (fun (z₅ : ℝ) (hz₅ : z₅ ∈ I) => ⟨hz₀, hz₅⟩)
        exact qLaw_integrable_of_continuousOn hl hc
      have hi_c : Integrable (fun z₅ => t8c z₀ z₅) μ := by
        have hc := h8c_c.comp hm_z0.continuousOn (fun (z₅ : ℝ) (hz₅ : z₅ ∈ I) => ⟨hz₀, hz₅⟩)
        exact qLaw_integrable_of_continuousOn hl hc
      have hi_ab : Integrable (fun z₅ => t8a z₀ z₅ + t8b z₀ z₅) μ := hi_a.add hi_b
      rw [← integral_add hi_a hi_b, ← integral_add hi_ab hi_c]
      refine integral_congr_ae ?_
      filter_upwards [qLaw_ae_mem_Icc hl] with z₅ hz₅
      exact hsplit_pt z₀ hz₀ z₅ hz₅
    rw [hsplit_int]
    -- Match (8a) = A1_term
    have h8a_eq : (∫ z₀, ∫ z₅, t8a z₀ z₅ ∂μ ∂μ) =
        ∫ x₀, ∫ x₁, ∫ x₂, ∫ x₃, ∫ y₁,
          Fd x₀ x₁ x₂ x₃ * Fe x₀ y₁ x₂ x₃ * nativeK4Theta hl 0 ![x₀, x₁, x₂, y₁] ∂μ ∂μ ∂μ ∂μ ∂μ := by
      have hL_cont : ContinuousOn (fun xs : Fin 5 → ℝ =>
          nativeBCumulantDensity hl ![xs 0, xs 1] * (ps 0).eval (xs 0) * (ps 5).eval (xs 1) * (ps 1).eval (xs 1) *
            nativeBCumulantDensity hl ![xs 1, xs 2, xs 3, xs 4] * (ps 2).eval (xs 2) * (ps 3).eval (xs 3) * (ps 4).eval (xs 4))
          (Set.pi Set.univ fun _ : Fin 5 => I) :=
        (((((((continuousOn_vec2_Icc 0 1 hB2_c).mul (continuousOn_coord_Icc 0 (hps_c 0))).mul
          (continuousOn_coord_Icc 1 (hps_c 5))).mul (continuousOn_coord_Icc 1 (hps_c 1))).mul
          (continuousOn_vec4_Icc 1 2 3 4 hB4_c)).mul (continuousOn_coord_Icc 2 (hps_c 2))).mul
          (continuousOn_coord_Icc 3 (hps_c 3))).mul (continuousOn_coord_Icc 4 (hps_c 4))
      have hL_pull : (∫ z₀, ∫ z₅, t8a z₀ z₅ ∂μ ∂μ) =
          ∫ z₀, ∫ z₅, ∫ z₂, ∫ z₃, ∫ z₄,
            nativeBCumulantDensity hl ![z₀, z₅] * (ps 0).eval z₀ * (ps 5).eval z₅ * (ps 1).eval z₅ *
              nativeBCumulantDensity hl ![z₅, z₂, z₃, z₄] * (ps 2).eval z₂ * (ps 3).eval z₃ * (ps 4).eval z₄
            ∂μ ∂μ ∂μ ∂μ ∂μ := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun z₀ =>
          integral_congr_ae (Filter.Eventually.of_forall fun z₅ => ?_))
        dsimp only [t8a]; rw [← mul_assoc, ← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun z₂ => ?_)
        dsimp only; rw [← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun z₃ => ?_)
        dsimp only; rw [← integral_const_mul]
        exact integral_congr_ae (Filter.Eventually.of_forall fun z₄ => by ring)
      have hK4_c : ContinuousOn (nativeK4Theta hl 0) (Set.pi Set.univ fun _ : Fin 4 => I) :=
        hQ4_c.congr fun xs hxs => nativeK4Theta_zero hl (fun i => hxs i (Set.mem_univ _))
      have hR_cont : ContinuousOn (fun xs : Fin 5 → ℝ =>
          Fd (xs 0) (xs 1) (xs 2) (xs 3) * Fe (xs 0) (xs 4) (xs 2) (xs 3) *
            nativeK4Theta hl 0 ![xs 0, xs 1, xs 2, xs 4])
          (Set.pi Set.univ fun _ : Fin 5 => I) :=
        ((continuousOn_quad_coord_Icc 0 1 2 3 hFd_c).mul (continuousOn_quad_coord_Icc 0 4 2 3 hFe_c)).mul
          (continuousOn_vec4_Icc 0 1 2 4 hK4_c)
      rw [hL_pull,
        ← pi_integral_fin5_curried hl (f := fun z₀ z₅ z₂ z₃ z₄ =>
          nativeBCumulantDensity hl ![z₀, z₅] * (ps 0).eval z₀ * (ps 5).eval z₅ * (ps 1).eval z₅ *
            nativeBCumulantDensity hl ![z₅, z₂, z₃, z₄] * (ps 2).eval z₂ * (ps 3).eval z₃ * (ps 4).eval z₄) hL_cont,
        ← pi_integral_fin5_curried hl (f := fun x₀ x₁ x₂ x₃ y₁ =>
          Fd x₀ x₁ x₂ x₃ * Fe x₀ y₁ x₂ x₃ * nativeK4Theta hl 0 ![x₀, x₁, x₂, y₁]) hR_cont]
      let σ : Equiv.Perm (Fin 5) :=
        ⟨![3, 2, 1, 0, 4], ![3, 2, 1, 0, 4], by decide, by decide⟩
      rw [← qLaw_pi_perm_eq hl σ]
      refine integral_congr_ae ?_
      filter_upwards [qLaw_pi_ae_mem_Icc hl 5] with xs hxs
      change nativeBCumulantDensity hl ![xs 3, xs 2] * (ps 0).eval (xs 3) * (ps 5).eval (xs 2) * (ps 1).eval (xs 2) *
          nativeBCumulantDensity hl ![xs 2, xs 1, xs 0, xs 4] * (ps 2).eval (xs 1) * (ps 3).eval (xs 0) * (ps 4).eval (xs 4) = _
      rw [nativeBCumulantDensity_two_eq_mehler hl (hxs 3) (hxs 2), ← nativeGKernel_sq hl (hxs 3) (hxs 2),
        nativeBCumulant_four_eq_Q hl (hxs 2) (hxs 1) (hxs 0) (hxs 4),
        nativeK4Theta_zero hl (fun i => by fin_cases i; exact hxs 0; exact hxs 1; exact hxs 2; exact hxs 4)]
      have hQeq : nativeQCumulantDensity hl ![xs 2, xs 1, xs 0, xs 4] =
          nativeQCumulantDensity hl ![xs 0, xs 1, xs 2, xs 4] := by
        rw [nativeQCumulant_four_rev hl, ← nativeQCumulant_four_cyc_shift hl]
      rw [hQeq]
      dsimp only [Fd, Fe, cubicBasisDressed, ps]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Polynomial.eval_mul]
      have hp5 : (![qHermitePoly q (d 3) * qHermitePoly q (e 3), qHermitePoly q (d 2), qHermitePoly q (d 1),
        qHermitePoly q (d 0) * qHermitePoly q (e 0), qHermitePoly q (e 1), qHermitePoly q (e 2)] : Fin 6 → Polynomial ℝ) 5 =
        qHermitePoly q (e 2) := rfl
      rw [hp5, nativeGKernel_symm lam (xs 3) (xs 2), nativeGKernel_symm lam (xs 2) (xs 1),
        nativeGKernel_symm lam (xs 1) (xs 0)]
      ring
    -- Match (8b) = ∫∫ a1d * a1e
    have h8b_eq : (∫ z₀, ∫ z₅, t8b z₀ z₅ ∂μ ∂μ) = ∫ x₀, ∫ x₃, a1d x₀ x₃ * a1e x₀ x₃ ∂μ ∂μ := by
      have hpt : ∀ z₀ ∈ I, ∀ z₅ ∈ I, t8b z₀ z₅ = a1d z₅ z₀ * a1e z₅ z₀ := by
        intro z₀ hz₀ z₅ hz₅
        dsimp only [t8b, a1d, a1e, nativeANC1, Fd, Fe, cubicBasisDressed]
        rw [show (∫ u, nativeGKernel lam z₅ u * nativeGKernel lam u z₅ * nativeGKernel lam z₅ z₀ *
              ((qHermitePoly q (d 0)).eval z₅ * (qHermitePoly q (d 1)).eval u *
                (qHermitePoly q (d 2)).eval z₅ * (qHermitePoly q (d 3)).eval z₀) ∂μ) =
            (nativeGKernel lam z₅ z₀ * (qHermitePoly q (d 0)).eval z₅ * (qHermitePoly q (d 2)).eval z₅ *
              (qHermitePoly q (d 3)).eval z₀) *
              ∫ u, nativeBCumulantDensity hl ![z₅, u] * (ps 2).eval u ∂μ by
          rw [← integral_const_mul]; refine integral_congr_ae ?_
          filter_upwards [qLaw_ae_mem_Icc hl] with u hu
          rw [nativeBCumulantDensity_two_eq_mehler hl hz₅ hu, ← nativeGKernel_sq hl hz₅ hu,
            nativeGKernel_symm lam u z₅]
          dsimp only [ps]; simp only [Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; ring]
        rw [show (∫ u, nativeGKernel lam z₅ u * nativeGKernel lam u z₅ * nativeGKernel lam z₅ z₀ *
              ((qHermitePoly q (e 0)).eval z₅ * (qHermitePoly q (e 1)).eval u *
                (qHermitePoly q (e 2)).eval z₅ * (qHermitePoly q (e 3)).eval z₀) ∂μ) =
            (nativeGKernel lam z₅ z₀ * (qHermitePoly q (e 0)).eval z₅ * (qHermitePoly q (e 2)).eval z₅ *
              (qHermitePoly q (e 3)).eval z₀) *
              ∫ u, nativeBCumulantDensity hl ![z₅, u] * (ps 4).eval u ∂μ by
          rw [← integral_const_mul]; refine integral_congr_ae ?_
          filter_upwards [qLaw_ae_mem_Icc hl] with u hu
          rw [nativeBCumulantDensity_two_eq_mehler hl hz₅ hu, ← nativeGKernel_sq hl hz₅ hu,
            nativeGKernel_symm lam u z₅]
          dsimp only [ps]; simp only [Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]; ring]
        rw [nativeBCumulantDensity_two_eq_mehler hl hz₀ hz₅, ← nativeGKernel_sq hl hz₀ hz₅,
          nativeGKernel_symm lam z₀ z₅]
        dsimp only [ps]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
          Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Polynomial.eval_mul]
        have hp5 : (![qHermitePoly q (d 3) * qHermitePoly q (e 3), qHermitePoly q (d 2), qHermitePoly q (d 1),
          qHermitePoly q (d 0) * qHermitePoly q (e 0), qHermitePoly q (e 1), qHermitePoly q (e 2)] : Fin 6 → Polynomial ℝ) 5 =
          qHermitePoly q (e 2) := rfl
        rw [hp5]; ring
      have heq8b : (∫ z₀, ∫ z₅, t8b z₀ z₅ ∂μ ∂μ) = ∫ z₀, ∫ z₅, a1d z₅ z₀ * a1e z₅ z₀ ∂μ ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [qLaw_ae_mem_Icc hl] with z₀ hz₀
        refine integral_congr_ae ?_
        filter_upwards [qLaw_ae_mem_Icc hl] with z₅ hz₅
        exact hpt z₀ hz₀ z₅ hz₅
      rw [heq8b]
      refine qLaw_integral_swap hl ?_
      have hsw : Continuous (fun p : ℝ × ℝ => (p.2, p.1)) := continuous_snd.prodMk continuous_fst
      have hsw_m : Set.MapsTo (fun p : ℝ × ℝ => (p.2, p.1)) K2 K2 := fun p hp => ⟨hp.2, hp.1⟩
      have hc1 : ContinuousOn (fun p : ℝ × ℝ => a1d p.2 p.1) K2 := by
        have hc := ha1d_c.comp hsw.continuousOn hsw_m; exact hc
      have hc2 : ContinuousOn (fun p : ℝ × ℝ => a1e p.2 p.1) K2 := by
        have hc := ha1e_c.comp hsw.continuousOn hsw_m; exact hc
      exact hc1.mul hc2
    -- Match (8c) = I_term
    have h8c_eq : (∫ z₀, ∫ z₅, t8c z₀ z₅ ∂μ ∂μ) =
        ∫ x₀, ∫ x₁, ∫ x₂, ∫ x₃, Fd x₀ x₁ x₂ x₃ * Fe x₀ x₁ x₂ x₃ ∂μ ∂μ ∂μ ∂μ := by
      have hL_cont : ContinuousOn (fun xs : Fin 4 → ℝ =>
          nativeBCumulantDensity hl ![xs 0, xs 1] * (ps 0).eval (xs 0) * (ps 5).eval (xs 1) * (ps 1).eval (xs 1) *
            nativeBCumulantDensity hl ![xs 1, xs 2] * (ps 4).eval (xs 2) * (ps 2).eval (xs 2) *
            nativeBCumulantDensity hl ![xs 2, xs 3] * (ps 3).eval (xs 3))
          (Set.pi Set.univ fun _ : Fin 4 => I) :=
        ((((((((continuousOn_vec2_Icc 0 1 hB2_c).mul (continuousOn_coord_Icc 0 (hps_c 0))).mul
          (continuousOn_coord_Icc 1 (hps_c 5))).mul (continuousOn_coord_Icc 1 (hps_c 1))).mul
          (continuousOn_vec2_Icc 1 2 hB2_c)).mul (continuousOn_coord_Icc 2 (hps_c 4))).mul
          (continuousOn_coord_Icc 2 (hps_c 2))).mul (continuousOn_vec2_Icc 2 3 hB2_c)).mul
          (continuousOn_coord_Icc 3 (hps_c 3))
      have hL_pull : (∫ z₀, ∫ z₅, t8c z₀ z₅ ∂μ ∂μ) =
          ∫ z₀, ∫ z₅, ∫ z₄, ∫ z₃,
            nativeBCumulantDensity hl ![z₀, z₅] * (ps 0).eval z₀ * (ps 5).eval z₅ * (ps 1).eval z₅ *
              nativeBCumulantDensity hl ![z₅, z₄] * (ps 4).eval z₄ * (ps 2).eval z₄ *
              nativeBCumulantDensity hl ![z₄, z₃] * (ps 3).eval z₃
            ∂μ ∂μ ∂μ ∂μ := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun z₀ =>
          integral_congr_ae (Filter.Eventually.of_forall fun z₅ => ?_))
        dsimp only [t8c]; rw [← mul_assoc, ← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun z₄ => ?_)
        dsimp only
        rw [show (nativeBCumulantDensity hl ![z₀, z₅] * (ps 0).eval z₀ * (ps 5).eval z₅ * (ps 1).eval z₅) *
              (nativeBCumulantDensity hl ![z₅, z₄] * (ps 4).eval z₄ * (ps 2).eval z₄ *
                ∫ z₃, nativeBCumulantDensity hl ![z₄, z₃] * (ps 3).eval z₃ ∂μ) =
            (nativeBCumulantDensity hl ![z₀, z₅] * (ps 0).eval z₀ * (ps 5).eval z₅ * (ps 1).eval z₅ *
              nativeBCumulantDensity hl ![z₅, z₄] * (ps 4).eval z₄ * (ps 2).eval z₄) *
              ∫ z₃, nativeBCumulantDensity hl ![z₄, z₃] * (ps 3).eval z₃ ∂μ by ring]
        rw [← integral_const_mul]
        exact integral_congr_ae (Filter.Eventually.of_forall fun z₃ => by ring)
      have hR_cont : ContinuousOn (fun xs : Fin 4 → ℝ =>
          Fd (xs 0) (xs 1) (xs 2) (xs 3) * Fe (xs 0) (xs 1) (xs 2) (xs 3))
          (Set.pi Set.univ fun _ : Fin 4 => I) := hFd_c.mul hFe_c
      rw [hL_pull,
        ← pi_integral_fin4_curried hl (f := fun z₀ z₅ z₄ z₃ =>
          nativeBCumulantDensity hl ![z₀, z₅] * (ps 0).eval z₀ * (ps 5).eval z₅ * (ps 1).eval z₅ *
            nativeBCumulantDensity hl ![z₅, z₄] * (ps 4).eval z₄ * (ps 2).eval z₄ *
            nativeBCumulantDensity hl ![z₄, z₃] * (ps 3).eval z₃) hL_cont,
        ← pi_integral_fin4_curried hl (f := fun x₀ x₁ x₂ x₃ =>
          Fd x₀ x₁ x₂ x₃ * Fe x₀ x₁ x₂ x₃) hR_cont]
      let σ : Equiv.Perm (Fin 4) :=
        ⟨![3, 2, 1, 0], ![3, 2, 1, 0], by decide, by decide⟩
      rw [← qLaw_pi_perm_eq hl σ]
      refine integral_congr_ae ?_
      filter_upwards [qLaw_pi_ae_mem_Icc hl 4] with xs hxs
      change nativeBCumulantDensity hl ![xs 3, xs 2] * (ps 0).eval (xs 3) * (ps 5).eval (xs 2) * (ps 1).eval (xs 2) *
          nativeBCumulantDensity hl ![xs 2, xs 1] * (ps 4).eval (xs 1) * (ps 2).eval (xs 1) *
          nativeBCumulantDensity hl ![xs 1, xs 0] * (ps 3).eval (xs 0) = _
      rw [nativeBCumulantDensity_two_eq_mehler hl (hxs 3) (hxs 2), ← nativeGKernel_sq hl (hxs 3) (hxs 2),
        nativeBCumulantDensity_two_eq_mehler hl (hxs 2) (hxs 1), ← nativeGKernel_sq hl (hxs 2) (hxs 1),
        nativeBCumulantDensity_two_eq_mehler hl (hxs 1) (hxs 0), ← nativeGKernel_sq hl (hxs 1) (hxs 0)]
      dsimp only [Fd, Fe, cubicBasisDressed, ps]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Polynomial.eval_mul]
      have hp5 : (![qHermitePoly q (d 3) * qHermitePoly q (e 3), qHermitePoly q (d 2), qHermitePoly q (d 1),
        qHermitePoly q (d 0) * qHermitePoly q (e 0), qHermitePoly q (e 1), qHermitePoly q (e 2)] : Fin 6 → Polynomial ℝ) 5 =
        qHermitePoly q (e 2) := rfl
      rw [hp5, nativeGKernel_symm lam (xs 3) (xs 2), nativeGKernel_symm lam (xs 2) (xs 1),
        nativeGKernel_symm lam (xs 1) (xs 0)]
      ring
    rw [h8a_eq, h8b_eq, h8c_eq]
  -- Combine all 8 terms (`hT1`..`hT8`) into `(1/16) * nativeFourTermForm + ∫∫ a0(Fd) * a0(Fe)`!
  rw [hT1, hT2, hT3, hT4, hT5, hT6, hT7, hT8]
  -- Collect the 9 projection-Gram integrals into `∫∫ (a1d + a2d + acd) * (a1e + a2e + ace)`!
  have ha0_expand : (∫ x₀, ∫ x₃, nativeA0Kernel hl Fd x₀ x₃ * nativeA0Kernel hl Fe x₀ x₃ ∂μ ∂μ) =
      (∫ x₀, ∫ x₃, acd x₀ x₃ * ace x₀ x₃ ∂μ ∂μ) +
      (∫ x₀, ∫ x₃, acd x₀ x₃ * a2e x₀ x₃ ∂μ ∂μ) +
      (∫ x₀, ∫ x₃, acd x₀ x₃ * a1e x₀ x₃ ∂μ ∂μ) +
      (∫ x₀, ∫ x₃, a1d x₀ x₃ * ace x₀ x₃ ∂μ ∂μ) +
      (∫ x₀, ∫ x₃, a2d x₀ x₃ * (ace x₀ x₃ + a2e x₀ x₃ + a1e x₀ x₃) ∂μ ∂μ) +
      (∫ x₀, ∫ x₃, a1d x₀ x₃ * a2e x₀ x₃ ∂μ ∂μ) +
      (∫ x₀, ∫ x₃, a1d x₀ x₃ * a1e x₀ x₃ ∂μ ∂μ) := by
    have hpair_int : ∀ {f g : ℝ → ℝ → ℝ},
        ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) K2 →
        ContinuousOn (fun p : ℝ × ℝ => g p.1 p.2) K2 →
        (∫ x₀, ∫ x₃, (f x₀ x₃ + g x₀ x₃) ∂μ ∂μ) =
          (∫ x₀, ∫ x₃, f x₀ x₃ ∂μ ∂μ) + (∫ x₀, ∫ x₃, g x₀ x₃ ∂μ ∂μ) := by
      intro f g hf hg
      have ho1 : Integrable (fun x₀ => ∫ x₃, f x₀ x₃ ∂μ) μ :=
        qLaw_integrable_of_continuousOn hl (qLaw_integral_continuousOn hl isCompact_Icc hf)
      have ho2 : Integrable (fun x₀ => ∫ x₃, g x₀ x₃ ∂μ) μ :=
        qLaw_integrable_of_continuousOn hl (qLaw_integral_continuousOn hl isCompact_Icc hg)
      rw [← integral_add ho1 ho2]
      refine integral_congr_ae ?_
      filter_upwards [qLaw_ae_mem_Icc hl] with x₀ hx₀
      have hm : Continuous (fun x₃ : ℝ => (x₀, x₃)) := continuous_const.prodMk continuous_id
      have hi1 : Integrable (fun x₃ => f x₀ x₃) μ := by
        have hc := hf.comp hm.continuousOn (fun (x₃ : ℝ) (hx₃ : x₃ ∈ I) => ⟨hx₀, hx₃⟩)
        exact qLaw_integrable_of_continuousOn hl hc
      have hi2 : Integrable (fun x₃ => g x₀ x₃) μ := by
        have hc := hg.comp hm.continuousOn (fun (x₃ : ℝ) (hx₃ : x₃ ∈ I) => ⟨hx₀, hx₃⟩)
        exact qLaw_integrable_of_continuousOn hl hc
      exact integral_add hi1 hi2
    have h1 := hacd_c.mul hace_c
    have h2 := hacd_c.mul ha2e_c
    have h3 := hacd_c.mul ha1e_c
    have h4 := ha1d_c.mul hace_c
    have h5 := ha2d_c.mul ((hace_c.add ha2e_c).add ha1e_c)
    have h6 := ha1d_c.mul ha2e_c
    have h7 := ha1d_c.mul ha1e_c
    rw [← hpair_int (f := fun x₀ x₃ => acd x₀ x₃ * ace x₀ x₃) (g := fun x₀ x₃ => acd x₀ x₃ * a2e x₀ x₃) h1 h2,
      ← hpair_int (g := fun x₀ x₃ => acd x₀ x₃ * a1e x₀ x₃) (h1.add h2) h3,
      ← hpair_int (g := fun x₀ x₃ => a1d x₀ x₃ * ace x₀ x₃) ((h1.add h2).add h3) h4,
      ← hpair_int (g := fun x₀ x₃ => a2d x₀ x₃ * (ace x₀ x₃ + a2e x₀ x₃ + a1e x₀ x₃)) (((h1.add h2).add h3).add h4) h5,
      ← hpair_int (g := fun x₀ x₃ => a1d x₀ x₃ * a2e x₀ x₃) ((((h1.add h2).add h3).add h4).add h5) h6,
      ← hpair_int (g := fun x₀ x₃ => a1d x₀ x₃ * a1e x₀ x₃) (((((h1.add h2).add h3).add h4).add h5).add h6) h7]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x₀ =>
      integral_congr_ae (Filter.Eventually.of_forall fun x₃ => ?_))
    dsimp only
    rw [nativeA0Kernel_eq_add_pieces, nativeA0Kernel_eq_add_pieces]; ring
  rw [ha0_expand]
  unfold nativeFourTermForm; ring

/-- Bilinearity of `nativeFourTermForm hl θ` in finite sums of continuous 4-variable functions. -/
theorem nativeFourTermForm_finset_sum_left {lam : ℝ} (hl : 0 < lam) (θ : ℝ)
    {ι : Type*} (s : Finset ι) (F : ι → ℝ → ℝ → ℝ → ℝ → ℝ) (H : ℝ → ℝ → ℝ → ℝ → ℝ)
    (hF : ∀ i ∈ s, ContinuousOn (fun xs : Fin 4 → ℝ => F i (xs 0) (xs 1) (xs 2) (xs 3))
      (Set.pi Set.univ fun _ : Fin 4 => Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)))
    (hH : ContinuousOn (fun xs : Fin 4 → ℝ => H (xs 0) (xs 1) (xs 2) (xs 3))
      (Set.pi Set.univ fun _ : Fin 4 => Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)))
    (hθ : 0 ≤ θ) :
    nativeFourTermForm hl θ (fun x₀ x₁ x₂ x₃ => ∑ i ∈ s, F i x₀ x₁ x₂ x₃) H =
      ∑ i ∈ s, nativeFourTermForm hl θ (F i) H := by
  let μ : Measure ℝ := qLaw hl
  haveI : IsProbabilityMeasure μ := inferInstance
  let I := Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)
  have hR1 : 1 < (1 + chebR lam) / 2 := by linarith [chebR_gt_one hl]
  have hR1lt : (1 + chebR lam) / 2 < chebR lam := by linarith [chebR_gt_one hl]
  obtain ⟨cK4, _⟩ := markovKernelPow_chebRep hl hR1.le hR1lt hθ (nativeQCumulant_chebRep hl 4)
  obtain ⟨cOm, _⟩ := markovKernelPow_chebRep hl hR1.le hR1lt hθ (nativeOmegaRaw_chebRep hl)
  have hK4_c : ContinuousOn (nativeK4Theta hl θ) (Set.pi Set.univ fun _ : Fin 4 => I) :=
    cK4.continuousOn_Icc hl hR1
  have hOm_c : ContinuousOn (nativeOmegaTheta hl θ) (Set.pi Set.univ fun _ : Fin 6 => I) :=
    cOm.continuousOn_Icc hl hR1
  unfold nativeFourTermForm
  simp_rw [← Finset.mul_sum, Finset.sum_add_distrib]
  congr 1; congr 1; congr 1; congr 1
  · -- I_term
    have hc : ∀ i ∈ s, ContinuousOn (fun xs : Fin 4 → ℝ => F i (xs 0) (xs 1) (xs 2) (xs 3) * H (xs 0) (xs 1) (xs 2) (xs 3))
        (Set.pi Set.univ fun _ : Fin 4 => I) := fun i hi => (hF i hi).mul hH
    have hcs : ContinuousOn (fun xs : Fin 4 → ℝ => (∑ i ∈ s, F i (xs 0) (xs 1) (xs 2) (xs 3)) * H (xs 0) (xs 1) (xs 2) (xs 3))
        (Set.pi Set.univ fun _ : Fin 4 => I) := (continuousOn_finset_sum s hF).mul hH
    rw [← pi_integral_fin4_curried hl (f := fun a b c d => (∑ i ∈ s, F i a b c d) * H a b c d) hcs]
    have heq : (fun xs : Fin 4 → ℝ => (∑ i ∈ s, F i (xs 0) (xs 1) (xs 2) (xs 3)) * H (xs 0) (xs 1) (xs 2) (xs 3)) =
        fun xs => ∑ i ∈ s, (F i (xs 0) (xs 1) (xs 2) (xs 3) * H (xs 0) (xs 1) (xs 2) (xs 3)) := by
      funext xs; exact Finset.sum_mul _ _ _
    rw [heq, integral_finset_sum s (fun i hi => qLaw_pi_integrable_of_continuousOn hl (hc i hi))]
    refine Finset.sum_congr rfl fun i hi => pi_integral_fin4_curried hl (f := fun a b c d => F i a b c d * H a b c d) (hc i hi)
  · -- A1_term
    have hc : ∀ i ∈ s, ContinuousOn (fun xs : Fin 5 → ℝ =>
        F i (xs 0) (xs 1) (xs 2) (xs 3) * H (xs 0) (xs 4) (xs 2) (xs 3) * nativeK4Theta hl θ ![xs 0, xs 1, xs 2, xs 4])
        (Set.pi Set.univ fun _ : Fin 5 => I) := fun i hi =>
      ((continuousOn_quad_coord_Icc 0 1 2 3 (hF i hi)).mul (continuousOn_quad_coord_Icc 0 4 2 3 hH)).mul
        (continuousOn_vec4_Icc 0 1 2 4 hK4_c)
    have hcs : ContinuousOn (fun xs : Fin 5 → ℝ =>
        (∑ i ∈ s, F i (xs 0) (xs 1) (xs 2) (xs 3)) * H (xs 0) (xs 4) (xs 2) (xs 3) * nativeK4Theta hl θ ![xs 0, xs 1, xs 2, xs 4])
        (Set.pi Set.univ fun _ : Fin 5 => I) :=
      ((continuousOn_quad_coord_Icc (g := fun a b c d => ∑ i ∈ s, F i a b c d) 0 1 2 3 (continuousOn_finset_sum s hF)).mul
        (continuousOn_quad_coord_Icc 0 4 2 3 hH)).mul (continuousOn_vec4_Icc 0 1 2 4 hK4_c)
    rw [← pi_integral_fin5_curried hl (f := fun a b c d e => (∑ i ∈ s, F i a b c d) * H a e c d * nativeK4Theta hl θ ![a, b, c, e]) hcs]
    have heq : (fun xs : Fin 5 → ℝ =>
        (∑ i ∈ s, F i (xs 0) (xs 1) (xs 2) (xs 3)) * H (xs 0) (xs 4) (xs 2) (xs 3) * nativeK4Theta hl θ ![xs 0, xs 1, xs 2, xs 4]) =
        fun xs => ∑ i ∈ s, (F i (xs 0) (xs 1) (xs 2) (xs 3) * H (xs 0) (xs 4) (xs 2) (xs 3) * nativeK4Theta hl θ ![xs 0, xs 1, xs 2, xs 4]) := by
      funext xs; rw [Finset.sum_mul, Finset.sum_mul]
    rw [heq, integral_finset_sum s (fun i hi => qLaw_pi_integrable_of_continuousOn hl (hc i hi))]
    refine Finset.sum_congr rfl fun i hi =>
      pi_integral_fin5_curried hl (f := fun a b c d e => F i a b c d * H a e c d * nativeK4Theta hl θ ![a, b, c, e]) (hc i hi)
  · -- A2_term
    have hc : ∀ i ∈ s, ContinuousOn (fun xs : Fin 5 → ℝ =>
        F i (xs 0) (xs 1) (xs 2) (xs 3) * H (xs 0) (xs 1) (xs 4) (xs 3) * nativeK4Theta hl θ ![xs 1, xs 2, xs 3, xs 4])
        (Set.pi Set.univ fun _ : Fin 5 => I) := fun i hi =>
      ((continuousOn_quad_coord_Icc 0 1 2 3 (hF i hi)).mul (continuousOn_quad_coord_Icc 0 1 4 3 hH)).mul
        (continuousOn_vec4_Icc 1 2 3 4 hK4_c)
    have hcs : ContinuousOn (fun xs : Fin 5 → ℝ =>
        (∑ i ∈ s, F i (xs 0) (xs 1) (xs 2) (xs 3)) * H (xs 0) (xs 1) (xs 4) (xs 3) * nativeK4Theta hl θ ![xs 1, xs 2, xs 3, xs 4])
        (Set.pi Set.univ fun _ : Fin 5 => I) :=
      ((continuousOn_quad_coord_Icc (g := fun a b c d => ∑ i ∈ s, F i a b c d) 0 1 2 3 (continuousOn_finset_sum s hF)).mul
        (continuousOn_quad_coord_Icc 0 1 4 3 hH)).mul (continuousOn_vec4_Icc 1 2 3 4 hK4_c)
    rw [← pi_integral_fin5_curried hl (f := fun a b c d e => (∑ i ∈ s, F i a b c d) * H a b e d * nativeK4Theta hl θ ![b, c, d, e]) hcs]
    have heq : (fun xs : Fin 5 → ℝ =>
        (∑ i ∈ s, F i (xs 0) (xs 1) (xs 2) (xs 3)) * H (xs 0) (xs 1) (xs 4) (xs 3) * nativeK4Theta hl θ ![xs 1, xs 2, xs 3, xs 4]) =
        fun xs => ∑ i ∈ s, (F i (xs 0) (xs 1) (xs 2) (xs 3) * H (xs 0) (xs 1) (xs 4) (xs 3) * nativeK4Theta hl θ ![xs 1, xs 2, xs 3, xs 4]) := by
      funext xs; rw [Finset.sum_mul, Finset.sum_mul]
    rw [heq, integral_finset_sum s (fun i hi => qLaw_pi_integrable_of_continuousOn hl (hc i hi))]
    refine Finset.sum_congr rfl fun i hi =>
      pi_integral_fin5_curried hl (f := fun a b c d e => F i a b c d * H a b e d * nativeK4Theta hl θ ![b, c, d, e]) (hc i hi)
  · -- B_term
    have hOm_c' : ContinuousOn (fun xs : Fin 6 → ℝ => nativeOmegaTheta hl θ ![xs 0, xs 1, xs 2, xs 3, xs 4, xs 5])
        (Set.pi Set.univ fun _ : Fin 6 => I) :=
      hOm_c.congr fun xs _ => congrArg (nativeOmegaTheta hl θ) (by funext i; fin_cases i <;> rfl)
    have hc : ∀ i ∈ s, ContinuousOn (fun xs : Fin 6 → ℝ =>
        F i (xs 0) (xs 1) (xs 2) (xs 3) * H (xs 0) (xs 4) (xs 5) (xs 3) * nativeOmegaTheta hl θ ![xs 0, xs 1, xs 2, xs 3, xs 4, xs 5])
        (Set.pi Set.univ fun _ : Fin 6 => I) := fun i hi =>
      ((continuousOn_quad_coord_Icc 0 1 2 3 (hF i hi)).mul (continuousOn_quad_coord_Icc 0 4 5 3 hH)).mul hOm_c'
    have hcs : ContinuousOn (fun xs : Fin 6 → ℝ =>
        (∑ i ∈ s, F i (xs 0) (xs 1) (xs 2) (xs 3)) * H (xs 0) (xs 4) (xs 5) (xs 3) * nativeOmegaTheta hl θ ![xs 0, xs 1, xs 2, xs 3, xs 4, xs 5])
        (Set.pi Set.univ fun _ : Fin 6 => I) :=
      ((continuousOn_quad_coord_Icc (g := fun a b c d => ∑ i ∈ s, F i a b c d) 0 1 2 3 (continuousOn_finset_sum s hF)).mul
        (continuousOn_quad_coord_Icc 0 4 5 3 hH)).mul hOm_c'
    rw [← pi_integral_fin6_curried hl (f := fun a b c d e f' =>
        (∑ i ∈ s, F i a b c d) * H a e f' d * nativeOmegaTheta hl θ ![a, b, c, d, e, f']) hcs]
    have heq : (fun xs : Fin 6 → ℝ =>
        (∑ i ∈ s, F i (xs 0) (xs 1) (xs 2) (xs 3)) * H (xs 0) (xs 4) (xs 5) (xs 3) * nativeOmegaTheta hl θ ![xs 0, xs 1, xs 2, xs 3, xs 4, xs 5]) =
        fun xs => ∑ i ∈ s, (F i (xs 0) (xs 1) (xs 2) (xs 3) * H (xs 0) (xs 4) (xs 5) (xs 3) * nativeOmegaTheta hl θ ![xs 0, xs 1, xs 2, xs 3, xs 4, xs 5]) := by
      funext xs; rw [Finset.sum_mul, Finset.sum_mul]
    rw [heq, integral_finset_sum s (fun i hi => qLaw_pi_integrable_of_continuousOn hl (hc i hi))]
    refine Finset.sum_congr rfl fun i hi =>
      pi_integral_fin6_curried hl (f := fun a b c d e f' =>
        F i a b c d * H a e f' d * nativeOmegaTheta hl θ ![a, b, c, d, e, f']) (hc i hi)

theorem nativeFourTermForm_finset_sum_right {lam : ℝ} (hl : 0 < lam) (θ : ℝ)
    {ι : Type*} (s : Finset ι) (F : ℝ → ℝ → ℝ → ℝ → ℝ) (H : ι → ℝ → ℝ → ℝ → ℝ → ℝ)
    (hF : ContinuousOn (fun xs : Fin 4 → ℝ => F (xs 0) (xs 1) (xs 2) (xs 3))
      (Set.pi Set.univ fun _ : Fin 4 => Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)))
    (hH : ∀ i ∈ s, ContinuousOn (fun xs : Fin 4 → ℝ => H i (xs 0) (xs 1) (xs 2) (xs 3))
      (Set.pi Set.univ fun _ : Fin 4 => Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)))
    (hθ : 0 ≤ θ) :
    nativeFourTermForm hl θ F (fun x₀ x₁ x₂ x₃ => ∑ i ∈ s, H i x₀ x₁ x₂ x₃) =
      ∑ i ∈ s, nativeFourTermForm hl θ F (H i) := by
  let μ : Measure ℝ := qLaw hl
  haveI : IsProbabilityMeasure μ := inferInstance
  let I := Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)
  have hR1 : 1 < (1 + chebR lam) / 2 := by linarith [chebR_gt_one hl]
  have hR1lt : (1 + chebR lam) / 2 < chebR lam := by linarith [chebR_gt_one hl]
  obtain ⟨cK4, _⟩ := markovKernelPow_chebRep hl hR1.le hR1lt hθ (nativeQCumulant_chebRep hl 4)
  obtain ⟨cOm, _⟩ := markovKernelPow_chebRep hl hR1.le hR1lt hθ (nativeOmegaRaw_chebRep hl)
  have hK4_c : ContinuousOn (nativeK4Theta hl θ) (Set.pi Set.univ fun _ : Fin 4 => I) :=
    cK4.continuousOn_Icc hl hR1
  have hOm_c : ContinuousOn (nativeOmegaTheta hl θ) (Set.pi Set.univ fun _ : Fin 6 => I) :=
    cOm.continuousOn_Icc hl hR1
  unfold nativeFourTermForm
  simp_rw [← Finset.mul_sum, Finset.sum_add_distrib]
  congr 1; congr 1; congr 1; congr 1
  · have hc : ∀ i ∈ s, ContinuousOn (fun xs : Fin 4 → ℝ => F (xs 0) (xs 1) (xs 2) (xs 3) * H i (xs 0) (xs 1) (xs 2) (xs 3))
        (Set.pi Set.univ fun _ : Fin 4 => I) := fun i hi => hF.mul (hH i hi)
    have hcs : ContinuousOn (fun xs : Fin 4 → ℝ => F (xs 0) (xs 1) (xs 2) (xs 3) * ∑ i ∈ s, H i (xs 0) (xs 1) (xs 2) (xs 3))
        (Set.pi Set.univ fun _ : Fin 4 => I) := hF.mul (continuousOn_finset_sum s hH)
    rw [← pi_integral_fin4_curried hl (f := fun a b c d => F a b c d * ∑ i ∈ s, H i a b c d) hcs]
    have heq : (fun xs : Fin 4 → ℝ => F (xs 0) (xs 1) (xs 2) (xs 3) * ∑ i ∈ s, H i (xs 0) (xs 1) (xs 2) (xs 3)) =
        fun xs => ∑ i ∈ s, (F (xs 0) (xs 1) (xs 2) (xs 3) * H i (xs 0) (xs 1) (xs 2) (xs 3)) := by
      funext xs; exact Finset.mul_sum _ _ _
    rw [heq, integral_finset_sum s (fun i hi => qLaw_pi_integrable_of_continuousOn hl (hc i hi))]
    refine Finset.sum_congr rfl fun i hi => pi_integral_fin4_curried hl (f := fun a b c d => F a b c d * H i a b c d) (hc i hi)
  · have hc : ∀ i ∈ s, ContinuousOn (fun xs : Fin 5 → ℝ =>
        F (xs 0) (xs 1) (xs 2) (xs 3) * H i (xs 0) (xs 4) (xs 2) (xs 3) * nativeK4Theta hl θ ![xs 0, xs 1, xs 2, xs 4])
        (Set.pi Set.univ fun _ : Fin 5 => I) := fun i hi =>
      ((continuousOn_quad_coord_Icc 0 1 2 3 hF).mul (continuousOn_quad_coord_Icc 0 4 2 3 (hH i hi))).mul
        (continuousOn_vec4_Icc 0 1 2 4 hK4_c)
    have hcs : ContinuousOn (fun xs : Fin 5 → ℝ =>
        F (xs 0) (xs 1) (xs 2) (xs 3) * (∑ i ∈ s, H i (xs 0) (xs 4) (xs 2) (xs 3)) * nativeK4Theta hl θ ![xs 0, xs 1, xs 2, xs 4])
        (Set.pi Set.univ fun _ : Fin 5 => I) :=
      ((continuousOn_quad_coord_Icc 0 1 2 3 hF).mul
        (continuousOn_quad_coord_Icc (g := fun a b c d => ∑ i ∈ s, H i a b c d) 0 4 2 3 (continuousOn_finset_sum s hH))).mul
        (continuousOn_vec4_Icc 0 1 2 4 hK4_c)
    rw [← pi_integral_fin5_curried hl (f := fun a b c d e => F a b c d * (∑ i ∈ s, H i a e c d) * nativeK4Theta hl θ ![a, b, c, e]) hcs]
    have heq : (fun xs : Fin 5 → ℝ =>
        F (xs 0) (xs 1) (xs 2) (xs 3) * (∑ i ∈ s, H i (xs 0) (xs 4) (xs 2) (xs 3)) * nativeK4Theta hl θ ![xs 0, xs 1, xs 2, xs 4]) =
        fun xs => ∑ i ∈ s, (F (xs 0) (xs 1) (xs 2) (xs 3) * H i (xs 0) (xs 4) (xs 2) (xs 3) * nativeK4Theta hl θ ![xs 0, xs 1, xs 2, xs 4]) := by
      funext xs; rw [Finset.mul_sum, Finset.sum_mul]
    rw [heq, integral_finset_sum s (fun i hi => qLaw_pi_integrable_of_continuousOn hl (hc i hi))]
    refine Finset.sum_congr rfl fun i hi =>
      pi_integral_fin5_curried hl (f := fun a b c d e => F a b c d * H i a e c d * nativeK4Theta hl θ ![a, b, c, e]) (hc i hi)
  · have hc : ∀ i ∈ s, ContinuousOn (fun xs : Fin 5 → ℝ =>
        F (xs 0) (xs 1) (xs 2) (xs 3) * H i (xs 0) (xs 1) (xs 4) (xs 3) * nativeK4Theta hl θ ![xs 1, xs 2, xs 3, xs 4])
        (Set.pi Set.univ fun _ : Fin 5 => I) := fun i hi =>
      ((continuousOn_quad_coord_Icc 0 1 2 3 hF).mul (continuousOn_quad_coord_Icc 0 1 4 3 (hH i hi))).mul
        (continuousOn_vec4_Icc 1 2 3 4 hK4_c)
    have hcs : ContinuousOn (fun xs : Fin 5 → ℝ =>
        F (xs 0) (xs 1) (xs 2) (xs 3) * (∑ i ∈ s, H i (xs 0) (xs 1) (xs 4) (xs 3)) * nativeK4Theta hl θ ![xs 1, xs 2, xs 3, xs 4])
        (Set.pi Set.univ fun _ : Fin 5 => I) :=
      ((continuousOn_quad_coord_Icc 0 1 2 3 hF).mul
        (continuousOn_quad_coord_Icc (g := fun a b c d => ∑ i ∈ s, H i a b c d) 0 1 4 3 (continuousOn_finset_sum s hH))).mul
        (continuousOn_vec4_Icc 1 2 3 4 hK4_c)
    rw [← pi_integral_fin5_curried hl (f := fun a b c d e => F a b c d * (∑ i ∈ s, H i a b e d) * nativeK4Theta hl θ ![b, c, d, e]) hcs]
    have heq : (fun xs : Fin 5 → ℝ =>
        F (xs 0) (xs 1) (xs 2) (xs 3) * (∑ i ∈ s, H i (xs 0) (xs 1) (xs 4) (xs 3)) * nativeK4Theta hl θ ![xs 1, xs 2, xs 3, xs 4]) =
        fun xs => ∑ i ∈ s, (F (xs 0) (xs 1) (xs 2) (xs 3) * H i (xs 0) (xs 1) (xs 4) (xs 3) * nativeK4Theta hl θ ![xs 1, xs 2, xs 3, xs 4]) := by
      funext xs; rw [Finset.mul_sum, Finset.sum_mul]
    rw [heq, integral_finset_sum s (fun i hi => qLaw_pi_integrable_of_continuousOn hl (hc i hi))]
    refine Finset.sum_congr rfl fun i hi =>
      pi_integral_fin5_curried hl (f := fun a b c d e => F a b c d * H i a b e d * nativeK4Theta hl θ ![b, c, d, e]) (hc i hi)
  · have hOm_c' : ContinuousOn (fun xs : Fin 6 → ℝ => nativeOmegaTheta hl θ ![xs 0, xs 1, xs 2, xs 3, xs 4, xs 5])
        (Set.pi Set.univ fun _ : Fin 6 => I) :=
      hOm_c.congr fun xs _ => congrArg (nativeOmegaTheta hl θ) (by funext i; fin_cases i <;> rfl)
    have hc : ∀ i ∈ s, ContinuousOn (fun xs : Fin 6 → ℝ =>
        F (xs 0) (xs 1) (xs 2) (xs 3) * H i (xs 0) (xs 4) (xs 5) (xs 3) * nativeOmegaTheta hl θ ![xs 0, xs 1, xs 2, xs 3, xs 4, xs 5])
        (Set.pi Set.univ fun _ : Fin 6 => I) := fun i hi =>
      ((continuousOn_quad_coord_Icc 0 1 2 3 hF).mul (continuousOn_quad_coord_Icc 0 4 5 3 (hH i hi))).mul hOm_c'
    have hcs : ContinuousOn (fun xs : Fin 6 → ℝ =>
        F (xs 0) (xs 1) (xs 2) (xs 3) * (∑ i ∈ s, H i (xs 0) (xs 4) (xs 5) (xs 3)) * nativeOmegaTheta hl θ ![xs 0, xs 1, xs 2, xs 3, xs 4, xs 5])
        (Set.pi Set.univ fun _ : Fin 6 => I) :=
      ((continuousOn_quad_coord_Icc 0 1 2 3 hF).mul
        (continuousOn_quad_coord_Icc (g := fun a b c d => ∑ i ∈ s, H i a b c d) 0 4 5 3 (continuousOn_finset_sum s hH))).mul hOm_c'
    rw [← pi_integral_fin6_curried hl (f := fun a b c d e f' =>
        F a b c d * (∑ i ∈ s, H i a e f' d) * nativeOmegaTheta hl θ ![a, b, c, d, e, f']) hcs]
    have heq : (fun xs : Fin 6 → ℝ =>
        F (xs 0) (xs 1) (xs 2) (xs 3) * (∑ i ∈ s, H i (xs 0) (xs 4) (xs 5) (xs 3)) * nativeOmegaTheta hl θ ![xs 0, xs 1, xs 2, xs 3, xs 4, xs 5]) =
        fun xs => ∑ i ∈ s, (F (xs 0) (xs 1) (xs 2) (xs 3) * H i (xs 0) (xs 4) (xs 5) (xs 3) * nativeOmegaTheta hl θ ![xs 0, xs 1, xs 2, xs 3, xs 4, xs 5]) := by
      funext xs; rw [Finset.mul_sum, Finset.sum_mul]
    rw [heq, integral_finset_sum s (fun i hi => qLaw_pi_integrable_of_continuousOn hl (hc i hi))]
    refine Finset.sum_congr rfl fun i hi =>
      pi_integral_fin6_curried hl (f := fun a b c d e f' =>
        F a b c d * H i a e f' d * nativeOmegaTheta hl θ ![a, b, c, d, e, f']) (hc i hi)

theorem nativeFourTermForm_smul_left {lam : ℝ} (hl : 0 < lam) (θ c : ℝ)
    (F H : ℝ → ℝ → ℝ → ℝ → ℝ) :
    nativeFourTermForm hl θ (fun x₀ x₁ x₂ x₃ => c * F x₀ x₁ x₂ x₃) H =
      c * nativeFourTermForm hl θ F H := by
  unfold nativeFourTermForm
  have h4 : ∀ g : ℝ → ℝ → ℝ → ℝ → ℝ,
      (∫ x₀, ∫ x₁, ∫ x₂, ∫ x₃, c * g x₀ x₁ x₂ x₃ ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ)
        ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ)) =
      c * ∫ x₀, ∫ x₁, ∫ x₂, ∫ x₃, g x₀ x₁ x₂ x₃ ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ)
        ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ) := fun g => by
    simp_rw [integral_const_mul]
  have h5 : ∀ g : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ,
      (∫ x₀, ∫ x₁, ∫ x₂, ∫ x₃, ∫ x₄, c * g x₀ x₁ x₂ x₃ x₄ ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ)
        ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ)) =
      c * ∫ x₀, ∫ x₁, ∫ x₂, ∫ x₃, ∫ x₄, g x₀ x₁ x₂ x₃ x₄ ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ)
        ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ) := fun g => by
    simp_rw [integral_const_mul]
  have h6 : ∀ g : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ,
      (∫ x₀, ∫ x₁, ∫ x₂, ∫ x₃, ∫ x₄, ∫ x₅, c * g x₀ x₁ x₂ x₃ x₄ x₅ ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ)
        ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ)) =
      c * ∫ x₀, ∫ x₁, ∫ x₂, ∫ x₃, ∫ x₄, ∫ x₅, g x₀ x₁ x₂ x₃ x₄ x₅ ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ)
        ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ) := fun g => by
    simp_rw [integral_const_mul]
  simp_rw [mul_assoc]
  rw [h4, h5, h5, h6]; ring

theorem nativeFourTermForm_smul_right {lam : ℝ} (hl : 0 < lam) (θ c : ℝ)
    (F H : ℝ → ℝ → ℝ → ℝ → ℝ) :
    nativeFourTermForm hl θ F (fun x₀ x₁ x₂ x₃ => c * H x₀ x₁ x₂ x₃) =
      c * nativeFourTermForm hl θ F H := by
  have heq1 : ∀ x₀ x₁ x₂ x₃, F x₀ x₁ x₂ x₃ * (c * H x₀ x₁ x₂ x₃) = c * (F x₀ x₁ x₂ x₃ * H x₀ x₁ x₂ x₃) :=
    fun _ _ _ _ => by ring
  have heq2 : ∀ x₀ x₁ x₂ x₃ y₁,
      F x₀ x₁ x₂ x₃ * (c * H x₀ y₁ x₂ x₃) * nativeK4Theta hl θ ![x₀, x₁, x₂, y₁] =
      c * (F x₀ x₁ x₂ x₃ * H x₀ y₁ x₂ x₃ * nativeK4Theta hl θ ![x₀, x₁, x₂, y₁]) :=
    fun _ _ _ _ _ => by ring
  have heq3 : ∀ x₀ x₁ x₂ x₃ y₂,
      F x₀ x₁ x₂ x₃ * (c * H x₀ x₁ y₂ x₃) * nativeK4Theta hl θ ![x₁, x₂, x₃, y₂] =
      c * (F x₀ x₁ x₂ x₃ * H x₀ x₁ y₂ x₃ * nativeK4Theta hl θ ![x₁, x₂, x₃, y₂]) :=
    fun _ _ _ _ _ => by ring
  have heq4 : ∀ x₀ x₁ x₂ x₃ y₁ y₂,
      F x₀ x₁ x₂ x₃ * (c * H x₀ y₁ y₂ x₃) * nativeOmegaTheta hl θ ![x₀, x₁, x₂, x₃, y₁, y₂] =
      c * (F x₀ x₁ x₂ x₃ * H x₀ y₁ y₂ x₃ * nativeOmegaTheta hl θ ![x₀, x₁, x₂, x₃, y₁, y₂]) :=
    fun _ _ _ _ _ _ => by ring
  unfold nativeFourTermForm
  simp_rw [heq1, heq2, heq3, heq4, integral_const_mul]; ring

/-- Linearity of `nativeA0Kernel hl` in finite sums of continuous 4-variable functions. -/
theorem nativeA0Kernel_finset_sum {lam : ℝ} (hl : 0 < lam)
    {ι : Type*} (s : Finset ι) (F : ι → ℝ → ℝ → ℝ → ℝ → ℝ)
    (hF : ∀ i ∈ s, ContinuousOn (fun xs : Fin 4 → ℝ => F i (xs 0) (xs 1) (xs 2) (xs 3))
      (Set.pi Set.univ fun _ : Fin 4 => Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)))
    {x₀ x₃ : ℝ} (hx₀ : x₀ ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam))
    (hx₃ : x₃ ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) :
    nativeA0Kernel hl (fun a b c d => ∑ i ∈ s, F i a b c d) x₀ x₃ =
      ∑ i ∈ s, nativeA0Kernel hl (F i) x₀ x₃ := by
  let μ : Measure ℝ := qLaw hl
  haveI : IsProbabilityMeasure μ := inferInstance
  let I := Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)
  let K2 := I ×ˢ I
  unfold nativeA0Kernel
  simp_rw [Finset.sum_add_distrib]
  congr 1; congr 1
  · have hiu : ∀ i ∈ s, Integrable (fun u => F i x₀ u x₀ x₃) μ := fun i hi => by
      have hm : Continuous (fun u : ℝ => (![x₀, u, x₀, x₃] : Fin 4 → ℝ)) :=
        continuous_pi fun j => by fin_cases j; exact continuous_const; exact continuous_id; exact continuous_const; exact continuous_const
      have hc := (hF i hi).comp hm.continuousOn
        (fun (u : ℝ) (hu : u ∈ I) (j : Fin 4) _ => by fin_cases j; exact hx₀; exact hu; exact hx₀; exact hx₃)
      exact qLaw_integrable_of_continuousOn hl hc
    exact integral_finset_sum s hiu
  · have hiv : ∀ i ∈ s, Integrable (fun v => F i x₀ x₃ v x₃) μ := fun i hi => by
      have hm : Continuous (fun v : ℝ => (![x₀, x₃, v, x₃] : Fin 4 → ℝ)) :=
        continuous_pi fun j => by fin_cases j; exact continuous_const; exact continuous_const; exact continuous_id; exact continuous_const
      have hc := (hF i hi).comp hm.continuousOn
        (fun (v : ℝ) (hv : v ∈ I) (j : Fin 4) _ => by fin_cases j; exact hx₀; exact hx₃; exact hv; exact hx₃)
      exact qLaw_integrable_of_continuousOn hl hc
    exact integral_finset_sum s hiv
  · have hQ_c := (nativeQCumulant_chebRep hl 4).continuousOn_Icc hl (chebR_gt_one hl)
    have hmap : Continuous (fun p : ℝ × ℝ => (![x₀, p.1, p.2, x₃] : Fin 4 → ℝ)) :=
      continuous_pi fun j => by fin_cases j; exact continuous_const; exact continuous_fst; exact continuous_snd; exact continuous_const
    have hmaps : Set.MapsTo (fun p : ℝ × ℝ => (![x₀, p.1, p.2, x₃] : Fin 4 → ℝ)) K2
        (Set.pi Set.univ fun _ : Fin 4 => I) := fun p hp j _ => by
      fin_cases j; exact hx₀; exact hp.1; exact hp.2; exact hx₃
    have hQ2 : ContinuousOn (fun p : ℝ × ℝ => nativeQCumulantDensity hl ![x₀, p.1, p.2, x₃]) K2 := by
      have hc := hQ_c.comp hmap.continuousOn hmaps; exact hc
    have hc2 : ∀ i ∈ s, ContinuousOn (fun p : ℝ × ℝ => F i x₀ p.1 p.2 x₃ * nativeQCumulantDensity hl ![x₀, p.1, p.2, x₃]) K2 :=
      fun i hi => by
        have hc := (hF i hi).comp hmap.continuousOn hmaps
        exact hc.mul hQ2
    rw [← integral_finset_sum s (fun i hi => qLaw_integrable_of_continuousOn hl (qLaw_integral_continuousOn hl isCompact_Icc (hc2 i hi)))]
    refine integral_congr_ae ?_
    filter_upwards [qLaw_ae_mem_Icc hl] with u hu
    have hmu : Continuous (fun v : ℝ => (u, v)) := continuous_const.prodMk continuous_id
    have hiv2 : ∀ i ∈ s, Integrable (fun v => F i x₀ u v x₃ * nativeQCumulantDensity hl ![x₀, u, v, x₃]) μ := fun i hi => by
      have hc := (hc2 i hi).comp hmu.continuousOn (fun (v : ℝ) (hv : v ∈ I) => ⟨hu, hv⟩)
      exact qLaw_integrable_of_continuousOn hl hc
    rw [← integral_finset_sum s hiv2]
    exact integral_congr_ae (Filter.Eventually.of_forall fun v => by dsimp only; rw [Finset.sum_mul])

theorem nativeA0Kernel_smul {lam : ℝ} (hl : 0 < lam) (c : ℝ)
    (F : ℝ → ℝ → ℝ → ℝ → ℝ) (x₀ x₃ : ℝ) :
    nativeA0Kernel hl (fun a b c' d => c * F a b c' d) x₀ x₃ =
      c * nativeA0Kernel hl F x₀ x₃ := by
  unfold nativeA0Kernel
  simp_rw [mul_assoc, integral_const_mul]; ring

/-- **Exact 12-cactus cancellation theorem at `θ = 0`:**
`16 * ‖cubicWordNat q ψ - proj1B q ψ‖₂² = nativeFourTermForm hl 0 (dressedCubicKernel lam ψ) (dressedCubicKernel lam ψ)`. -/
theorem projected_cubic_eq_nativeFourTermForm_zero {lam : ℝ} (hl : 0 < lam) (ψ : CubicProfile) :
    16 * synchronizedTrace (nativeQ (canonicalHeatQ lam))
        (star (cubicWordNat (canonicalHeatQ lam) ψ - proj1B (canonicalHeatQ lam) ψ) *
          (cubicWordNat (canonicalHeatQ lam) ψ - proj1B (canonicalHeatQ lam) ψ)) =
      nativeFourTermForm hl 0 (dressedCubicKernel lam ψ) (dressedCubicKernel lam ψ) := by
  let q := canonicalHeatQ lam
  let μ : Measure ℝ := qLaw hl
  haveI : IsProbabilityMeasure μ := inferInstance
  let I := Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)
  let K2 := I ×ˢ I
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hq1 : q ≤ 1 := (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hl)).le
  -- Step 1: Pythagorean identity `‖W - P‖₂² = ‖W‖₂² - ‖P‖₂²` from `proj1B_inOneBSubspace`.
  have hpyth : synchronizedTrace (nativeQ q)
      (star (cubicWordNat q ψ - proj1B q ψ) * (cubicWordNat q ψ - proj1B q ψ)) =
      synchronizedTrace (nativeQ q) (star (cubicWordNat q ψ) * cubicWordNat q ψ) -
      synchronizedTrace (nativeQ q) (star (proj1B q ψ) * proj1B q ψ) := by
    have horth1 : synchronizedTrace (nativeQ q) (star (proj1B q ψ) * (cubicWordNat q ψ - proj1B q ψ)) = 0 :=
      proj1B_inOneBSubspace q ψ q hq0 hq1 ψ
    have horth2 : synchronizedTrace (nativeQ q) (star (cubicWordNat q ψ - proj1B q ψ) * proj1B q ψ) = 0 := by
      have hst : star (star (cubicWordNat q ψ - proj1B q ψ) * proj1B q ψ) =
          star (proj1B q ψ) * (cubicWordNat q ψ - proj1B q ψ) := by
        simp [StarMul.star_mul]
      rw [← synchronized_trace_star (nativeQ q) (nativeQ_mem_Icc hq0 hq1) (nativeQ_symm q), hst, horth1]
    have hsplit : star (cubicWordNat q ψ) * cubicWordNat q ψ =
        star (cubicWordNat q ψ - proj1B q ψ) * (cubicWordNat q ψ - proj1B q ψ) +
        star (cubicWordNat q ψ - proj1B q ψ) * proj1B q ψ +
        star (proj1B q ψ) * (cubicWordNat q ψ - proj1B q ψ) +
        star (proj1B q ψ) * proj1B q ψ := by
      simp only [star_sub, sub_mul, mul_sub]; abel
    have htr := congrArg (synchronizedTrace (nativeQ q)) hsplit
    simp only [map_add, horth1, horth2, add_zero] at htr
    linarith
  -- Step 2: Expand `‖cubicWordNat q ψ‖₂²` via `synchronizedTrace_cubicBasis_inner`.
  have hW_norm : synchronizedTrace (nativeQ q) (star (cubicWordNat q ψ) * cubicWordNat q ψ) =
      (1 / 16 : ℝ) * nativeFourTermForm hl 0 (dressedCubicKernel lam ψ) (dressedCubicKernel lam ψ) +
      ∫ x₀, ∫ x₃, (nativeA0Kernel hl (dressedCubicKernel lam ψ) x₀ x₃) ^ 2 ∂μ ∂μ := by
    have hexpand : synchronizedTrace (nativeQ q) (star (cubicWordNat q ψ) * cubicWordNat q ψ) =
        ∑ d ∈ ψ.support, ∑ e ∈ ψ.support,
          (ψ d * ψ e) * synchronizedTrace (nativeQ q)
            (star (cubicBasisWord (c := 2) 1 1 1 q d) * cubicBasisWord (c := 2) 1 1 1 q e) := by
      unfold cubicWordNat Finsupp.sum
      rw [star_sum, Finset.sum_mul, map_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [star_smul_sync, smul_mul_assoc, mul_smul_comm, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring
    rw [hexpand]
    dsimp only [q]
    simp_rw [synchronizedTrace_cubicBasis_inner hl, mul_add, Finset.sum_add_distrib]
    congr 1
    · -- First sum = `(1 / 16) * nativeFourTermForm hl 0 F_ψ F_ψ`
      have hF_eq : dressedCubicKernel lam ψ =
          fun x₀ x₁ x₂ x₃ => ∑ d ∈ ψ.support, ψ d * cubicBasisDressed lam d x₀ x₁ x₂ x₃ := by
        funext x₀ x₁ x₂ x₃
        unfold dressedCubicKernel evalCubicProfile Finsupp.sum cubicBasisDressed
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => by ring
      rw [hF_eq, nativeFourTermForm_finset_sum_left hl 0 ψ.support
        (fun d x₀ x₁ x₂ x₃ => ψ d * cubicBasisDressed lam d x₀ x₁ x₂ x₃) _
        (fun d _ => continuousOn_const.mul (cubicBasisDressed_continuousOn hl d))
        (continuousOn_finset_sum _ fun e _ => continuousOn_const.mul (cubicBasisDressed_continuousOn hl e))
        le_rfl, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [nativeFourTermForm_finset_sum_right hl 0 ψ.support _
        (fun e x₀ x₁ x₂ x₃ => ψ e * cubicBasisDressed lam e x₀ x₁ x₂ x₃)
        (continuousOn_const.mul (cubicBasisDressed_continuousOn hl d))
        (fun e _ => continuousOn_const.mul (cubicBasisDressed_continuousOn hl e))
        le_rfl, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [nativeFourTermForm_smul_left hl, nativeFourTermForm_smul_right hl]; ring
    · -- Second sum = `∫∫ (a0 F_ψ)² dμ²`
      have ha_c : ∀ d : Fin 4 → ℕ, ContinuousOn (fun p : ℝ × ℝ => nativeA0Kernel hl (cubicBasisDressed lam d) p.1 p.2) K2 :=
        fun d => nativeA0Kernel_continuousOn hl (cubicBasisDressed_continuousOn hl d)
      have hprod_sum : (∑ d ∈ ψ.support, ∑ e ∈ ψ.support,
            (ψ d * ψ e) * ∫ x₀, ∫ x₃, nativeA0Kernel hl (cubicBasisDressed lam d) x₀ x₃ *
              nativeA0Kernel hl (cubicBasisDressed lam e) x₀ x₃ ∂μ ∂μ) =
          ∫ x₀, ∫ x₃, (∑ d ∈ ψ.support, ψ d * nativeA0Kernel hl (cubicBasisDressed lam d) x₀ x₃) ^ 2 ∂μ ∂μ := by
        have hstep1 : ∀ d : Fin 4 → ℕ, ∀ e : Fin 4 → ℕ,
            (ψ d * ψ e) * (∫ x₀, ∫ x₃, nativeA0Kernel hl (cubicBasisDressed lam d) x₀ x₃ *
              nativeA0Kernel hl (cubicBasisDressed lam e) x₀ x₃ ∂μ ∂μ) =
            ∫ x₀, ∫ x₃, (ψ d * nativeA0Kernel hl (cubicBasisDressed lam d) x₀ x₃) *
              (ψ e * nativeA0Kernel hl (cubicBasisDressed lam e) x₀ x₃) ∂μ ∂μ := fun d e => by
          rw [← integral_const_mul]; refine integral_congr_ae (Filter.Eventually.of_forall fun x₀ => ?_)
          dsimp only; rw [← integral_const_mul]
          exact integral_congr_ae (Filter.Eventually.of_forall fun x₃ => by ring)
        simp_rw [hstep1]
        have hc_de : ∀ d e : Fin 4 → ℕ, ContinuousOn (fun p : ℝ × ℝ =>
            (ψ d * nativeA0Kernel hl (cubicBasisDressed lam d) p.1 p.2) *
              (ψ e * nativeA0Kernel hl (cubicBasisDressed lam e) p.1 p.2)) K2 :=
          fun d e => (continuousOn_const.mul (ha_c d)).mul (continuousOn_const.mul (ha_c e))
        have ho_de : ∀ d e : Fin 4 → ℕ, Integrable (fun x₀ => ∫ x₃,
            (ψ d * nativeA0Kernel hl (cubicBasisDressed lam d) x₀ x₃) *
              (ψ e * nativeA0Kernel hl (cubicBasisDressed lam e) x₀ x₃) ∂μ) μ :=
          fun d e => qLaw_integrable_of_continuousOn hl (qLaw_integral_continuousOn hl isCompact_Icc (hc_de d e))
        have hinner_d : ∀ d : Fin 4 → ℕ,
            (∑ e ∈ ψ.support, ∫ x₀, ∫ x₃,
              (ψ d * nativeA0Kernel hl (cubicBasisDressed lam d) x₀ x₃) *
                (ψ e * nativeA0Kernel hl (cubicBasisDressed lam e) x₀ x₃) ∂μ ∂μ) =
            ∫ x₀, ∫ x₃, (ψ d * nativeA0Kernel hl (cubicBasisDressed lam d) x₀ x₃) *
              (∑ e ∈ ψ.support, ψ e * nativeA0Kernel hl (cubicBasisDressed lam e) x₀ x₃) ∂μ ∂μ := fun d => by
          rw [← integral_finset_sum ψ.support (fun e _ => ho_de d e)]
          refine integral_congr_ae ?_
          filter_upwards [qLaw_ae_mem_Icc hl] with x₀ hx₀
          have hm : Continuous (fun x₃ : ℝ => (x₀, x₃)) := continuous_const.prodMk continuous_id
          have hi : ∀ e : Fin 4 → ℕ, Integrable (fun x₃ =>
              (ψ d * nativeA0Kernel hl (cubicBasisDressed lam d) x₀ x₃) *
                (ψ e * nativeA0Kernel hl (cubicBasisDressed lam e) x₀ x₃)) μ := fun e => by
            have hc := (hc_de d e).comp hm.continuousOn (fun (x₃ : ℝ) (hx₃ : x₃ ∈ I) => ⟨hx₀, hx₃⟩)
            exact qLaw_integrable_of_continuousOn hl hc
          rw [← integral_finset_sum ψ.support (fun e _ => hi e)]
          exact integral_congr_ae (Filter.Eventually.of_forall fun x₃ => by dsimp only; rw [Finset.mul_sum])
        simp_rw [hinner_d]
        have hc_d : ∀ d : Fin 4 → ℕ, ContinuousOn (fun p : ℝ × ℝ =>
            (ψ d * nativeA0Kernel hl (cubicBasisDressed lam d) p.1 p.2) *
              (∑ e ∈ ψ.support, ψ e * nativeA0Kernel hl (cubicBasisDressed lam e) p.1 p.2)) K2 :=
          fun d => (continuousOn_const.mul (ha_c d)).mul
            (continuousOn_finset_sum _ fun e _ => continuousOn_const.mul (ha_c e))
        rw [← integral_finset_sum ψ.support (fun d _ =>
          qLaw_integrable_of_continuousOn hl (qLaw_integral_continuousOn hl isCompact_Icc (hc_d d)))]
        refine integral_congr_ae ?_
        filter_upwards [qLaw_ae_mem_Icc hl] with x₀ hx₀
        have hm : Continuous (fun x₃ : ℝ => (x₀, x₃)) := continuous_const.prodMk continuous_id
        have hi : ∀ d : Fin 4 → ℕ, Integrable (fun x₃ =>
            (ψ d * nativeA0Kernel hl (cubicBasisDressed lam d) x₀ x₃) *
              (∑ e ∈ ψ.support, ψ e * nativeA0Kernel hl (cubicBasisDressed lam e) x₀ x₃)) μ := fun d => by
          have hc := (hc_d d).comp hm.continuousOn (fun (x₃ : ℝ) (hx₃ : x₃ ∈ I) => ⟨hx₀, hx₃⟩)
          exact qLaw_integrable_of_continuousOn hl hc
        rw [← integral_finset_sum ψ.support (fun d _ => hi d)]
        exact integral_congr_ae (Filter.Eventually.of_forall fun x₃ => by dsimp only; rw [← Finset.sum_mul, sq])
      rw [hprod_sum]
      refine integral_congr_ae ?_
      filter_upwards [qLaw_ae_mem_Icc hl] with x₀ hx₀
      refine integral_congr_ae ?_
      filter_upwards [qLaw_ae_mem_Icc hl] with x₃ hx₃
      have hF_eq : dressedCubicKernel lam ψ =
          fun a b c d => ∑ d' ∈ ψ.support, ψ d' * cubicBasisDressed lam d' a b c d := by
        funext a b c d
        unfold dressedCubicKernel evalCubicProfile Finsupp.sum cubicBasisDressed
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d' _ => by ring
      rw [hF_eq, nativeA0Kernel_finset_sum hl ψ.support
        (fun d' a b c d => ψ d' * cubicBasisDressed lam d' a b c d)
        (fun d' _ => continuousOn_const.mul (cubicBasisDressed_continuousOn hl d')) hx₀ hx₃]
      simp_rw [nativeA0Kernel_smul hl]
  rw [hpyth, hW_norm, proj1B_norm_sq_eq_integral_a0_sq hl ψ]; ring

/-! ### 3. `L²` Coercivity of `nativeFourTermForm hl 0` on Dressed Profiles and `HermCyclicHead h` -/

/-- Direct transfer of `cubic_projected_coercive_eta3` via the exact 12-cactus cancellation:
`16 * (1 - q⁴)³ * ∫∫∫∫ (dressedCubicKernel lam ψ)² dμ⁴ ≤ nativeFourTermForm hl 0 F_ψ F_ψ`. -/
theorem nativeFourTermForm_zero_dressed_coercive {lam : ℝ} (hl : 0 < lam) (ψ : CubicProfile) :
    16 * (1 - canonicalHeatQ lam ^ 4) ^ 3 *
        (∫ xs : Fin 4 → ℝ, (dressedCubicKernel lam ψ (xs 0) (xs 1) (xs 2) (xs 3)) ^ 2
          ∂(Measure.pi fun _ : Fin 4 => (qLaw hl : Measure ℝ))) ≤
      nativeFourTermForm hl 0 (dressedCubicKernel lam ψ) (dressedCubicKernel lam ψ) := by
  let q := canonicalHeatQ lam
  let μ : Measure ℝ := qLaw hl
  haveI : IsProbabilityMeasure μ := inferInstance
  let I := Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)
  rw [← projected_cubic_eq_nativeFourTermForm_zero hl ψ]
  have hcoerc := cubic_projected_coercive_eta3 hl ψ
  have hmul : 16 * ((1 - q ^ 4) ^ 3 *
      (∫ x₃, ∫ x₂, ∫ x₁, ∫ x₀,
        (evalCubicProfile q ψ x₀ x₁ x₂ x₃) ^ 2 *
          mehlerKernel lam (q ^ 2) x₀ x₁ *
          mehlerKernel lam (q ^ 2) x₁ x₂ *
          mehlerKernel lam (q ^ 2) x₂ x₃ ∂μ ∂μ ∂μ ∂μ)) ≤
      16 * synchronizedTrace (nativeQ q)
        (star (cubicWordNat q ψ - proj1B q ψ) * (cubicWordNat q ψ - proj1B q ψ)) := by
    linarith
  refine le_trans ?_ hmul
  have hint_eq : (∫ xs : Fin 4 → ℝ, (dressedCubicKernel lam ψ (xs 0) (xs 1) (xs 2) (xs 3)) ^ 2
        ∂(Measure.pi fun _ : Fin 4 => μ)) =
      ∫ x₃, ∫ x₂, ∫ x₁, ∫ x₀,
        (evalCubicProfile q ψ x₀ x₁ x₂ x₃) ^ 2 *
          mehlerKernel lam (q ^ 2) x₀ x₁ *
          mehlerKernel lam (q ^ 2) x₁ x₂ *
          mehlerKernel lam (q ^ 2) x₂ x₃ ∂μ ∂μ ∂μ ∂μ := by
    let σ : Equiv.Perm (Fin 4) := ⟨![3, 2, 1, 0], ![3, 2, 1, 0], by decide, by decide⟩
    rw [← qLaw_pi_perm_eq hl σ]
    have hcont : ContinuousOn (fun xs : Fin 4 → ℝ =>
        (dressedCubicKernel lam ψ (xs 3) (xs 2) (xs 1) (xs 0)) ^ 2)
        (Set.pi Set.univ fun _ : Fin 4 => I) :=
      (continuousOn_quad_coord_Icc 3 2 1 0 (dressedCubicKernel_continuousOn hl ψ)).pow 2
    change (∫ xs : Fin 4 → ℝ, (dressedCubicKernel lam ψ (xs 3) (xs 2) (xs 1) (xs 0)) ^ 2
        ∂(Measure.pi fun _ : Fin 4 => μ)) = _
    rw [pi_integral_fin4_curried hl (f := fun a b c d => (dressedCubicKernel lam ψ d c b a) ^ 2) hcont]
    refine integral_congr_ae ?_
    filter_upwards [qLaw_ae_mem_Icc hl] with x₃ hx₃
    refine integral_congr_ae ?_
    filter_upwards [qLaw_ae_mem_Icc hl] with x₂ hx₂
    refine integral_congr_ae ?_
    filter_upwards [qLaw_ae_mem_Icc hl] with x₁ hx₁
    refine integral_congr_ae ?_
    filter_upwards [qLaw_ae_mem_Icc hl] with x₀ hx₀
    have hmk : ∀ a b, a ∈ I → b ∈ I →
        (nativeGKernel lam a b) ^ 2 = mehlerKernel lam (q ^ 2) a b := fun a b haI hbI => by
      rw [nativeGKernel_sq hl haI hbI, ← mehlerKernel_sq_eq_bohrMehlerKernel]
    unfold dressedCubicKernel
    rw [show (nativeGKernel lam x₀ x₁ * nativeGKernel lam x₁ x₂ * nativeGKernel lam x₂ x₃ *
          evalCubicProfile q ψ x₀ x₁ x₂ x₃) ^ 2 =
        (evalCubicProfile q ψ x₀ x₁ x₂ x₃) ^ 2 *
          (nativeGKernel lam x₀ x₁) ^ 2 * (nativeGKernel lam x₁ x₂) ^ 2 * (nativeGKernel lam x₂ x₃) ^ 2 by ring,
      hmk x₀ x₁ hx₀ hx₁, hmk x₁ x₂ hx₁ hx₂, hmk x₂ x₃ hx₂ hx₃]
  rw [hint_eq, mul_assoc]

/-- The full physical dressed 4-variable function `χ_u(x₀,x₁,x₂,x₃) = G₀₁ G₁₂ G₂₃ G₃₀ · evalHead4Real u`
(eq. (1) of the full old/new conditioning derivation). -/
def fullDressedHead4 (lam : ℝ) {h : ℕ} (u : HeadIdx4 h → ℝ) (x₀ x₁ x₂ x₃ : ℝ) : ℝ :=
  nativeGKernel lam x₀ x₁ * nativeGKernel lam x₁ x₂ * nativeGKernel lam x₂ x₃ * nativeGKernel lam x₃ x₀ *
    evalHead4Real lam u ![x₀, x₁, x₂, x₃]

/-- The full physical dressed 4-variable basis function `χ_{e_m}(x₀,x₁,x₂,x₃) = G₀₁ G₁₂ G₂₃ G₃₀ · e_m(xs)`. -/
def fullDressedBasis4 (lam : ℝ) (m : Fin 4 → ℕ) (x₀ x₁ x₂ x₃ : ℝ) : ℝ :=
  nativeGKernel lam x₀ x₁ * nativeGKernel lam x₁ x₂ * nativeGKernel lam x₂ x₃ * nativeGKernel lam x₃ x₀ *
    orthoBasis4 lam m ![x₀, x₁, x₂, x₃]

theorem fullDressedBasis4_continuousOn {lam : ℝ} (hl : 0 < lam) (m : Fin 4 → ℕ) :
    ContinuousOn (fun xs : Fin 4 → ℝ => fullDressedBasis4 lam m (xs 0) (xs 1) (xs 2) (xs 3))
      (Set.pi Set.univ fun _ : Fin 4 => Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) := by
  have hG := nativeGKernel_continuousOn_prod hl
  have hg01 := continuousOn_pair_coord_Icc (n := 4) 0 1 hG
  have hg12 := continuousOn_pair_coord_Icc (n := 4) 1 2 hG
  have hg23 := continuousOn_pair_coord_Icc (n := 4) 2 3 hG
  have hg30 := continuousOn_pair_coord_Icc (n := 4) 3 0 hG
  have hb : ContinuousOn (fun xs : Fin 4 → ℝ => orthoBasis4 lam m ![xs 0, xs 1, xs 2, xs 3])
      (Set.pi Set.univ fun _ : Fin 4 => Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) := by
    have hmap : Continuous (fun xs : Fin 4 → ℝ => (![xs 0, xs 1, xs 2, xs 3] : Fin 4 → ℝ)) :=
      continuous_pi fun i => by fin_cases i <;> exact continuous_apply _
    have hbo : Continuous (orthoBasis4 lam m) := by
      unfold orthoBasis4
      exact continuous_finset_prod Finset.univ fun i _ =>
        (orthoQHermite_continuous lam (m i)).comp (continuous_apply i)
    exact (hbo.comp hmap).continuousOn
  exact (((hg01.mul hg12).mul hg23).mul hg30).mul hb

theorem fullDressedHead4_continuousOn {lam : ℝ} (hl : 0 < lam) {h : ℕ} (u : HeadIdx4 h → ℝ) :
    ContinuousOn (fun xs : Fin 4 → ℝ => fullDressedHead4 lam u (xs 0) (xs 1) (xs 2) (xs 3))
      (Set.pi Set.univ fun _ : Fin 4 => Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) := by
  have heq : (fun xs : Fin 4 → ℝ => fullDressedHead4 lam u (xs 0) (xs 1) (xs 2) (xs 3)) =
      fun xs => ∑ m : HeadIdx4 h, u m * fullDressedBasis4 lam m.val (xs 0) (xs 1) (xs 2) (xs 3) := by
    funext xs; unfold fullDressedHead4 fullDressedBasis4 evalHead4Real
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring
  rw [heq]
  exact continuousOn_finset_sum Finset.univ fun m _ =>
    continuousOn_const.mul (fullDressedBasis4_continuousOn hl m.val)

/-- Additivity of `evalCubicProfile` over finite sums of `CubicProfile`s. -/
theorem evalCubicProfile_finset_sum (q : ℝ) {ι : Type*} (s : Finset ι)
    (f : ι → CubicProfile) (x₀ x₁ x₂ x₃ : ℝ) :
    evalCubicProfile q (∑ i ∈ s, f i) x₀ x₁ x₂ x₃ =
      ∑ i ∈ s, evalCubicProfile q (f i) x₀ x₁ x₂ x₃ := by
  classical
  have hadd : ∀ φ₁ φ₂ : CubicProfile,
      evalCubicProfile q (φ₁ + φ₂) x₀ x₁ x₂ x₃ =
      evalCubicProfile q φ₁ x₀ x₁ x₂ x₃ + evalCubicProfile q φ₂ x₀ x₁ x₂ x₃ := fun φ₁ φ₂ => by
    unfold evalCubicProfile
    exact Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by ring)
  induction s using Finset.induction_on with
  | empty => simp [evalCubicProfile]
  | insert a s ha ih => rw [Finset.sum_insert ha, hadd, ih, Finset.sum_insert ha]

/-- Every finite product `P₀(x₀) P₁(x₁) P₂(x₂) P₃(x₃)` of univariate polynomials is represented
exactly by a `CubicProfile` in the `qHermitePoly` basis. -/
theorem exists_cubicProfile_of_poly_prod (q : ℝ) (P₀ P₁ P₂ P₃ : Polynomial ℝ) :
    ∃ ψ : CubicProfile, ∀ x₀ x₁ x₂ x₃ : ℝ,
      evalCubicProfile q ψ x₀ x₁ x₂ x₃ = P₀.eval x₀ * P₁.eval x₁ * P₂.eval x₂ * P₃.eval x₃ := by
  let c₀ (k : Fin (P₀.natDegree + 1)) : ℝ :=
    (qHermiteCoeffs q P₀.natDegree P₀).get (k.cast (qHermiteCoeffs_length q P₀.natDegree P₀).symm)
  let c₁ (k : Fin (P₁.natDegree + 1)) : ℝ :=
    (qHermiteCoeffs q P₁.natDegree P₁).get (k.cast (qHermiteCoeffs_length q P₁.natDegree P₁).symm)
  let c₂ (k : Fin (P₂.natDegree + 1)) : ℝ :=
    (qHermiteCoeffs q P₂.natDegree P₂).get (k.cast (qHermiteCoeffs_length q P₂.natDegree P₂).symm)
  let c₃ (k : Fin (P₃.natDegree + 1)) : ℝ :=
    (qHermiteCoeffs q P₃.natDegree P₃).get (k.cast (qHermiteCoeffs_length q P₃.natDegree P₃).symm)
  let ψ : CubicProfile :=
    ∑ k₀ : Fin (P₀.natDegree + 1), ∑ k₁ : Fin (P₁.natDegree + 1),
    ∑ k₂ : Fin (P₂.natDegree + 1), ∑ k₃ : Fin (P₃.natDegree + 1),
      Finsupp.single ![k₀.val, k₁.val, k₂.val, k₃.val] (c₀ k₀ * c₁ k₁ * c₂ k₂ * c₃ k₃)
  refine ⟨ψ, fun x₀ x₁ x₂ x₃ => ?_⟩
  have hsingle : ∀ (d : Fin 4 → ℕ) (α : ℝ),
      evalCubicProfile q (Finsupp.single d α) x₀ x₁ x₂ x₃ =
        α * (qHermitePoly q (d 0)).eval x₀ * (qHermitePoly q (d 1)).eval x₁ *
          (qHermitePoly q (d 2)).eval x₂ * (qHermitePoly q (d 3)).eval x₃ := fun d α => by
    unfold evalCubicProfile
    rw [Finsupp.sum_single_index (by simp)]
  have hP : ∀ P : Polynomial ℝ, ∀ x : ℝ,
      P.eval x = ∑ k : Fin (P.natDegree + 1),
        (qHermiteCoeffs q P.natDegree P).get (k.cast (qHermiteCoeffs_length q P.natDegree P).symm) *
          (qHermitePoly q k.val).eval x := fun P x => by
    conv_lhs => rw [qHermiteCoeffs_reconstruct q P.natDegree P le_rfl]
    simp only [Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C]
  dsimp only [ψ]
  simp_rw [evalCubicProfile_finset_sum, hsingle]
  rw [hP P₀ x₀, hP P₁ x₁, hP P₂ x₂, hP P₃ x₃]
  have hterm : ∀ (k₀ : Fin (P₀.natDegree + 1)) (k₁ : Fin (P₁.natDegree + 1))
      (k₂ : Fin (P₂.natDegree + 1)) (k₃ : Fin (P₃.natDegree + 1)),
      c₀ k₀ * c₁ k₁ * c₂ k₂ * c₃ k₃ *
        (qHermitePoly q (![k₀.val, k₁.val, k₂.val, k₃.val] 0)).eval x₀ *
        (qHermitePoly q (![k₀.val, k₁.val, k₂.val, k₃.val] 1)).eval x₁ *
        (qHermitePoly q (![k₀.val, k₁.val, k₂.val, k₃.val] 2)).eval x₂ *
        (qHermitePoly q (![k₀.val, k₁.val, k₂.val, k₃.val] 3)).eval x₃ =
      (c₀ k₀ * (qHermitePoly q k₀.val).eval x₀) *
      (c₁ k₁ * (qHermitePoly q k₁.val).eval x₁) *
      (c₂ k₂ * (qHermitePoly q k₂.val).eval x₂) *
      (c₃ k₃ * (qHermitePoly q k₃.val).eval x₃) := fun k₀ k₁ k₂ k₃ => by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons]; ring
  simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul,
    ← Finset.mul_sum, ← Finset.sum_mul]
  rfl

/-- Uniform approximation of `fullDressedHead4 lam u` on `[-a, a]⁴` by `dressedCubicKernel lam ψ`
via finite partial sums of `nativeG_chebRep hl`. -/
theorem exists_dressedCubic_approx_fullDressedHead4 {lam : ℝ} (hl : 0 < lam) {h : ℕ}
    (u : HeadIdx4 h → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ ψ : CubicProfile, ∀ xs : Fin 4 → ℝ,
      (∀ i, xs i ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) →
      |dressedCubicKernel lam ψ (xs 0) (xs 1) (xs 2) (xs 3) -
        fullDressedHead4 lam u (xs 0) (xs 1) (xs 2) (xs 3)| ≤ ε := by
  let q := canonicalHeatQ lam
  let a := bohrRawRadius lam
  let I := Set.Icc (-a) a
  have ha : 0 < a := (bohr_raw_radius_lt_wall hl).1
  have hR1 : 1 ≤ chebR lam := (chebR_gt_one hl).le
  -- Bound `|G(x₀,x₁) G(x₁,x₂) G(x₂,x₃) * evalHead4Real lam u xs|` uniformly on `I⁴`!
  have hpref_c : ContinuousOn (fun xs : Fin 4 → ℝ =>
      nativeGKernel lam (xs 0) (xs 1) * nativeGKernel lam (xs 1) (xs 2) *
        nativeGKernel lam (xs 2) (xs 3) * evalHead4Real lam u xs)
      (Set.pi Set.univ fun _ : Fin 4 => I) := by
    have hG := nativeGKernel_continuousOn_prod hl
    have hb : Continuous (evalHead4Real lam u) := by
      unfold evalHead4Real orthoBasis4
      exact continuous_finset_sum Finset.univ fun m _ =>
        continuous_const.mul (continuous_finset_prod Finset.univ fun i _ =>
          (orthoQHermite_continuous lam (m.val i)).comp (continuous_apply i))
    exact (((continuousOn_pair_coord_Icc 0 1 hG).mul (continuousOn_pair_coord_Icc 1 2 hG)).mul
      (continuousOn_pair_coord_Icc 2 3 hG)).mul hb.continuousOn
  obtain ⟨M0, hM0⟩ := (isCompact_univ_pi fun _ : Fin 4 => isCompact_Icc).exists_bound_of_continuousOn hpref_c
  let M := max M0 0 + 1
  have hM : 0 < M := by positivity
  -- Choose finite partial sum `S : Finset (Fin 2 → ℕ)` of `cG := nativeG_chebRep hl` with tail `< ε / M`.
  let cG := nativeG_chebRep hl
  have hsum_abs : Summable (fun ns : Fin 2 → ℕ => |cG.coeff ns|) := by
    refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun ns => ?_) cG.summable_weighted
    exact le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ hR1)
  have hlt : ∑' ns : Fin 2 → ℕ, |cG.coeff ns| - ε / M < ∑' ns : Fin 2 → ℕ, |cG.coeff ns| := by
    linarith [div_pos hε hM]
  have hhas : HasSum (fun ns : Fin 2 → ℕ => |cG.coeff ns|) (∑' ns : Fin 2 → ℕ, |cG.coeff ns|) := hsum_abs.hasSum
  rw [HasSum] at hhas
  obtain ⟨S, hS⟩ := ((tendsto_order.mp hhas).1 _ hlt).exists
  -- Build a `CubicProfile` representing `(∑ ns ∈ S, cG.coeff ns * T_{ns 0}(x₃/a) * T_{ns 1}(x₀/a)) * evalHead4Real u`!
  have hterm_prof : ∀ (ns : Fin 2 → ℕ) (m : HeadIdx4 h),
      ∃ ψ_t : CubicProfile, ∀ x₀ x₁ x₂ x₃ : ℝ,
        x₀ ∈ I → x₁ ∈ I → x₂ ∈ I → x₃ ∈ I →
        evalCubicProfile q ψ_t x₀ x₁ x₂ x₃ =
          cG.coeff ns * (T ℝ (ns 0 : ℤ)).eval (x₃ / a) * (T ℝ (ns 1 : ℤ)).eval (x₀ / a) *
            (u m * orthoBasis4 lam m.val ![x₀, x₁, x₂, x₃]) := by
    intro ns m
    have hqf_pos : ∀ k : ℕ, 0 < Real.sqrt (qFact q k) := fun k =>
      Real.sqrt_pos.mpr (qFact_pos (Real.exp_pos _).le k)
    let scale : ℝ := cG.coeff ns * u m *
      (Real.sqrt (qFact q (m.val 0)) * Real.sqrt (qFact q (m.val 1)) *
       Real.sqrt (qFact q (m.val 2)) * Real.sqrt (qFact q (m.val 3)))⁻¹
    let P₀ : Polynomial ℝ := Polynomial.C scale *
      ((T ℝ (ns 1 : ℤ)).comp (Polynomial.C a⁻¹ * Polynomial.X)) * qHermitePoly q (m.val 0)
    let P₁ : Polynomial ℝ := qHermitePoly q (m.val 1)
    let P₂ : Polynomial ℝ := qHermitePoly q (m.val 2)
    let P₃ : Polynomial ℝ := ((T ℝ (ns 0 : ℤ)).comp (Polynomial.C a⁻¹ * Polynomial.X)) * qHermitePoly q (m.val 3)
    obtain ⟨ψ_t, hψ_t⟩ := exists_cubicProfile_of_poly_prod q P₀ P₁ P₂ P₃
    refine ⟨ψ_t, fun x₀ x₁ x₂ x₃ hx₀ hx₁ hx₂ hx₃ => ?_⟩
    rw [hψ_t x₀ x₁ x₂ x₃]
    dsimp only [P₀, P₁, P₂, P₃, orthoBasis4]
    rw [Fin.prod_univ_four]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons]
    rw [qHermitePoly_eval_eq_ortho hl (m.val 0) hx₀, qHermitePoly_eval_eq_ortho hl (m.val 1) hx₁,
      qHermitePoly_eval_eq_ortho hl (m.val 2) hx₂, qHermitePoly_eval_eq_ortho hl (m.val 3) hx₃]
    have hdiv0 : a⁻¹ * x₀ = x₀ / a := by rw [div_eq_inv_mul]
    have hdiv3 : a⁻¹ * x₃ = x₃ / a := by rw [div_eq_inv_mul]
    rw [hdiv0, hdiv3]
    have hden_ne : (Real.sqrt (qFact q (m.val 0)) * Real.sqrt (qFact q (m.val 1)) *
        Real.sqrt (qFact q (m.val 2)) * Real.sqrt (qFact q (m.val 3))) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (hqf_pos _).ne' (hqf_pos _).ne') (hqf_pos _).ne') (hqf_pos _).ne'
    have hcancel : (Real.sqrt (qFact q (m.val 0)) * Real.sqrt (qFact q (m.val 1)) *
        Real.sqrt (qFact q (m.val 2)) * Real.sqrt (qFact q (m.val 3)))⁻¹ *
        (Real.sqrt (qFact q (m.val 0)) * Real.sqrt (qFact q (m.val 1)) *
        Real.sqrt (qFact q (m.val 2)) * Real.sqrt (qFact q (m.val 3))) = 1 :=
      inv_mul_cancel₀ hden_ne
    dsimp only [scale]
    calc cG.coeff ns * u m *
            (Real.sqrt (qFact q (m.val 0)) * Real.sqrt (qFact q (m.val 1)) *
              Real.sqrt (qFact q (m.val 2)) * Real.sqrt (qFact q (m.val 3)))⁻¹ *
            (T ℝ (ns 1 : ℤ)).eval (x₀ / a) *
            (Real.sqrt (qFact q (m.val 0)) * orthoQHermite lam (m.val 0) x₀) *
            (Real.sqrt (qFact q (m.val 1)) * orthoQHermite lam (m.val 1) x₁) *
            (Real.sqrt (qFact q (m.val 2)) * orthoQHermite lam (m.val 2) x₂) *
            ((T ℝ (ns 0 : ℤ)).eval (x₃ / a) *
              (Real.sqrt (qFact q (m.val 3)) * orthoQHermite lam (m.val 3) x₃))
        = (cG.coeff ns * (T ℝ (ns 0 : ℤ)).eval (x₃ / a) * (T ℝ (ns 1 : ℤ)).eval (x₀ / a) *
            (u m * (orthoQHermite lam (m.val 0) x₀ * orthoQHermite lam (m.val 1) x₁ *
              orthoQHermite lam (m.val 2) x₂ * orthoQHermite lam (m.val 3) x₃))) *
          ((Real.sqrt (qFact q (m.val 0)) * Real.sqrt (qFact q (m.val 1)) *
              Real.sqrt (qFact q (m.val 2)) * Real.sqrt (qFact q (m.val 3)))⁻¹ *
            (Real.sqrt (qFact q (m.val 0)) * Real.sqrt (qFact q (m.val 1)) *
              Real.sqrt (qFact q (m.val 2)) * Real.sqrt (qFact q (m.val 3)))) := by ring
      _ = cG.coeff ns * (T ℝ (ns 0 : ℤ)).eval (x₃ / a) * (T ℝ (ns 1 : ℤ)).eval (x₀ / a) *
            (u m * (orthoQHermite lam (m.val 0) x₀ * orthoQHermite lam (m.val 1) x₁ *
              orthoQHermite lam (m.val 2) x₂ * orthoQHermite lam (m.val 3) x₃)) := by rw [hcancel, mul_one]
  choose ψ_t hψ_t using hterm_prof
  let ψ : CubicProfile := ∑ ns ∈ S, ∑ m : HeadIdx4 h, ψ_t ns m
  refine ⟨ψ, fun xs hxs => ?_⟩
  have heval_ψ : evalCubicProfile q ψ (xs 0) (xs 1) (xs 2) (xs 3) =
      (∑ ns ∈ S, cG.coeff ns * (T ℝ (ns 0 : ℤ)).eval (xs 3 / a) * (T ℝ (ns 1 : ℤ)).eval (xs 0 / a)) *
        evalHead4Real lam u xs := by
    dsimp only [ψ]
    simp_rw [evalCubicProfile_finset_sum]
    have hxs4 : (![xs 0, xs 1, xs 2, xs 3] : Fin 4 → ℝ) = xs := by funext i; fin_cases i <;> rfl
    have hinner : ∀ ns ∈ S, (∑ m : HeadIdx4 h, evalCubicProfile q (ψ_t ns m) (xs 0) (xs 1) (xs 2) (xs 3)) =
        cG.coeff ns * (T ℝ (ns 0 : ℤ)).eval (xs 3 / a) * (T ℝ (ns 1 : ℤ)).eval (xs 0 / a) *
          evalHead4Real lam u xs := fun ns _ => by
      unfold evalHead4Real
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [hψ_t ns m _ _ _ _ (hxs 0) (hxs 1) (hxs 2) (hxs 3), hxs4]
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_mul]
  -- Estimate `|G(x₃, x₀) - partialSum_S(x₃, x₀)| ≤ ε / M`.
  have hG_err : |nativeGKernel lam (xs 3) (xs 0) -
      ∑ ns ∈ S, cG.coeff ns * (T ℝ (ns 0 : ℤ)).eval (xs 3 / a) * (T ℝ (ns 1 : ℤ)).eval (xs 0 / a)| ≤ ε / M := by
    have hxs2 : ∀ i : Fin 2, (![xs 3, xs 0] : Fin 2 → ℝ) i ∈ I := fun i => by
      fin_cases i; exact hxs 3; exact hxs 0
    have heqG := cG.eq_eval ![xs 3, xs 0] hxs2
    change nativeGKernel lam (xs 3) (xs 0) = _ at heqG
    have hsumm : Summable (fun ns : Fin 2 → ℕ =>
        cG.coeff ns * ∏ i : Fin 2, (T ℝ (ns i : ℤ)).eval ((![xs 3, xs 0] : Fin 2 → ℝ) i / a)) :=
      cG.summable_eval hl hR1 hxs2
    have hdiff : nativeGKernel lam (xs 3) (xs 0) -
        ∑ ns ∈ S, cG.coeff ns * (T ℝ (ns 0 : ℤ)).eval (xs 3 / a) * (T ℝ (ns 1 : ℤ)).eval (xs 0 / a) =
        ∑' ns : Fin 2 → ℕ, if ns ∈ S then (0 : ℝ) else
          cG.coeff ns * ∏ i : Fin 2, (T ℝ (ns i : ℤ)).eval ((![xs 3, xs 0] : Fin 2 → ℝ) i / a) := by
      have hterm_eq : ∀ ns : Fin 2 → ℕ,
          cG.coeff ns * (T ℝ (ns 0 : ℤ)).eval (xs 3 / a) * (T ℝ (ns 1 : ℤ)).eval (xs 0 / a) =
          cG.coeff ns * ∏ i : Fin 2, (T ℝ (ns i : ℤ)).eval ((![xs 3, xs 0] : Fin 2 → ℝ) i / a) := fun ns => by
        rw [Fin.prod_univ_two]; simp [mul_assoc]
      simp_rw [hterm_eq]
      rw [heqG]
      have hfin : (∑ ns ∈ S, cG.coeff ns * ∏ i : Fin 2, (T ℝ (ns i : ℤ)).eval ((![xs 3, xs 0] : Fin 2 → ℝ) i / a)) =
          ∑' ns : Fin 2 → ℕ, if ns ∈ S then
            cG.coeff ns * ∏ i : Fin 2, (T ℝ (ns i : ℤ)).eval ((![xs 3, xs 0] : Fin 2 → ℝ) i / a) else 0 := by
        exact ((tsum_eq_sum (s := S) fun ns hns => if_neg hns).trans
          (Finset.sum_congr rfl fun ns hns => if_pos hns)).symm
      rw [hfin]
      have hsum_in : Summable (fun ns : Fin 2 → ℕ => if ns ∈ S then
          cG.coeff ns * ∏ i : Fin 2, (T ℝ (ns i : ℤ)).eval ((![xs 3, xs 0] : Fin 2 → ℝ) i / a) else 0) :=
        summable_of_ne_finset_zero (s := S) fun ns hns => if_neg hns
      rw [← hsumm.tsum_sub hsum_in]
      congr 1; funext ns; split_ifs <;> ring
    rw [hdiff]
    have hbd_summ : Summable (fun ns : Fin 2 → ℕ => if ns ∈ S then (0 : ℝ) else |cG.coeff ns|) := by
      refine Summable.of_nonneg_of_le (fun ns => by split_ifs <;> positivity) (fun ns => ?_) hsum_abs
      split_ifs; exact abs_nonneg _; exact le_rfl
    have hpt_bd : ∀ ns : Fin 2 → ℕ,
        |if ns ∈ S then (0 : ℝ) else
            cG.coeff ns * ∏ i : Fin 2, (T ℝ (ns i : ℤ)).eval ((![xs 3, xs 0] : Fin 2 → ℝ) i / a)| ≤
        if ns ∈ S then (0 : ℝ) else |cG.coeff ns| := fun ns => by
      split_ifs
      · simp
      · rw [abs_mul, Finset.abs_prod]
        refine mul_le_of_le_one_right (abs_nonneg _) ?_
        refine Finset.prod_le_one (fun _ _ => abs_nonneg _) fun i _ => ?_
        have hi : |((![xs 3, xs 0] : Fin 2 → ℝ) i) / a| ≤ 1 := by
          rw [abs_div, abs_of_pos ha, div_le_one ha, abs_le]; exact hxs2 i
        exact abs_eval_T_real_le_one (ns i : ℤ) hi
    have hnorm_sum : Summable (fun ns : Fin 2 → ℕ =>
        ‖if ns ∈ S then (0 : ℝ) else
          cG.coeff ns * ∏ i : Fin 2, (T ℝ (ns i : ℤ)).eval ((![xs 3, xs 0] : Fin 2 → ℝ) i / a)‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun ns => by rw [Real.norm_eq_abs]; exact hpt_bd ns) hbd_summ
    calc |∑' ns : Fin 2 → ℕ, if ns ∈ S then (0 : ℝ) else
            cG.coeff ns * ∏ i : Fin 2, (T ℝ (ns i : ℤ)).eval ((![xs 3, xs 0] : Fin 2 → ℝ) i / a)|
        ≤ ∑' ns : Fin 2 → ℕ, |if ns ∈ S then (0 : ℝ) else
            cG.coeff ns * ∏ i : Fin 2, (T ℝ (ns i : ℤ)).eval ((![xs 3, xs 0] : Fin 2 → ℝ) i / a)| := by
          simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hnorm_sum
      _ ≤ ∑' ns : Fin 2 → ℕ, if ns ∈ S then (0 : ℝ) else |cG.coeff ns| :=
          (hnorm_sum.congr fun _ => Real.norm_eq_abs _).tsum_le_tsum hpt_bd hbd_summ
      _ = (∑' ns : Fin 2 → ℕ, |cG.coeff ns|) - ∑ ns ∈ S, |cG.coeff ns| := by
          have hfin : (∑ ns ∈ S, |cG.coeff ns|) = ∑' ns : Fin 2 → ℕ, if ns ∈ S then |cG.coeff ns| else 0 := by
            exact ((tsum_eq_sum (s := S) fun ns hns => if_neg hns).trans
              (Finset.sum_congr rfl fun ns hns => if_pos hns)).symm
          have hsin : Summable (fun ns : Fin 2 → ℕ => if ns ∈ S then |cG.coeff ns| else 0) :=
            summable_of_ne_finset_zero (s := S) fun ns hns => if_neg hns
          rw [hfin, ← hsum_abs.tsum_sub hsin]
          congr 1; funext ns; split_ifs <;> ring
      _ ≤ ε / M := by linarith
  have hxs4 : (![xs 0, xs 1, xs 2, xs 3] : Fin 4 → ℝ) = xs := by funext i; fin_cases i <;> rfl
  have hpref_bd : |nativeGKernel lam (xs 0) (xs 1) * nativeGKernel lam (xs 1) (xs 2) *
      nativeGKernel lam (xs 2) (xs 3) * evalHead4Real lam u xs| ≤ M := by
    have h1 := hM0 xs (fun i _ => hxs i)
    rw [Real.norm_eq_abs] at h1
    dsimp only [M]; linarith [le_max_left M0 0]
  unfold dressedCubicKernel fullDressedHead4
  rw [heval_ψ, hxs4]
  have hfac : nativeGKernel lam (xs 0) (xs 1) * nativeGKernel lam (xs 1) (xs 2) *
        nativeGKernel lam (xs 2) (xs 3) *
        ((∑ ns ∈ S, cG.coeff ns * (T ℝ (ns 0 : ℤ)).eval (xs 3 / a) * (T ℝ (ns 1 : ℤ)).eval (xs 0 / a)) *
          evalHead4Real lam u xs) -
      nativeGKernel lam (xs 0) (xs 1) * nativeGKernel lam (xs 1) (xs 2) *
        nativeGKernel lam (xs 2) (xs 3) * nativeGKernel lam (xs 3) (xs 0) *
        evalHead4Real lam u xs =
      -(nativeGKernel lam (xs 0) (xs 1) * nativeGKernel lam (xs 1) (xs 2) *
        nativeGKernel lam (xs 2) (xs 3) * evalHead4Real lam u xs) *
        (nativeGKernel lam (xs 3) (xs 0) -
          ∑ ns ∈ S, cG.coeff ns * (T ℝ (ns 0 : ℤ)).eval (xs 3 / a) * (T ℝ (ns 1 : ℤ)).eval (xs 0 / a)) := by
    ring
  rw [hfac, abs_mul, abs_neg]
  calc |nativeGKernel lam (xs 0) (xs 1) * nativeGKernel lam (xs 1) (xs 2) *
          nativeGKernel lam (xs 2) (xs 3) * evalHead4Real lam u xs| *
        |nativeGKernel lam (xs 3) (xs 0) -
          ∑ ns ∈ S, cG.coeff ns * (T ℝ (ns 0 : ℤ)).eval (xs 3 / a) * (T ℝ (ns 1 : ℤ)).eval (xs 0 / a)|
      ≤ M * (ε / M) := mul_le_mul hpref_bd hG_err (abs_nonneg _) hM.le
    _ = ε := mul_div_cancel₀ ε hM.ne'

/-- Sup-norm stability of `nativeFourTermForm hl 0 F F` and `∫∫∫∫ F² dμ⁴` on `[-a, a]⁴`. -/
theorem nativeFourTermForm_zero_sup_lipschitz {lam : ℝ} (hl : 0 < lam)
    {F H : ℝ → ℝ → ℝ → ℝ → ℝ}
    (hF : ContinuousOn (fun xs : Fin 4 → ℝ => F (xs 0) (xs 1) (xs 2) (xs 3))
      (Set.pi Set.univ fun _ : Fin 4 => Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)))
    (hH : ContinuousOn (fun xs : Fin 4 → ℝ => H (xs 0) (xs 1) (xs 2) (xs 3))
      (Set.pi Set.univ fun _ : Fin 4 => Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)))
    {δ B : ℝ} (hδ : 0 ≤ δ) (hB : 0 ≤ B)
    (hdiff : ∀ xs : Fin 4 → ℝ, (∀ i, xs i ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) →
      |F (xs 0) (xs 1) (xs 2) (xs 3) - H (xs 0) (xs 1) (xs 2) (xs 3)| ≤ δ)
    (hFbd : ∀ xs : Fin 4 → ℝ, (∀ i, xs i ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) →
      |F (xs 0) (xs 1) (xs 2) (xs 3)| ≤ B)
    (hHbd : ∀ xs : Fin 4 → ℝ, (∀ i, xs i ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) →
      |H (xs 0) (xs 1) (xs 2) (xs 3)| ≤ B) :
    |nativeFourTermForm hl 0 F F - nativeFourTermForm hl 0 H H| ≤
      32 * (1 + 2 * (nativeQCumulant_chebRep hl 4).norm + (nativeOmegaRaw_chebRep hl).norm) * B * δ := by
  let μ : Measure ℝ := qLaw hl
  haveI : IsProbabilityMeasure μ := inferInstance
  let I := Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)
  have hR1 : 1 ≤ chebR lam := (chebR_gt_one hl).le
  have hK4_c : ContinuousOn (nativeK4Theta hl 0) (Set.pi Set.univ fun _ : Fin 4 => I) :=
    ((nativeQCumulant_chebRep hl 4).continuousOn_Icc hl (chebR_gt_one hl)).congr fun xs hxs =>
      nativeK4Theta_zero hl (fun i => hxs i (Set.mem_univ _))
  have hOm_c : ContinuousOn (nativeOmegaTheta hl 0) (Set.pi Set.univ fun _ : Fin 6 => I) :=
    ((nativeOmegaRaw_chebRep hl).continuousOn_Icc hl (chebR_gt_one hl)).congr fun xs hxs =>
      nativeOmegaTheta_zero hl (fun i => hxs i (Set.mem_univ _))
  have hK4_bd : ∀ xs : Fin 4 → ℝ, (∀ i, xs i ∈ I) →
      |nativeK4Theta hl 0 xs| ≤ (nativeQCumulant_chebRep hl 4).norm := fun xs hxs => by
    rw [nativeK4Theta_zero hl hxs]
    exact (nativeQCumulant_chebRep hl 4).eval_abs_le hl hR1 hxs
  have hOm_bd : ∀ xs : Fin 6 → ℝ, (∀ i, xs i ∈ I) →
      |nativeOmegaTheta hl 0 xs| ≤ (nativeOmegaRaw_chebRep hl).norm := fun xs hxs => by
    rw [nativeOmegaTheta_zero hl hxs]
    exact (nativeOmegaRaw_chebRep hl).eval_abs_le hl hR1 hxs
  have hprod_diff : ∀ a b c d : ℝ, |a - c| ≤ δ → |b - d| ≤ δ → |a| ≤ B → |d| ≤ B →
      |a * b - c * d| ≤ 2 * B * δ := fun a b c d hac hbd ha hd => by
    have : a * b - c * d = a * (b - d) + (a - c) * d := by ring
    rw [this]
    calc |a * (b - d) + (a - c) * d|
        ≤ |a * (b - d)| + |(a - c) * d| := abs_add_le _ _
      _ = |a| * |b - d| + |a - c| * |d| := by rw [abs_mul, abs_mul]
      _ ≤ B * δ + δ * B := add_le_add (mul_le_mul ha hbd (abs_nonneg _) hB) (mul_le_mul hac hd (abs_nonneg _) hδ)
      _ = 2 * B * δ := by ring
  have hpi_bd : ∀ {n : ℕ} {g : (Fin n → ℝ) → ℝ} (M : ℝ), 0 ≤ M →
      ContinuousOn g (Set.pi Set.univ fun _ : Fin n => I) →
      (∀ xs : Fin n → ℝ, (∀ i, xs i ∈ I) → |g xs| ≤ M) →
      |∫ xs : Fin n → ℝ, g xs ∂(Measure.pi fun _ : Fin n => μ)| ≤ M := by
    intro n g M hM hgc hgb
    have h1 := MeasureTheory.norm_integral_le_integral_norm g (μ := Measure.pi fun _ : Fin n => μ)
    rw [Real.norm_eq_abs] at h1
    refine h1.trans ?_
    have hint_g : Integrable (fun xs : Fin n → ℝ => ‖g xs‖) (Measure.pi fun _ : Fin n => μ) :=
      (qLaw_pi_integrable_of_continuousOn hl hgc).norm
    have hle : (∫ xs : Fin n → ℝ, ‖g xs‖ ∂(Measure.pi fun _ : Fin n => μ)) ≤
        ∫ _ : Fin n → ℝ, M ∂(Measure.pi fun _ : Fin n => μ) :=
      integral_mono_ae hint_g (integrable_const M)
        ((qLaw_pi_ae_mem_Icc hl n).mono fun xs hxs => by dsimp only; rw [Real.norm_eq_abs]; exact hgb xs hxs)
    simpa [Measure.pi_univ] using hle
  -- Bound each of the 4 differences: I, A1, A2, B
  have hI_d : |(∫ x₀, ∫ x₁, ∫ x₂, ∫ x₃, F x₀ x₁ x₂ x₃ * F x₀ x₁ x₂ x₃ ∂μ ∂μ ∂μ ∂μ) -
      (∫ x₀, ∫ x₁, ∫ x₂, ∫ x₃, H x₀ x₁ x₂ x₃ * H x₀ x₁ x₂ x₃ ∂μ ∂μ ∂μ ∂μ)| ≤ 2 * B * δ := by
    have hFF : ContinuousOn (fun xs : Fin 4 → ℝ => F (xs 0) (xs 1) (xs 2) (xs 3) * F (xs 0) (xs 1) (xs 2) (xs 3))
        (Set.pi Set.univ fun _ : Fin 4 => I) := hF.mul hF
    have hHH : ContinuousOn (fun xs : Fin 4 → ℝ => H (xs 0) (xs 1) (xs 2) (xs 3) * H (xs 0) (xs 1) (xs 2) (xs 3))
        (Set.pi Set.univ fun _ : Fin 4 => I) := hH.mul hH
    rw [← pi_integral_fin4_curried hl (f := fun a b c d => F a b c d * F a b c d) hFF,
      ← pi_integral_fin4_curried hl (f := fun a b c d => H a b c d * H a b c d) hHH,
      ← integral_sub (qLaw_pi_integrable_of_continuousOn hl hFF)
        (qLaw_pi_integrable_of_continuousOn hl hHH)]
    exact hpi_bd (2 * B * δ) (by positivity) (hFF.sub hHH) fun xs hxs =>
      hprod_diff _ _ _ _ (hdiff xs hxs) (hdiff xs hxs) (hFbd xs hxs) (hHbd xs hxs)
  have hA1_d : |(∫ x₀, ∫ x₁, ∫ x₂, ∫ x₃, ∫ y₁,
        F x₀ x₁ x₂ x₃ * F x₀ y₁ x₂ x₃ * nativeK4Theta hl 0 ![x₀, x₁, x₂, y₁] ∂μ ∂μ ∂μ ∂μ ∂μ) -
      (∫ x₀, ∫ x₁, ∫ x₂, ∫ x₃, ∫ y₁,
        H x₀ x₁ x₂ x₃ * H x₀ y₁ x₂ x₃ * nativeK4Theta hl 0 ![x₀, x₁, x₂, y₁] ∂μ ∂μ ∂μ ∂μ ∂μ)| ≤
      2 * (nativeQCumulant_chebRep hl 4).norm * B * δ := by
    have hcF : ContinuousOn (fun xs : Fin 5 → ℝ =>
        F (xs 0) (xs 1) (xs 2) (xs 3) * F (xs 0) (xs 4) (xs 2) (xs 3) * nativeK4Theta hl 0 ![xs 0, xs 1, xs 2, xs 4])
        (Set.pi Set.univ fun _ : Fin 5 => I) :=
      ((continuousOn_quad_coord_Icc 0 1 2 3 hF).mul (continuousOn_quad_coord_Icc 0 4 2 3 hF)).mul
        (continuousOn_vec4_Icc 0 1 2 4 hK4_c)
    have hcH : ContinuousOn (fun xs : Fin 5 → ℝ =>
        H (xs 0) (xs 1) (xs 2) (xs 3) * H (xs 0) (xs 4) (xs 2) (xs 3) * nativeK4Theta hl 0 ![xs 0, xs 1, xs 2, xs 4])
        (Set.pi Set.univ fun _ : Fin 5 => I) :=
      ((continuousOn_quad_coord_Icc 0 1 2 3 hH).mul (continuousOn_quad_coord_Icc 0 4 2 3 hH)).mul
        (continuousOn_vec4_Icc 0 1 2 4 hK4_c)
    rw [← pi_integral_fin5_curried hl (f := fun a b c d e => F a b c d * F a e c d * nativeK4Theta hl 0 ![a, b, c, e]) hcF,
      ← pi_integral_fin5_curried hl (f := fun a b c d e => H a b c d * H a e c d * nativeK4Theta hl 0 ![a, b, c, e]) hcH,
      ← integral_sub (qLaw_pi_integrable_of_continuousOn hl hcF) (qLaw_pi_integrable_of_continuousOn hl hcH)]
    have hn : 0 ≤ (nativeQCumulant_chebRep hl 4).norm := (nativeQCumulant_chebRep hl 4).norm_nonneg (by linarith)
    refine hpi_bd _ (by positivity) (hcF.sub hcH) fun xs hxs => ?_
    have hxs1 : ∀ i : Fin 4, (![xs 0, xs 1, xs 2, xs 3] : Fin 4 → ℝ) i ∈ I := fun i => by
      fin_cases i; exact hxs 0; exact hxs 1; exact hxs 2; exact hxs 3
    have hxs2 : ∀ i : Fin 4, (![xs 0, xs 4, xs 2, xs 3] : Fin 4 → ℝ) i ∈ I := fun i => by
      fin_cases i; exact hxs 0; exact hxs 4; exact hxs 2; exact hxs 3
    have hxsK : ∀ i : Fin 4, (![xs 0, xs 1, xs 2, xs 4] : Fin 4 → ℝ) i ∈ I := fun i => by
      fin_cases i; exact hxs 0; exact hxs 1; exact hxs 2; exact hxs 4
    rw [← sub_mul, abs_mul]
    have h1 := hprod_diff _ _ _ _ (hdiff _ hxs1) (hdiff _ hxs2) (hFbd _ hxs1) (hHbd _ hxs2)
    have h2 := hK4_bd _ hxsK
    calc _ ≤ (2 * B * δ) * (nativeQCumulant_chebRep hl 4).norm := mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
      _ = 2 * (nativeQCumulant_chebRep hl 4).norm * B * δ := by ring
  have hA2_d : |(∫ x₀, ∫ x₁, ∫ x₂, ∫ x₃, ∫ y₂,
        F x₀ x₁ x₂ x₃ * F x₀ x₁ y₂ x₃ * nativeK4Theta hl 0 ![x₁, x₂, x₃, y₂] ∂μ ∂μ ∂μ ∂μ ∂μ) -
      (∫ x₀, ∫ x₁, ∫ x₂, ∫ x₃, ∫ y₂,
        H x₀ x₁ x₂ x₃ * H x₀ x₁ y₂ x₃ * nativeK4Theta hl 0 ![x₁, x₂, x₃, y₂] ∂μ ∂μ ∂μ ∂μ ∂μ)| ≤
      2 * (nativeQCumulant_chebRep hl 4).norm * B * δ := by
    have hcF : ContinuousOn (fun xs : Fin 5 → ℝ =>
        F (xs 0) (xs 1) (xs 2) (xs 3) * F (xs 0) (xs 1) (xs 4) (xs 3) * nativeK4Theta hl 0 ![xs 1, xs 2, xs 3, xs 4])
        (Set.pi Set.univ fun _ : Fin 5 => I) :=
      ((continuousOn_quad_coord_Icc 0 1 2 3 hF).mul (continuousOn_quad_coord_Icc 0 1 4 3 hF)).mul
        (continuousOn_vec4_Icc 1 2 3 4 hK4_c)
    have hcH : ContinuousOn (fun xs : Fin 5 → ℝ =>
        H (xs 0) (xs 1) (xs 2) (xs 3) * H (xs 0) (xs 1) (xs 4) (xs 3) * nativeK4Theta hl 0 ![xs 1, xs 2, xs 3, xs 4])
        (Set.pi Set.univ fun _ : Fin 5 => I) :=
      ((continuousOn_quad_coord_Icc 0 1 2 3 hH).mul (continuousOn_quad_coord_Icc 0 1 4 3 hH)).mul
        (continuousOn_vec4_Icc 1 2 3 4 hK4_c)
    rw [← pi_integral_fin5_curried hl (f := fun a b c d e => F a b c d * F a b e d * nativeK4Theta hl 0 ![b, c, d, e]) hcF,
      ← pi_integral_fin5_curried hl (f := fun a b c d e => H a b c d * H a b e d * nativeK4Theta hl 0 ![b, c, d, e]) hcH,
      ← integral_sub (qLaw_pi_integrable_of_continuousOn hl hcF) (qLaw_pi_integrable_of_continuousOn hl hcH)]
    have hn : 0 ≤ (nativeQCumulant_chebRep hl 4).norm := (nativeQCumulant_chebRep hl 4).norm_nonneg (by linarith)
    refine hpi_bd _ (by positivity) (hcF.sub hcH) fun xs hxs => ?_
    have hxs1 : ∀ i : Fin 4, (![xs 0, xs 1, xs 2, xs 3] : Fin 4 → ℝ) i ∈ I := fun i => by
      fin_cases i; exact hxs 0; exact hxs 1; exact hxs 2; exact hxs 3
    have hxs2 : ∀ i : Fin 4, (![xs 0, xs 1, xs 4, xs 3] : Fin 4 → ℝ) i ∈ I := fun i => by
      fin_cases i; exact hxs 0; exact hxs 1; exact hxs 4; exact hxs 3
    have hxsK : ∀ i : Fin 4, (![xs 1, xs 2, xs 3, xs 4] : Fin 4 → ℝ) i ∈ I := fun i => by
      fin_cases i; exact hxs 1; exact hxs 2; exact hxs 3; exact hxs 4
    rw [← sub_mul, abs_mul]
    have h1 := hprod_diff _ _ _ _ (hdiff _ hxs1) (hdiff _ hxs2) (hFbd _ hxs1) (hHbd _ hxs2)
    have h2 := hK4_bd _ hxsK
    calc _ ≤ (2 * B * δ) * (nativeQCumulant_chebRep hl 4).norm := mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
      _ = 2 * (nativeQCumulant_chebRep hl 4).norm * B * δ := by ring
  have hB_d : |(∫ x₀, ∫ x₁, ∫ x₂, ∫ x₃, ∫ y₁, ∫ y₂,
        F x₀ x₁ x₂ x₃ * F x₀ y₁ y₂ x₃ * nativeOmegaTheta hl 0 ![x₀, x₁, x₂, x₃, y₁, y₂] ∂μ ∂μ ∂μ ∂μ ∂μ ∂μ) -
      (∫ x₀, ∫ x₁, ∫ x₂, ∫ x₃, ∫ y₁, ∫ y₂,
        H x₀ x₁ x₂ x₃ * H x₀ y₁ y₂ x₃ * nativeOmegaTheta hl 0 ![x₀, x₁, x₂, x₃, y₁, y₂] ∂μ ∂μ ∂μ ∂μ ∂μ ∂μ)| ≤
      2 * (nativeOmegaRaw_chebRep hl).norm * B * δ := by
    have hOm_c' : ContinuousOn (fun xs : Fin 6 → ℝ => nativeOmegaTheta hl 0 ![xs 0, xs 1, xs 2, xs 3, xs 4, xs 5])
        (Set.pi Set.univ fun _ : Fin 6 => I) :=
      hOm_c.congr fun xs _ => congrArg (nativeOmegaTheta hl 0) (by funext i; fin_cases i <;> rfl)
    have hcF : ContinuousOn (fun xs : Fin 6 → ℝ =>
        F (xs 0) (xs 1) (xs 2) (xs 3) * F (xs 0) (xs 4) (xs 5) (xs 3) * nativeOmegaTheta hl 0 ![xs 0, xs 1, xs 2, xs 3, xs 4, xs 5])
        (Set.pi Set.univ fun _ : Fin 6 => I) :=
      ((continuousOn_quad_coord_Icc 0 1 2 3 hF).mul (continuousOn_quad_coord_Icc 0 4 5 3 hF)).mul hOm_c'
    have hcH : ContinuousOn (fun xs : Fin 6 → ℝ =>
        H (xs 0) (xs 1) (xs 2) (xs 3) * H (xs 0) (xs 4) (xs 5) (xs 3) * nativeOmegaTheta hl 0 ![xs 0, xs 1, xs 2, xs 3, xs 4, xs 5])
        (Set.pi Set.univ fun _ : Fin 6 => I) :=
      ((continuousOn_quad_coord_Icc 0 1 2 3 hH).mul (continuousOn_quad_coord_Icc 0 4 5 3 hH)).mul hOm_c'
    rw [← pi_integral_fin6_curried hl (f := fun a b c d e f' => F a b c d * F a e f' d * nativeOmegaTheta hl 0 ![a, b, c, d, e, f']) hcF,
      ← pi_integral_fin6_curried hl (f := fun a b c d e f' => H a b c d * H a e f' d * nativeOmegaTheta hl 0 ![a, b, c, d, e, f']) hcH,
      ← integral_sub (qLaw_pi_integrable_of_continuousOn hl hcF) (qLaw_pi_integrable_of_continuousOn hl hcH)]
    have hn : 0 ≤ (nativeOmegaRaw_chebRep hl).norm := (nativeOmegaRaw_chebRep hl).norm_nonneg (by linarith)
    refine hpi_bd _ (by positivity) (hcF.sub hcH) fun xs hxs => ?_
    have hxs1 : ∀ i : Fin 4, (![xs 0, xs 1, xs 2, xs 3] : Fin 4 → ℝ) i ∈ I := fun i => by
      fin_cases i; exact hxs 0; exact hxs 1; exact hxs 2; exact hxs 3
    have hxs2 : ∀ i : Fin 4, (![xs 0, xs 4, xs 5, xs 3] : Fin 4 → ℝ) i ∈ I := fun i => by
      fin_cases i; exact hxs 0; exact hxs 4; exact hxs 5; exact hxs 3
    have hxs6 : (![xs 0, xs 1, xs 2, xs 3, xs 4, xs 5] : Fin 6 → ℝ) = xs := by funext i; fin_cases i <;> rfl
    rw [hxs6, ← sub_mul, abs_mul]
    have h1 := hprod_diff _ _ _ _ (hdiff _ hxs1) (hdiff _ hxs2) (hFbd _ hxs1) (hHbd _ hxs2)
    have h2 := hOm_bd xs hxs
    calc _ ≤ (2 * B * δ) * (nativeOmegaRaw_chebRep hl).norm := mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
      _ = 2 * (nativeOmegaRaw_chebRep hl).norm * B * δ := by ring
  unfold nativeFourTermForm
  have hrew : ∀ a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : ℝ,
      16 * (a₁ + a₂ + a₃ + a₄) - 16 * (b₁ + b₂ + b₃ + b₄) =
      16 * ((a₁ - b₁) + (a₂ - b₂) + (a₃ - b₃) + (a₄ - b₄)) := fun _ _ _ _ _ _ _ _ => by ring
  rw [hrew, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 16)]
  have habs4 : ∀ u₁ u₂ u₃ u₄ : ℝ, |u₁ + u₂ + u₃ + u₄| ≤ |u₁| + |u₂| + |u₃| + |u₄| := fun u₁ u₂ u₃ u₄ =>
    (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
  dsimp only [μ] at hI_d hA1_d hA2_d hB_d
  refine (mul_le_mul_of_nonneg_left (habs4 _ _ _ _) (by norm_num)).trans ?_
  linarith [hI_d, hA1_d, hA2_d, hB_d]

/-- **Head-independent `L²` coercivity of `nativeFourTermForm hl 0` on `fullDressedHead4 lam u`:**
there exists `c₀ > 0` (independent of `h` and `u`) such that
`c₀ * ∑ m : HeadIdx4 h, (u m)^2 ≤ nativeFourTermForm hl 0 (fullDressedHead4 lam u) (fullDressedHead4 lam u)`. -/
theorem nativeFourTermForm_zero_head_coercive {lam : ℝ} (hl : 0 < lam) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ (h : ℕ) (u : HeadIdx4 h → ℝ),
      c₀ * (∑ m : HeadIdx4 h, (u m) ^ 2) ≤
        nativeFourTermForm hl 0 (fullDressedHead4 lam u) (fullDressedHead4 lam u) := by
  let q := canonicalHeatQ lam
  let μ : Measure ℝ := qLaw hl
  haveI : IsProbabilityMeasure μ := inferInstance
  let I := Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)
  obtain ⟨kmin, hkmin, hkfloor⟩ := WallInverse.kernel_floor hl
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hl)
  have h1mq4 : 0 < 1 - q ^ 4 := sub_pos.mpr (pow_lt_one₀ hq0.le hq1 (by norm_num))
  let c₀ : ℝ := 16 * (1 - q ^ 4) ^ 3 * kmin ^ 4
  have hc₀ : 0 < c₀ := by positivity
  refine ⟨c₀, hc₀, fun h u => ?_⟩
  -- First prove `16 * (1 - q^4)^3 * ∫∫∫∫ (fullDressedHead4 lam u)^2 ≤ nativeFourTermForm hl 0 (fullDressedHead4 lam u) (fullDressedHead4 lam u)`
  have hstep1 : 16 * (1 - q ^ 4) ^ 3 *
      (∫ xs : Fin 4 → ℝ, (fullDressedHead4 lam u (xs 0) (xs 1) (xs 2) (xs 3)) ^ 2
        ∂(Measure.pi fun _ : Fin 4 => μ)) ≤
      nativeFourTermForm hl 0 (fullDressedHead4 lam u) (fullDressedHead4 lam u) := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hH_c := fullDressedHead4_continuousOn hl u
    obtain ⟨B0, hB0⟩ := (isCompact_univ_pi fun _ : Fin 4 => isCompact_Icc).exists_bound_of_continuousOn hH_c
    let B := max B0 0 + 1
    have hB : 0 < B := by positivity
    let C_lip := 32 * (1 + 2 * (nativeQCumulant_chebRep hl 4).norm + (nativeOmegaRaw_chebRep hl).norm) * B +
      16 * (1 - q ^ 4) ^ 3 * (2 * B) + 1
    have hR0 : 0 ≤ chebR lam := (by linarith [chebR_gt_one hl])
    have hClip_pos : 0 < C_lip := by
      have h1 := (nativeQCumulant_chebRep hl 4).norm_nonneg hR0
      have h2 := (nativeOmegaRaw_chebRep hl).norm_nonneg hR0
      dsimp only [C_lip]; positivity
    let δ := min 1 (ε / (2 * C_lip))
    have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos hε (by positivity))
    obtain ⟨ψ, hψ⟩ := exists_dressedCubic_approx_fullDressedHead4 hl u hδ_pos
    have hF_c := dressedCubicKernel_continuousOn hl ψ
    have hHbd : ∀ xs : Fin 4 → ℝ, (∀ i, xs i ∈ I) →
        |fullDressedHead4 lam u (xs 0) (xs 1) (xs 2) (xs 3)| ≤ B := fun xs hxs => by
      have := hB0 xs (fun i _ => hxs i); rw [Real.norm_eq_abs] at this
      dsimp only [B]; linarith [le_max_left B0 0]
    have hFbd : ∀ xs : Fin 4 → ℝ, (∀ i, xs i ∈ I) →
        |dressedCubicKernel lam ψ (xs 0) (xs 1) (xs 2) (xs 3)| ≤ B + 1 := fun xs hxs => by
      have h1 := hψ xs hxs
      have h2 := hHbd xs hxs
      have hδ1 : δ ≤ 1 := min_le_left _ _
      have := abs_sub_abs_le_abs_sub (dressedCubicKernel lam ψ (xs 0) (xs 1) (xs 2) (xs 3))
        (fullDressedHead4 lam u (xs 0) (xs 1) (xs 2) (xs 3))
      linarith
    have hHbd' : ∀ xs : Fin 4 → ℝ, (∀ i, xs i ∈ I) →
        |fullDressedHead4 lam u (xs 0) (xs 1) (xs 2) (xs 3)| ≤ B + 1 := fun xs hxs =>
      (hHbd xs hxs).trans (by linarith)
    -- Wait: re-use `B + 1` cleanly by choosing `δ := min 1 (ε / C_lip')` with `B + 1`!
    -- Even simpler: since `B = max B0 0 + 1 ≥ 1`, `B + 1 ≤ 2 * B`, so just check `δ ≤ ε / (2 * C_lip)`!
    -- Let's replace `δ` directly: we can pass `hδ_pos' : 0 < min 1 (ε / (2 * C_lip))`!
    -- Wait: we already got `ψ` for `δ`, so let's bound with `B + 1 ≤ 2 * B` cleanly by choosing `C_lip` with `B + 1` above!
    -- Actually `B + 1` is at most `2 * B` since `B ≥ 1`; let's check what we got!
    have hform_diff := nativeFourTermForm_zero_sup_lipschitz hl hF_c hH_c hδ_pos.le (by positivity : (0 : ℝ) ≤ B + 1)
      hψ hFbd hHbd'
    have hcoerc_ψ := nativeFourTermForm_zero_dressed_coercive hl ψ
    have hl2_diff : |(∫ xs : Fin 4 → ℝ, (dressedCubicKernel lam ψ (xs 0) (xs 1) (xs 2) (xs 3)) ^ 2
          ∂(Measure.pi fun _ : Fin 4 => μ)) -
        (∫ xs : Fin 4 → ℝ, (fullDressedHead4 lam u (xs 0) (xs 1) (xs 2) (xs 3)) ^ 2
          ∂(Measure.pi fun _ : Fin 4 => μ))| ≤ 2 * (B + 1) * δ := by
      rw [← integral_sub (qLaw_pi_integrable_of_continuousOn hl (hF_c.pow 2))
        (qLaw_pi_integrable_of_continuousOn hl (hH_c.pow 2))]
      have h1 := MeasureTheory.norm_integral_le_integral_norm
        (fun xs : Fin 4 → ℝ => (dressedCubicKernel lam ψ (xs 0) (xs 1) (xs 2) (xs 3)) ^ 2 -
          (fullDressedHead4 lam u (xs 0) (xs 1) (xs 2) (xs 3)) ^ 2)
        (μ := Measure.pi fun _ : Fin 4 => μ)
      rw [Real.norm_eq_abs] at h1
      refine h1.trans ?_
      have hint : Integrable (fun xs : Fin 4 → ℝ => ‖(dressedCubicKernel lam ψ (xs 0) (xs 1) (xs 2) (xs 3)) ^ 2 -
          (fullDressedHead4 lam u (xs 0) (xs 1) (xs 2) (xs 3)) ^ 2‖) (Measure.pi fun _ : Fin 4 => μ) :=
        (qLaw_pi_integrable_of_continuousOn hl ((hF_c.pow 2).sub (hH_c.pow 2))).norm
      have hle : (∫ xs : Fin 4 → ℝ, ‖(dressedCubicKernel lam ψ (xs 0) (xs 1) (xs 2) (xs 3)) ^ 2 -
            (fullDressedHead4 lam u (xs 0) (xs 1) (xs 2) (xs 3)) ^ 2‖ ∂(Measure.pi fun _ : Fin 4 => μ)) ≤
          ∫ _ : Fin 4 → ℝ, (2 * (B + 1) * δ) ∂(Measure.pi fun _ : Fin 4 => μ) := by
        refine integral_mono_ae hint (integrable_const _) ((qLaw_pi_ae_mem_Icc hl 4).mono fun xs hxs => ?_)
        dsimp only; rw [Real.norm_eq_abs, sq_sub_sq, abs_mul]
        have hsum_bd : |dressedCubicKernel lam ψ (xs 0) (xs 1) (xs 2) (xs 3) +
            fullDressedHead4 lam u (xs 0) (xs 1) (xs 2) (xs 3)| ≤ 2 * (B + 1) := by
          calc _ ≤ |dressedCubicKernel lam ψ (xs 0) (xs 1) (xs 2) (xs 3)| +
                |fullDressedHead4 lam u (xs 0) (xs 1) (xs 2) (xs 3)| := abs_add_le _ _
            _ ≤ (B + 1) + (B + 1) := add_le_add (hFbd xs hxs) (hHbd' xs hxs)
            _ = 2 * (B + 1) := by ring
        exact mul_le_mul hsum_bd (hψ xs hxs) (abs_nonneg _) (by positivity)
      simpa [Measure.pi_univ] using hle
    --Wait: `B + 1 ≤ 2 * B`, so `2 * (B + 1) ≤ 4 * B`! Let's replace `C_lip` with `2 * C_lip` below — no, we can just scale `ε`!
    -- Even cleaner: let's prove for `ε / 2` or define `C_lip` with `B + 1` in the first place!
    have hB1 : B + 1 ≤ 2 * B := by dsimp only [B]; linarith [le_max_right B0 0]
    have htot : (32 * (1 + 2 * (nativeQCumulant_chebRep hl 4).norm + (nativeOmegaRaw_chebRep hl).norm) * (B + 1) +
        16 * (1 - q ^ 4) ^ 3 * (2 * (B + 1))) * δ ≤ 2 * (C_lip * δ) := by
      have h1 := (nativeQCumulant_chebRep hl 4).norm_nonneg hR0
      have h2 := (nativeOmegaRaw_chebRep hl).norm_nonneg hR0
      have hle_coeff : 32 * (1 + 2 * (nativeQCumulant_chebRep hl 4).norm + (nativeOmegaRaw_chebRep hl).norm) * (B + 1) +
          16 * (1 - q ^ 4) ^ 3 * (2 * (B + 1)) ≤ 2 * C_lip := by
        dsimp only [C_lip]
        nlinarith [pow_pos h1mq4 3]
      nlinarith
    have hcd : 2 * (C_lip * δ) ≤ ε := by
      have hδ2 : δ ≤ ε / (2 * C_lip) := min_le_right _ _
      have h2C : 0 < 2 * C_lip := by positivity
      calc 2 * (C_lip * δ) = (2 * C_lip) * δ := by ring
        _ ≤ (2 * C_lip) * (ε / (2 * C_lip)) := mul_le_mul_of_nonneg_left hδ2 h2C.le
        _ = ε := mul_div_cancel₀ ε h2C.ne'
    have hl2_mul : 16 * (1 - q ^ 4) ^ 3 *
        ((∫ xs : Fin 4 → ℝ, (fullDressedHead4 lam u (xs 0) (xs 1) (xs 2) (xs 3)) ^ 2
            ∂(Measure.pi fun _ : Fin 4 => μ)) -
          (∫ xs : Fin 4 → ℝ, (dressedCubicKernel lam ψ (xs 0) (xs 1) (xs 2) (xs 3)) ^ 2
            ∂(Measure.pi fun _ : Fin 4 => μ))) ≤
        16 * (1 - q ^ 4) ^ 3 * (2 * (B + 1) * δ) :=
      mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp hl2_diff).1]) (by positivity)
    dsimp only [q, μ] at *
    linarith [abs_le.mp hform_diff, hl2_mul, hcoerc_ψ, htot, hcd]
  -- Step 2: Apply `WallInverse.kernel_floor hl` to the four `G² = bohrMehlerKernel` factors!
  have hstep2 : kmin ^ 4 * (∑ m : HeadIdx4 h, (u m) ^ 2) ≤
      ∫ xs : Fin 4 → ℝ, (fullDressedHead4 lam u (xs 0) (xs 1) (xs 2) (xs 3)) ^ 2
        ∂(Measure.pi fun _ : Fin 4 => μ) := by
    rw [← evalHead4Real_l2_eq hl u, ← integral_const_mul]
    have hcont_l : ContinuousOn (fun xs : Fin 4 → ℝ => kmin ^ 4 * (evalHead4Real lam u xs) ^ 2)
        (Set.pi Set.univ fun _ : Fin 4 => I) := by
      have hb : Continuous (evalHead4Real lam u) := by
        unfold evalHead4Real orthoBasis4
        exact continuous_finset_sum Finset.univ fun m _ =>
          continuous_const.mul (continuous_finset_prod Finset.univ fun i _ =>
            (orthoQHermite_continuous lam (m.val i)).comp (continuous_apply i))
      exact continuousOn_const.mul (hb.continuousOn.pow 2)
    refine integral_mono_ae (qLaw_pi_integrable_of_continuousOn hl hcont_l)
      (qLaw_pi_integrable_of_continuousOn hl ((fullDressedHead4_continuousOn hl u).pow 2))
      ((qLaw_pi_ae_mem_Icc hl 4).mono fun xs hxs => ?_)
    have hxs4 : (![xs 0, xs 1, xs 2, xs 3] : Fin 4 → ℝ) = xs := by funext i; fin_cases i <;> rfl
    have hGfl : ∀ i j : Fin 4, kmin ≤ (nativeGKernel lam (xs i) (xs j)) ^ 2 := fun i j => by
      rw [nativeGKernel_sq hl (hxs i) (hxs j)]
      exact hkfloor (xs i) (abs_le.mpr (hxs i)) (xs j) (abs_le.mpr (hxs j))
    unfold fullDressedHead4
    dsimp only
    rw [hxs4, show (nativeGKernel lam (xs 0) (xs 1) * nativeGKernel lam (xs 1) (xs 2) *
          nativeGKernel lam (xs 2) (xs 3) * nativeGKernel lam (xs 3) (xs 0) * evalHead4Real lam u xs) ^ 2 =
        ((nativeGKernel lam (xs 0) (xs 1)) ^ 2 * (nativeGKernel lam (xs 1) (xs 2)) ^ 2 *
          (nativeGKernel lam (xs 2) (xs 3)) ^ 2 * (nativeGKernel lam (xs 3) (xs 0)) ^ 2) *
          (evalHead4Real lam u xs) ^ 2 by ring]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have h01 := hGfl 0 1; have h12 := hGfl 1 2; have h23 := hGfl 2 3; have h30 := hGfl 3 0
    have hp1 : kmin ^ 2 ≤ (nativeGKernel lam (xs 0) (xs 1)) ^ 2 * (nativeGKernel lam (xs 1) (xs 2)) ^ 2 := by
      rw [sq]; exact mul_le_mul h01 h12 hkmin.le (sq_nonneg _)
    have hp2 : kmin ^ 2 ≤ (nativeGKernel lam (xs 2) (xs 3)) ^ 2 * (nativeGKernel lam (xs 3) (xs 0)) ^ 2 := by
      rw [sq]; exact mul_le_mul h23 h30 hkmin.le (sq_nonneg _)
    have hp4 : kmin ^ 4 ≤ ((nativeGKernel lam (xs 0) (xs 1)) ^ 2 * (nativeGKernel lam (xs 1) (xs 2)) ^ 2) *
        ((nativeGKernel lam (xs 2) (xs 3)) ^ 2 * (nativeGKernel lam (xs 3) (xs 0)) ^ 2) := by
      rw [show kmin ^ 4 = kmin ^ 2 * kmin ^ 2 by ring]
      exact mul_le_mul hp1 hp2 (sq_nonneg _) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    linarith [hp4]
  have h16pos : 0 ≤ 16 * (1 - q ^ 4) ^ 3 := by positivity
  calc c₀ * ∑ m : HeadIdx4 h, (u m) ^ 2
      = 16 * (1 - q ^ 4) ^ 3 * (kmin ^ 4 * ∑ m : HeadIdx4 h, (u m) ^ 2) := by dsimp only [c₀]; ring
    _ ≤ 16 * (1 - q ^ 4) ^ 3 * (∫ xs : Fin 4 → ℝ, (fullDressedHead4 lam u (xs 0) (xs 1) (xs 2) (xs 3)) ^ 2
          ∂(Measure.pi fun _ : Fin 4 => μ)) := mul_le_mul_of_nonneg_left hstep2 h16pos
    _ ≤ nativeFourTermForm hl 0 (fullDressedHead4 lam u) (fullDressedHead4 lam u) := hstep1

/-! ### 4. Matrix Representation `rawTMat`, `rawTOp`, `cyclicTOp`, and Complex `L²` Coercivity -/

/-- Real matrix entries of `T_{full, θ}` in the orthonormal `q`-Hermite 4-tuple basis `orthoBasis4`. -/
def rawTMat {lam : ℝ} (hl : 0 < lam) (h : ℕ) (θ : ℝ) (m n : HeadIdx4 h) : ℝ :=
  nativeFourTermForm hl θ (fullDressedBasis4 lam m.val) (fullDressedBasis4 lam n.val)

/-- Bilinear evaluation identity: `∑ m, ∑ n, u m * rawTMat hl h θ m n * v n = nativeFourTermForm hl θ χ_u χ_v`. -/
theorem rawTMat_quad_eq {lam : ℝ} (hl : 0 < lam) {h : ℕ} {θ : ℝ} (hθ : 0 ≤ θ)
    (u v : HeadIdx4 h → ℝ) :
    (∑ m : HeadIdx4 h, ∑ n : HeadIdx4 h, u m * rawTMat hl h θ m n * v n) =
      nativeFourTermForm hl θ (fullDressedHead4 lam u) (fullDressedHead4 lam v) := by
  have hFu : fullDressedHead4 lam u =
      fun x₀ x₁ x₂ x₃ => ∑ m : HeadIdx4 h, u m * fullDressedBasis4 lam m.val x₀ x₁ x₂ x₃ := by
    funext x₀ x₁ x₂ x₃; unfold fullDressedHead4 fullDressedBasis4 evalHead4Real
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring
  have hFv : fullDressedHead4 lam v =
      fun x₀ x₁ x₂ x₃ => ∑ n : HeadIdx4 h, v n * fullDressedBasis4 lam n.val x₀ x₁ x₂ x₃ := by
    funext x₀ x₁ x₂ x₃; unfold fullDressedHead4 fullDressedBasis4 evalHead4Real
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ => by ring
  rw [hFu, hFv, nativeFourTermForm_finset_sum_left hl θ Finset.univ
    (fun m x₀ x₁ x₂ x₃ => u m * fullDressedBasis4 lam m.val x₀ x₁ x₂ x₃) _
    (fun m _ => continuousOn_const.mul (fullDressedBasis4_continuousOn hl m.val))
    (continuousOn_finset_sum _ fun n _ => continuousOn_const.mul (fullDressedBasis4_continuousOn hl n.val)) hθ]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [nativeFourTermForm_finset_sum_right hl θ Finset.univ _
    (fun n x₀ x₁ x₂ x₃ => v n * fullDressedBasis4 lam n.val x₀ x₁ x₂ x₃)
    (continuousOn_const.mul (fullDressedBasis4_continuousOn hl m.val))
    (fun n _ => continuousOn_const.mul (fullDressedBasis4_continuousOn hl n.val)) hθ]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [nativeFourTermForm_smul_left hl, nativeFourTermForm_smul_right hl]
  unfold rawTMat; ring

/-- The raw `ℝ`-linear operator `rawTOp hl h θ` on `HeadIdx4 h → ℂ` with real matrix `rawTMat hl h θ`. -/
def rawTOp {lam : ℝ} (hl : 0 < lam) (h : ℕ) (θ : ℝ) : (HeadIdx4 h → ℂ) →ₗ[ℝ] (HeadIdx4 h → ℂ) where
  toFun v m := ∑ n : HeadIdx4 h, (rawTMat hl h θ m n : ℂ) * v n
  map_add' u v := by funext m; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c v := by
    funext m; simp only [Pi.smul_apply, Complex.real_smul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => by ring

/-- The Hermitian-cyclic compressed response operator `P_h T_{full, θ} P_h` on `HeadIdx4 h → ℂ`. -/
def cyclicTOp {lam : ℝ} (hl : 0 < lam) (h : ℕ) (θ : ℝ) : (HeadIdx4 h → ℂ) →ₗ[ℝ] (HeadIdx4 h → ℂ) :=
  (hermCyclicProj h).comp ((rawTOp hl h θ).comp (hermCyclicProj h))

/-- Complex sesquilinear quadratic form identity:
`Re ∑ m, conj (u m) * rawTOp hl h θ u m = nativeFourTermForm hl θ χ_{Re u} χ_{Re u} + nativeFourTermForm hl θ χ_{Im u} χ_{Im u}`. -/
theorem rawTOp_re_quad_eq {lam : ℝ} (hl : 0 < lam) {h : ℕ} {θ : ℝ} (hθ : 0 ≤ θ)
    (u : HeadIdx4 h → ℂ) :
    (∑ m : HeadIdx4 h, conj (u m) * rawTOp hl h θ u m).re =
      nativeFourTermForm hl θ (fullDressedHead4 lam fun m => (u m).re) (fullDressedHead4 lam fun m => (u m).re) +
      nativeFourTermForm hl θ (fullDressedHead4 lam fun m => (u m).im) (fullDressedHead4 lam fun m => (u m).im) := by
  rw [← rawTMat_quad_eq hl hθ, ← rawTMat_quad_eq hl hθ, Complex.re_sum]
  simp only [rawTOp, LinearMap.coe_mk, AddHom.coe_mk, Finset.mul_sum, Complex.re_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- **Uniform head-independent `L²` coercivity of `rawTOp hl h 0` and `cyclicTOp hl h 0`:**
there exists `c₀ > 0` independent of `h` such that for every `h` and `u ∈ HermCyclicHead h`,
`c₀ * ∑ m, ‖u m‖^2 ≤ Re ⟨u, cyclicTOp hl h 0 u⟩`. -/
theorem cyclicTOp_zero_coercive {lam : ℝ} (hl : 0 < lam) :
    ∃ c₀ : ℝ, 0 < c₀ ∧
      (∀ (h : ℕ) (u : HeadIdx4 h → ℂ),
        c₀ * (∑ m : HeadIdx4 h, ‖u m‖ ^ 2) ≤ (∑ m : HeadIdx4 h, conj (u m) * rawTOp hl h 0 u m).re) ∧
      (∀ (h : ℕ) (u : HeadIdx4 h → ℂ), IsHermCyclic h u →
        c₀ * (∑ m : HeadIdx4 h, ‖u m‖ ^ 2) ≤ (∑ m : HeadIdx4 h, conj (u m) * cyclicTOp hl h 0 u m).re) := by
  obtain ⟨c₀, hc₀, hreal⟩ := nativeFourTermForm_zero_head_coercive hl
  have hraw : ∀ (h : ℕ) (u : HeadIdx4 h → ℂ),
      c₀ * (∑ m : HeadIdx4 h, ‖u m‖ ^ 2) ≤ (∑ m : HeadIdx4 h, conj (u m) * rawTOp hl h 0 u m).re := by
    intro h u
    rw [rawTOp_re_quad_eq hl le_rfl u]
    have hre := hreal h (fun m => (u m).re)
    have him := hreal h (fun m => (u m).im)
    have hnorm : (∑ m : HeadIdx4 h, ‖u m‖ ^ 2) =
        (∑ m : HeadIdx4 h, ((u m).re) ^ 2) + (∑ m : HeadIdx4 h, ((u m).im) ^ 2) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [hnorm, mul_add]
    exact add_le_add hre him
  refine ⟨c₀, hc₀, hraw, fun h u hu => ?_⟩
  have hfix : hermCyclicProj h u = u := hermCyclicProj_self_of_mem hu
  have hinner : (∑ m : HeadIdx4 h, conj (u m) * cyclicTOp hl h 0 u m).re =
      (∑ m : HeadIdx4 h, conj (u m) * rawTOp hl h 0 u m).re := by
    rw [Complex.re_sum, Complex.re_sum]
    change realInner4 u (hermCyclicProj h (rawTOp hl h 0 (hermCyclicProj h u))) =
      realInner4 u (rawTOp hl h 0 u)
    rw [hfix, ← hermCyclicProj_realInner_symm, hfix]
  rw [hinner]
  exact hraw h u

end TwelveCactusCoercivityPartB

end SixBirdsBH.Replica.Gravitational.WallChart
