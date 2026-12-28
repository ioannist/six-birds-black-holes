import SixBirdsBH.Limits.Hiddenness.HaarProjectionCycles

/-!
# Physical Cut Partial-Permutation Contractions and Actual `frameHaar` Purity Moments (A3.3b Module 2)

Defines the partial-permutation operator `cutPermMatrix cut τ` that permutes the retained
`Basis R`-coordinates by `τ : Equiv.Perm (Fin 4)` and leaves the traced-out `Basis B`-coordinates
fixed (using `cutBasisEquiv cut : Basis W ≃ Basis R × Basis B`), and proves:
1. Universal marginal contraction: for any `σ : Density (Basis W)` and `τ : Equiv.Perm (Fin 4)`,
   `Matrix.trace (cutPermMatrix cut τ * tensorPower 4 σ.matrix) = Matrix.trace (copyPermMatrix τ * tensorPower 4 σ_R.matrix)`
   where `σ_R = (σ.reindex (cutBasisEquiv cut)).marginalRight`.
2. Pointwise purity identities at `τ₁ = classRep .trans2 = (0 1)` and `τ₂ = classRep .dbl2 = (0 1)(2 3)`:
   - `trace_cutPerm_trans2_density`: `Tr(T_{τ₁} σ^{\otimes 4}) = (cutPurity cut σ : ℂ)`;
   - `trace_cutPerm_dbl2_density`: `Tr(T_{τ₂} σ^{\otimes 4}) = ((cutPurity cut σ : ℂ) ^ 2)`.
3. Exact copy-permutation contraction formula:
   `trace_cutPerm_mul_copyPerm`:
   `Tr(T_τ P_σ) = (|Basis R| : ℂ) ^ cycleCount4 (τ * σ) * (|Basis B| : ℂ) ^ cycleCount4 σ`.
4. Exact actual `frameHaar` transport on `M = HS.toMatrix (haarAverage (W := W) 4 (densityPower4s 1 ρ))`:
   - `haarIntegral_cutPurity_eq_trace`:
     `(∫ U, cutPurity cut (ρ.encode U.val _) ∂frameHaar : ℂ) = Tr(T_{τ₁} M)`,
     also matching `inner ℝ (cutSwapPadded cut 1 1) (haarAverage 4 (densityPower4s 1 ρ))`;
   - `haarIntegral_cutPurity_sq_eq_trace`:
     `(∫ U, (cutPurity cut (ρ.encode U.val _)) ^ 2 ∂frameHaar : ℂ) = Tr(T_{τ₂} M)`,
     also matching `inner ℝ (cutSwapPadded cut 1 2) (haarAverage 4 (densityPower4s 1 ρ))`.
-/

noncomputable section

namespace SixBirdsBH.Limits.Hiddenness.HaarVariance

open Matrix SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Replica.Scrambling
open SixBirdsBH.Limits.Hiddenness.NativeGapMomentReturn
open SixBirdsBH.Limits.Hiddenness.HaarCommutant
open MeasureTheory
open scoped Matrix BigOperators

local instance haarCutMatrixMeasurable {I : Type*} [Fintype I] [DecidableEq I] :
    MeasurableSpace (Matrix I I ℂ) := borel _
local instance haarCutMatrixBorel {I : Type*} [Fintype I] [DecidableEq I] :
    BorelSpace (Matrix I I ℂ) := ⟨rfl⟩
local instance haarCutUnitaryCompact {I : Type*} [Fintype I] [DecidableEq I] :
    CompactSpace (Matrix.unitaryGroup I ℂ) := matrixUnitary_compact
local instance haarCutFrameHaarProb {I : Type*} [Fintype I] [DecidableEq I] :
    IsProbabilityMeasure (frameHaar (I := I)) := isProbabilityMeasure_frameHaar

section CutContraction

variable {W R B : Type} [Fintype W] [DecidableEq W]
  [Fintype R] [DecidableEq R] [Fintype B] [DecidableEq B]

/-- Equivalence splitting `Fin 4 → Basis W` into `(Fin 4 → Basis R) × (Fin 4 → Basis B)`
via the physical cut `cutBasisEquiv cut`. -/
def cutTupleEquiv (cut : W ≃ R ⊕ B) :
    (Fin 4 → Basis W) ≃ (Fin 4 → Basis R) × (Fin 4 → Basis B) where
  toFun f := (fun a => (cutBasisEquiv cut (f a)).1, fun a => (cutBasisEquiv cut (f a)).2)
  invFun p := fun a => (cutBasisEquiv cut).symm (p.1 a, p.2 a)
  left_inv f := funext fun a => by simp
  right_inv p := by rcases p with ⟨r, b⟩; ext a <;> simp

/-- Partial copy-permutation matrix `T_τ` permuting the retained `R`-subsystem by `τ`
and leaving the traced-out `B`-subsystem fixed. -/
def cutPermMatrix (cut : W ≃ R ⊕ B) (τ : Equiv.Perm (Fin 4)) :
    CMatrix (Fin 4 → Basis W) (Fin 4 → Basis W) :=
  fun i j =>
    if (fun a => (cutBasisEquiv cut (i a)).1) = (fun a => (cutBasisEquiv cut (j (τ.symm a))).1) ∧
       (fun a => (cutBasisEquiv cut (i a)).2) = (fun a => (cutBasisEquiv cut (j a)).2)
    then 1 else 0

/-- Exact factorization of `Tr(T_τ * P_σ)` into the `R`- and `B`-subsystem cycle counts:
`Tr(T_τ * P_σ) = a^{c(τ * σ)} * b^{c(σ)}`. -/
theorem trace_cutPerm_mul_copyPerm (cut : W ≃ R ⊕ B) (τ σ : Equiv.Perm (Fin 4)) :
    Matrix.trace (cutPermMatrix cut τ * copyPermMatrix (I := Basis W) σ) =
      (Fintype.card (Basis R) : ℂ) ^ cycleCount4 (τ * σ) *
      (Fintype.card (Basis B) : ℂ) ^ cycleCount4 σ := by
  have hdiag : ∀ i : Fin 4 → Basis W,
      (cutPermMatrix cut τ * copyPermMatrix (I := Basis W) σ) i i =
        cutPermMatrix cut τ i (i ∘ σ.symm) := fun i => by
    simp only [Matrix.mul_apply, copyPermMatrix]
    simp [Finset.sum_ite_eq']
  have htr : Matrix.trace (cutPermMatrix cut τ * copyPermMatrix (I := Basis W) σ) =
      ∑ p : (Fin 4 → Basis R) × (Fin 4 → Basis B),
        copyPermMatrix (I := Basis R) (τ * σ) p.1 p.1 *
        copyPermMatrix (I := Basis B) σ p.2 p.2 := by
    simp only [Matrix.trace, Matrix.diag_apply]
    simp_rw [hdiag]
    refine Fintype.sum_equiv (cutTupleEquiv cut) _ _ fun i => ?_
    simp only [cutPermMatrix, copyPermMatrix, cutTupleEquiv, Equiv.coe_fn_mk, Function.comp_apply]
    have hsym : ∀ a : Fin 4, σ.symm (τ.symm a) = (τ * σ).symm a := fun a => by
      apply (τ * σ).injective
      simp [Equiv.Perm.mul_apply]
    have hcomp : (fun a => (cutBasisEquiv cut (i (σ.symm (τ.symm a)))).1) =
        (fun a => (cutBasisEquiv cut (i a)).1) ∘ (τ * σ).symm :=
      funext fun a => by rw [Function.comp_apply, hsym a]
    have hcompB : (fun a => (cutBasisEquiv cut (i (σ.symm a))).2) =
        (fun a => (cutBasisEquiv cut (i a)).2) ∘ σ.symm := rfl
    simp only [hcomp, hcompB]
    by_cases h1 : (fun a => (cutBasisEquiv cut (i a)).1) =
        (fun a => (cutBasisEquiv cut (i a)).1) ∘ (τ * σ).symm
    · by_cases h2 : (fun a => (cutBasisEquiv cut (i a)).2) =
          (fun a => (cutBasisEquiv cut (i a)).2) ∘ σ.symm
      · rw [if_pos ⟨h1, h2⟩, if_pos h1, if_pos h2, mul_one]
      · rw [if_neg (fun h => h2 h.2), if_pos h1, if_neg h2, mul_zero]
    · rw [if_neg (fun h => h1 h.1), if_neg h1, zero_mul]
  rw [htr, Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  change Matrix.trace (copyPermMatrix (I := Basis R) (τ * σ)) *
      Matrix.trace (copyPermMatrix (I := Basis B) σ) = _
  rw [trace_copyPerm, trace_copyPerm]

/-- Universal marginal contraction: for any `M : CMatrix (Basis W) (Basis W)` and
`τ : Equiv.Perm (Fin 4)`, tracing `T_τ` against `M^{\otimes 4}` equals tracing `P_τ` against
`(partialTraceRight (M.submatrix e.symm e.symm))^{\otimes 4}`. -/
theorem trace_cutPerm_mul_tensorPower (cut : W ≃ R ⊕ B) (τ : Equiv.Perm (Fin 4))
    (M : CMatrix (Basis W) (Basis W)) :
    Matrix.trace (cutPermMatrix cut τ * tensorPower 4 M) =
      Matrix.trace (copyPermMatrix (I := Basis R) τ *
        tensorPower 4 (partialTraceRight (M.submatrix (cutBasisEquiv cut).symm
          (cutBasisEquiv cut).symm))) := by
  let e := cutBasisEquiv cut
  have hrow : ∀ i : Fin 4 → Basis W,
      (cutPermMatrix cut τ * tensorPower 4 M) i i =
        ∏ a : Fin 4, M (e.symm ((e (i (τ a))).1, (e (i a)).2)) (i a) := fun i => by
    let r₀ : Fin 4 → Basis W := fun a => e.symm ((e (i (τ a))).1, (e (i a)).2)
    have hcond : ∀ r : Fin 4 → Basis W,
        ((fun a => (cutBasisEquiv cut (i a)).1) = (fun a => (cutBasisEquiv cut (r (τ.symm a))).1) ∧
         (fun a => (cutBasisEquiv cut (i a)).2) = (fun a => (cutBasisEquiv cut (r a)).2)) ↔ r = r₀ := fun r => by
      constructor
      · rintro ⟨h1, h2⟩
        funext a
        apply e.injective
        apply Prod.ext
        · have h1a := congrFun h1 (τ a)
          simpa [r₀, e] using h1a.symm
        · have h2a := congrFun h2 a
          simpa [r₀, e] using h2a.symm
      · rintro rfl
        exact ⟨funext fun a => by simp [r₀, e], funext fun a => by simp [r₀, e]⟩
    simp only [Matrix.mul_apply, cutPermMatrix]
    simp_rw [hcond]
    simp [Finset.sum_ite_eq', tensorPower, r₀, e]
  rw [trace_copyPerm_mul_tensorPower_eq]
  simp only [Matrix.trace, Matrix.diag_apply]
  simp_rw [hrow]
  rw [Fintype.sum_equiv (cutTupleEquiv cut) _
    (fun p : (Fin 4 → Basis R) × (Fin 4 → Basis B) =>
      ∏ a : Fin 4, M (e.symm (p.1 (τ a), p.2 a)) (e.symm (p.1 a, p.2 a)))
    (fun i => Finset.prod_congr rfl fun a _ => by
      simp [cutTupleEquiv, e])]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hpt : (∑ b : Fin 4 → Basis B,
      ∏ a : Fin 4, M (e.symm (r (τ a), b a)) (e.symm (r a, b a))) =
      ∏ a : Fin 4, ∑ x : Basis B, M (e.symm (r (τ a), x)) (e.symm (r a, x)) :=
    (Fintype.prod_sum (fun (a : Fin 4) (x : Basis B) =>
      M (e.symm (r (τ a), x)) (e.symm (r a, x)))).symm
  rw [hpt]
  refine Finset.prod_congr rfl fun a _ => rfl

private theorem trace_sq_eq_purity_complex {I : Type*} [Fintype I] [DecidableEq I]
    (σ : Density I) :
    Matrix.trace (σ.matrix * σ.matrix) = (purity σ : ℂ) := by
  have hconj : star (Matrix.trace (σ.matrix * σ.matrix)) = Matrix.trace (σ.matrix * σ.matrix) := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, σ.positive.1.eq]
  have him : (Matrix.trace (σ.matrix * σ.matrix)).im = 0 := by
    have h := congrArg Complex.im hconj
    simp only [Complex.star_def, Complex.conj_im] at h
    linarith
  exact Complex.ext rfl (by simp [him])

/-- Pointwise first-moment purity contraction: `Tr(T_{(0 1)} * σ^{\otimes 4}) = cutPurity cut σ`. -/
theorem trace_cutPerm_trans2_density (cut : W ≃ R ⊕ B) (σ : Density (Basis W)) :
    Matrix.trace (cutPermMatrix cut (classRep .trans2) * tensorPower 4 σ.matrix) =
      (cutPurity cut σ : ℂ) := by
  rw [trace_cutPerm_mul_tensorPower, trace_copyPerm_classRep_mul_tensorPower]
  let σR : Density (Basis R) := (σ.reindex (cutBasisEquiv cut)).marginalRight
  change Matrix.trace (σR.matrix * σR.matrix) * (Matrix.trace σR.matrix) ^ 2 = (purity σR : ℂ)
  rw [σR.trace_one, one_pow, mul_one, trace_sq_eq_purity_complex]

/-- Pointwise second-moment purity contraction:
`Tr(T_{(0 1)(2 3)} * σ^{\otimes 4}) = (cutPurity cut σ)^2`. -/
theorem trace_cutPerm_dbl2_density (cut : W ≃ R ⊕ B) (σ : Density (Basis W)) :
    Matrix.trace (cutPermMatrix cut (classRep .dbl2) * tensorPower 4 σ.matrix) =
      (cutPurity cut σ : ℂ) ^ 2 := by
  rw [trace_cutPerm_mul_tensorPower, trace_copyPerm_classRep_mul_tensorPower]
  let σR : Density (Basis R) := (σ.reindex (cutBasisEquiv cut)).marginalRight
  change (Matrix.trace (σR.matrix * σR.matrix)) ^ 2 = (purity σR : ℂ) ^ 2
  rw [trace_sq_eq_purity_complex]

/-- Actual `frameHaar` first purity moment equals `Tr(T_{(0 1)} * M)` and matches
`inner ℝ (cutSwapPadded cut 1 1) (haarAverage 4 (densityPower4s 1 ρ))`. -/
theorem haarIntegral_cutPurity_eq_trace (cut : W ≃ R ⊕ B) (ρ : Density (Basis W)) :
    ((∫ U : Matrix.unitaryGroup (Basis W) ℂ,
        cutPurity cut (ρ.encode U.val (Matrix.mem_unitaryGroup_iff'.mp U.property)) ∂frameHaar : ℝ) : ℂ) =
      Matrix.trace (cutPermMatrix cut (classRep .trans2) *
        HS.toMatrix (haarAverage (W := W) 4 (densityPower4s 1 ρ))) := by
  let v4 : KMomentSpace W 4 := densityPower4s 1 ρ
  change _ = Matrix.trace (cutPermMatrix cut (classRep .trans2) *
      HS.toMatrix (haarAverage (W := W) 4 v4))
  rw [trace_mul_haarAverage (W := W) (cutPermMatrix cut (classRep .trans2)) v4]
  have hpt : ∀ U : Matrix.unitaryGroup (Basis W) ℂ,
      Matrix.trace (cutPermMatrix cut (classRep .trans2) *
        HS.toMatrix (kCopyAction 4 U.val (Matrix.mem_unitaryGroup_iff'.mp U.property) v4)) =
        (cutPurity cut (ρ.encode U.val (Matrix.mem_unitaryGroup_iff'.mp U.property)) : ℂ) := by
    intro U
    have hU : IsEncoding U.val := Matrix.mem_unitaryGroup_iff'.mp U.property
    have hact : kCopyAction 4 U.val hU v4 = densityPower4s 1 (ρ.encode U.val hU) :=
      kCopyAction_densityPower4s 1 U.val hU ρ
    rw [hact, toMatrix_densityPower4s_one, trace_cutPerm_trans2_density]
  rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hpt)]
  have hint_real : Integrable (fun U : Matrix.unitaryGroup (Basis W) ℂ =>
      cutPurity cut (ρ.encode U.val (Matrix.mem_unitaryGroup_iff'.mp U.property))) frameHaar := by
    have heq : (fun U : Matrix.unitaryGroup (Basis W) ℂ =>
        cutPurity cut (ρ.encode U.val (Matrix.mem_unitaryGroup_iff'.mp U.property))) =
        fun U => inner ℝ (cutSwapPadded cut 1 1)
          (kCopyAction 4 U.val (Matrix.mem_unitaryGroup_iff'.mp U.property)
            (densityPower4s 1 ρ)) := by
      funext U
      have hact : kCopyAction 4 U.val (Matrix.mem_unitaryGroup_iff'.mp U.property)
          (densityPower4s 1 ρ) =
          densityPower4s 1 (ρ.encode U.val (Matrix.mem_unitaryGroup_iff'.mp U.property)) :=
        kCopyAction_densityPower4s 1 U.val (Matrix.mem_unitaryGroup_iff'.mp U.property) ρ
      rw [hact, cutSwapPadded_inner_densityPower4s cut 1 1 (by decide), pow_one]
    rw [heq]
    exact ((innerSL ℝ (cutSwapPadded cut 1 1)).continuous.comp
      (kCopyAction_unitary_continuous 4 _)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  exact (Complex.ofRealCLM.integral_comp_comm hint_real).symm

/-- Actual `frameHaar` second purity moment equals `Tr(T_{(0 1)(2 3)} * M)` and matches
`inner ℝ (cutSwapPadded cut 1 2) (haarAverage 4 (densityPower4s 1 ρ))`. -/
theorem haarIntegral_cutPurity_sq_eq_trace (cut : W ≃ R ⊕ B) (ρ : Density (Basis W)) :
    ((∫ U : Matrix.unitaryGroup (Basis W) ℂ,
        (cutPurity cut (ρ.encode U.val (Matrix.mem_unitaryGroup_iff'.mp U.property))) ^ 2
          ∂frameHaar : ℝ) : ℂ) =
      Matrix.trace (cutPermMatrix cut (classRep .dbl2) *
        HS.toMatrix (haarAverage (W := W) 4 (densityPower4s 1 ρ))) := by
  let v4 : KMomentSpace W 4 := densityPower4s 1 ρ
  change _ = Matrix.trace (cutPermMatrix cut (classRep .dbl2) *
      HS.toMatrix (haarAverage (W := W) 4 v4))
  rw [trace_mul_haarAverage (W := W) (cutPermMatrix cut (classRep .dbl2)) v4]
  have hpt : ∀ U : Matrix.unitaryGroup (Basis W) ℂ,
      Matrix.trace (cutPermMatrix cut (classRep .dbl2) *
        HS.toMatrix (kCopyAction 4 U.val (Matrix.mem_unitaryGroup_iff'.mp U.property) v4)) =
        ((cutPurity cut (ρ.encode U.val (Matrix.mem_unitaryGroup_iff'.mp U.property))) ^ 2 : ℝ) := by
    intro U
    have hU : IsEncoding U.val := Matrix.mem_unitaryGroup_iff'.mp U.property
    have hact : kCopyAction 4 U.val hU v4 = densityPower4s 1 (ρ.encode U.val hU) :=
      kCopyAction_densityPower4s 1 U.val hU ρ
    rw [hact, toMatrix_densityPower4s_one, trace_cutPerm_dbl2_density]
    push_cast; rfl
  rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hpt)]
  have hint_real : Integrable (fun U : Matrix.unitaryGroup (Basis W) ℂ =>
      (cutPurity cut (ρ.encode U.val (Matrix.mem_unitaryGroup_iff'.mp U.property))) ^ 2) frameHaar := by
    have heq : (fun U : Matrix.unitaryGroup (Basis W) ℂ =>
        (cutPurity cut (ρ.encode U.val (Matrix.mem_unitaryGroup_iff'.mp U.property))) ^ 2) =
        fun U => inner ℝ (cutSwapPadded cut 1 2)
          (kCopyAction 4 U.val (Matrix.mem_unitaryGroup_iff'.mp U.property)
            (densityPower4s 1 ρ)) := by
      funext U
      have hact : kCopyAction 4 U.val (Matrix.mem_unitaryGroup_iff'.mp U.property)
          (densityPower4s 1 ρ) =
          densityPower4s 1 (ρ.encode U.val (Matrix.mem_unitaryGroup_iff'.mp U.property)) :=
        kCopyAction_densityPower4s 1 U.val (Matrix.mem_unitaryGroup_iff'.mp U.property) ρ
      rw [hact, cutSwapPadded_inner_densityPower4s cut 1 2 (by decide)]
    rw [heq]
    exact ((innerSL ℝ (cutSwapPadded cut 1 2)).continuous.comp
      (kCopyAction_unitary_continuous 4 _)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  exact (Complex.ofRealCLM.integral_comp_comm hint_real).symm

/-- Direct tie-in with `NativeGapMomentReturn.cutSwapPadded`: the `cutPermMatrix` trace on
`haarAverage 4 (densityPower4s 1 ρ)` agrees with `inner ℝ (cutSwapPadded cut 1 m) (haarAverage ...)`
for `m = 1` and `m = 2`. -/
theorem cutSwapPadded_haarAverage_eq_trace_cutPerm (cut : W ≃ R ⊕ B) (ρ : Density (Basis W)) :
    ((inner ℝ (cutSwapPadded cut 1 1) (haarAverage (W := W) 4 (densityPower4s 1 ρ)) : ℝ) : ℂ) =
      Matrix.trace (cutPermMatrix cut (classRep .trans2) *
        HS.toMatrix (haarAverage (W := W) 4 (densityPower4s 1 ρ))) ∧
    ((inner ℝ (cutSwapPadded cut 1 2) (haarAverage (W := W) 4 (densityPower4s 1 ρ)) : ℝ) : ℂ) =
      Matrix.trace (cutPermMatrix cut (classRep .dbl2) *
        HS.toMatrix (haarAverage (W := W) 4 (densityPower4s 1 ρ))) := by
  have hint := kCopyAction_unitary_integrable (W := W) 4 (densityPower4s 1 ρ)
  constructor
  · rw [← haarIntegral_cutPurity_eq_trace]
    congr 1
    have hcomm := (innerSL ℝ (cutSwapPadded cut 1 1)).integral_comp_comm hint
    change (innerSL ℝ (cutSwapPadded cut 1 1)) (haarAverage (W := W) 4 (densityPower4s 1 ρ)) = _
    rw [haarAverage, ← hcomm]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
    change inner ℝ (cutSwapPadded cut 1 1)
      (kCopyAction 4 U.val (Matrix.mem_unitaryGroup_iff'.mp U.property) (densityPower4s 1 ρ)) = _
    have hact : kCopyAction 4 U.val (Matrix.mem_unitaryGroup_iff'.mp U.property)
        (densityPower4s 1 ρ) =
        densityPower4s 1 (ρ.encode U.val (Matrix.mem_unitaryGroup_iff'.mp U.property)) :=
      kCopyAction_densityPower4s 1 U.val (Matrix.mem_unitaryGroup_iff'.mp U.property) ρ
    rw [hact, cutSwapPadded_inner_densityPower4s cut 1 1 (by decide), pow_one]
  · rw [← haarIntegral_cutPurity_sq_eq_trace]
    congr 1
    have hcomm := (innerSL ℝ (cutSwapPadded cut 1 2)).integral_comp_comm hint
    change (innerSL ℝ (cutSwapPadded cut 1 2)) (haarAverage (W := W) 4 (densityPower4s 1 ρ)) = _
    rw [haarAverage, ← hcomm]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
    change inner ℝ (cutSwapPadded cut 1 2)
      (kCopyAction 4 U.val (Matrix.mem_unitaryGroup_iff'.mp U.property) (densityPower4s 1 ρ)) = _
    have hact : kCopyAction 4 U.val (Matrix.mem_unitaryGroup_iff'.mp U.property)
        (densityPower4s 1 ρ) =
        densityPower4s 1 (ρ.encode U.val (Matrix.mem_unitaryGroup_iff'.mp U.property)) :=
      kCopyAction_densityPower4s 1 U.val (Matrix.mem_unitaryGroup_iff'.mp U.property) ρ
    rw [hact, cutSwapPadded_inner_densityPower4s cut 1 2 (by decide)]

end CutContraction

end SixBirdsBH.Limits.Hiddenness.HaarVariance
