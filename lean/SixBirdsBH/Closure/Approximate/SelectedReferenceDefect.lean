import SixBirdsBH.Closure.Approximate.SelectedReferencePurity
import SixBirdsBH.Limits.PurityProfileBound

/-! Trace distance to the maximally mixed joint reference and selected
subsystem. The squared trace-distance tail is obtained from its own purity
excess, with the dimension of that joint subsystem. -/
noncomputable section
open scoped BigOperators Matrix MatrixOrder ComplexOrder Kronecker Matrix.Norms.L2Operator

namespace SixBirdsBH.Closure.Approximate.SelectedReferenceDefect
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Prediction
open SixBirdsBH.Limits.NativeMomentPurity SixBirdsBH.Limits.EarlyClassical
open SixBirdsBH.Limits.NativeWordSource SixBirdsBH.Limits.NativePurityLower
open SixBirdsBH.Limits.UniformPurity
open SixBirdsBH.Replica.Scrambling NativeLaw SelectedNativeHistory SelectedReferencePurity

private theorem traceNorm_sq_le_trace_gram {I : Type*} [Fintype I] [DecidableEq I]
    (X : CMatrix I I) :
    traceNorm X ^ 2 ≤ (Fintype.card I : ℝ) * (Matrix.trace (Xᴴ * X)).re := by
  let P := CFC.abs X
  have hP : P.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.abs_nonneg X)
  have hgram : Pᴴ * P = Xᴴ * X := by
    rw [hP.1.eq, ← pow_two]
    exact CFC.abs_sq X
  have hs : (∑ i, (P i i).re)^2 ≤ (Fintype.card I : ℝ) * ∑ i, (P i i).re^2 := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : I => (1 : ℝ))
      (fun i => (P i i).re)
  have hd : (∑ i, (P i i).re^2) ≤ (Matrix.trace (Pᴴ * P)).re := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum,
      Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    apply Finset.sum_le_sum
    intro i _
    have hsingle := Finset.single_le_sum (f := fun j : I =>
        (P j i).re * (P j i).re - (-(P j i).im) * (P j i).im)
      (fun j _ => by nlinarith [sq_nonneg (P j i).re, sq_nonneg (P j i).im]) (Finset.mem_univ i)
    exact (by nlinarith [sq_nonneg (P i i).im] : (P i i).re ^ 2 ≤
      (P i i).re * (P i i).re - (-(P i i).im) * (P i i).im).trans hsingle
  change P.trace.re ^ 2 ≤ _
  conv_lhs => simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum]
  exact hs.trans (mul_le_mul_of_nonneg_left (hgram ▸ hd) (by positivity))

private theorem centered_gram_trace {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    (ρ : Density I) :
    let X := ρ.matrix - (maximallyMixed I).matrix
    (Matrix.trace (Xᴴ * X)).re = purity ρ - 1/(Fintype.card I : ℝ) := by
  intro X
  have hX : Xᴴ = X := by
    unfold X
    rw [Matrix.conjTranspose_sub,ρ.positive.isHermitian.eq,(maximallyMixed I).positive.isHermitian.eq]
  have hscalar : (maximallyMixed I).matrix = (Fintype.card I : ℂ)⁻¹ • (1 : CMatrix I I) := by
    rw [Matrix.smul_one_eq_diagonal]
    rfl
  have h₁ : Matrix.trace (ρ.matrix * (maximallyMixed I).matrix) = (Fintype.card I : ℂ)⁻¹ := by
    rw [hscalar,Matrix.mul_smul,Matrix.mul_one,Matrix.trace_smul,ρ.trace_one,smul_eq_mul,mul_one]
  have h₂ : Matrix.trace ((maximallyMixed I).matrix * ρ.matrix) = (Fintype.card I : ℂ)⁻¹ := by
    rw [Matrix.trace_mul_comm,h₁]
  rw [hX]
  unfold X purity
  rw [Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,Matrix.trace_sub,Matrix.trace_sub,Matrix.trace_sub,
    h₁,h₂]
  simp only [Complex.sub_re,← Complex.ofReal_natCast,← Complex.ofReal_inv,Complex.ofReal_re,one_div]
  have hm := maximallyMixed_purity I
  unfold purity at hm
  linarith

theorem mixed_defect_traceNorm_sq_le {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    (ρ : Density I) :
    traceNorm (ρ.matrix - (maximallyMixed I).matrix)^2 ≤
      (Fintype.card I : ℝ) * (purity ρ - 1/(Fintype.card I : ℝ)) := by
  have h := traceNorm_sq_le_trace_gram (ρ.matrix - (maximallyMixed I).matrix)
  exact (centered_gram_trace ρ) ▸ h

/-- A rank-one binary test gains at most half the trace norm over the
maximally mixed input. The factor one half uses the normalized difference. -/
theorem pure_effect_trace_defect {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    (ρ P : Density I) (hP : HasPureKet P) :
    (Matrix.trace (P.matrix * ρ.matrix)).re ≤
      1/(Fintype.card I : ℝ) + traceNorm (ρ.matrix - (maximallyMixed I).matrix)/2 := by
  let X := ρ.matrix - (maximallyMixed I).matrix
  let S : CMatrix I I := (2 : ℂ) • P.matrix - 1
  have hS : Sᴴ = S := by
    change ((2 : ℂ) • P.matrix - 1)ᴴ = _
    simp [S,Matrix.conjTranspose_smul,P.positive.isHermitian.eq]
  have hid : S*S = 1 := by
    have hidP := hP.idempotent
    dsimp only [S]
    rw [Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,
      Matrix.mul_one,Matrix.one_mul,Matrix.one_mul,hidP,smul_smul]
    module
  let U : Matrix.unitaryGroup I ℂ := ⟨S,Matrix.mem_unitaryGroup_iff'.mpr (by
    change Sᴴ*S=1
    rw [hS,hid])⟩
  have hnorm : ‖S‖ ≤ 1 := matrix_unitary_norm_le_one U
  have hbound := (trace_pair_le_traceNorm S X).trans
    (mul_le_of_le_one_left (traceNorm_nonneg_all X) hnorm)
  have hmix : Matrix.trace (P.matrix * (maximallyMixed I).matrix) = (Fintype.card I : ℂ)⁻¹ := by
    have he : (maximallyMixed I).matrix = (Fintype.card I : ℂ)⁻¹ • (1 : CMatrix I I) := by
      rw [Matrix.smul_one_eq_diagonal]
      rfl
    rw [he,Matrix.mul_smul,Matrix.mul_one,Matrix.trace_smul,P.trace_one,smul_eq_mul,mul_one]
  have hX : Matrix.trace X = 0 := by
    change (Matrix.trace (ρ.matrix - (maximallyMixed I).matrix)) = 0
    rw [Matrix.trace_sub,ρ.trace_one,(maximallyMixed I).trace_one,sub_self]
  change (Matrix.trace (((2 : ℂ) • P.matrix - 1) * X)).re ≤ traceNorm X at hbound
  rw [Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul,Matrix.trace_sub,Matrix.trace_smul,
    hX,sub_zero] at hbound
  dsimp only [X] at hbound
  rw [Matrix.mul_sub,Matrix.trace_sub,hmix] at hbound
  simp only [smul_eq_mul,Complex.mul_re,Complex.sub_re,
    show (2 : ℂ).re = 2 by norm_num, show (2 : ℂ).im = 0 by norm_num,
    zero_mul,sub_zero,← Complex.ofReal_natCast,← Complex.ofReal_inv,Complex.ofReal_re] at hbound
  simp only [one_div]
  linarith only [hbound]

variable {Z R H : Type*} [Fintype Z] [DecidableEq Z] [Fintype R] [DecidableEq R]
  [Fintype H] [DecidableEq H] {n : ℕ}

def referenceTraceDefect (order : Physical Z ≃ Fin (n+1)) {L : ℕ}
    (x : History order L) (t : ℕ) (cut : Physical Z ≃ R ⊕ H) (f : QCatalog) : ℝ :=
  traceNorm ((referenceMarginal order x t cut f).matrix -
    (maximallyMixed (Basis (Fin 1) × Basis R)).matrix)

/-- The Markov estimate on the actual finite law for any fixed physical
subset, using its full joint reference density. -/
theorem selected_reference_closed_tail (order : Physical Z ≃ Fin (n+1))
    (q : Physical Z) {η : ℝ} (net : SelectedNet (Physical Z) η)
    (t : ℕ) (ht : 0 < t) (cut : Physical Z ≃ R ⊕ H) (f : QCatalog) {z : ℝ} (hz : 0 < z) :
    let m : ℝ := Fintype.card (Basis (Fin 1) × Basis R)
    eventMass (selectedLaw order q net) (fun x => z ≤ referenceTraceDefect order x t cut f) ≤
      m*(invariantPurity (Fintype.card (Basis H)) (Fintype.card (Basis R)) 2 + 4*η - 1/m)/z^2 := by
  intro m
  have hm : 0 < m := by
    change (0 : ℝ) < Fintype.card (Basis (Fin 1) × Basis R)
    exact_mod_cast Fintype.card_pos
  let ν := selectedLaw order q net
  let X (x : History order (commonLength net.length (n+1))) :=
    purity (referenceMarginal order x t cut f) - 1/m
  let B := invariantPurity (Fintype.card (Basis H)) (Fintype.card (Basis R)) 2 + 4*η - 1/m
  have hpos x : 0 ≤ X x := by
    apply sub_nonneg.mpr
    simpa only [one_div] using inv_card_le_purity (referenceMarginal order x t cut f)
  have hmean : ∑ x, ν.mass x * X x ≤ B := by
    simp only [X,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,ν.total,one_mul,B]
    exact sub_le_sub_right (selected_reference_purity_mean order q net t ht cut f) _
  have hb := SixBirdsBH.Limits.PurityProfileBound.finite_union_markov ν
    (fun x (_ : Unit) => X x) (fun _ => B) (fun x _ => hpos x) (fun _ => hmean)
    (z^2/m) (by positivity)
  have htail : eventMass ν (fun x => z^2/m ≤ X x) ≤ B/(z^2/m) := by
    simpa [SixBirdsBH.Limits.PurityProfileBound.eventMass,eventMass] using hb
  refine (eventMass_mono ν _ _ ?_).trans (htail.trans_eq ?_)
  · intro x hx
    have hs := pow_le_pow_left₀ hz.le hx 2
    have hd := mixed_defect_traceNorm_sq_le (referenceMarginal order x t cut f)
    exact (div_le_iff₀ hm).mpr (by simpa only [mul_comm] using hs.trans hd)
  · rw [div_div_eq_mul_div, mul_comm B m]

theorem selected_reference_defect_tail (order : Physical Z ≃ Fin (n+1))
    (q : Physical Z) {η : ℝ} (net : SelectedNet (Physical Z) η)
    (t : ℕ) (ht : 0 < t) (cut : Physical Z ≃ R ⊕ H) (f : QCatalog) {z : ℝ} (hz : 0 < z) :
    let m : ℝ := Fintype.card (Basis (Fin 1) × Basis R)
    eventMass (selectedLaw order q net) (fun x => z < referenceTraceDefect order x t cut f) ≤
      m*(invariantPurity (Fintype.card (Basis H)) (Fintype.card (Basis R)) 2 + 4*η - 1/m)/z^2 :=
  (eventMass_mono _ _ _ (fun _ hx => hx.le)).trans
    (selected_reference_closed_tail order q net t ht cut f hz)

private def traceReference {E C : Type*} [Fintype E] [Fintype C] (ρ : Density (E × C)) : Density C :=
  (ρ.reindex (Equiv.prodComm E C)).marginalRight

/-- The complement defect compares with the product of the mixed reference
and the actual complement marginal. -/
def complementDefect {E C : Type*} [Fintype E] [DecidableEq E] [Nonempty E] [Fintype C]
    (ρ : Density (E × C)) : CMatrix (E × C) (E × C) :=
  ρ.matrix - ((maximallyMixed E).tensor (traceReference ρ)).matrix

private theorem mixed_reference_cross_trace {E C : Type*} [Fintype E] [DecidableEq E]
    [Nonempty E] [Fintype C] (ρ : Density (E × C)) :
    Matrix.trace (ρ.matrix * ((maximallyMixed E).tensor (traceReference ρ)).matrix) =
      (Fintype.card E : ℂ)⁻¹ * Matrix.trace ((traceReference ρ).matrix * (traceReference ρ).matrix) := by
  let σ := traceReference ρ
  let r : ℂ := (Fintype.card E : ℂ)⁻¹
  have h (e f : E) (i j : C) : ((maximallyMixed E).tensor σ).matrix (e,i) (f,j) =
      if e = f then r * σ.matrix i j else 0 := by
    change (maximallyMixed E).matrix e f * σ.matrix i j = _
    simp [maximallyMixed,Matrix.diagonal_apply,r,ite_mul]
  have hr (e : E) (i : C) :
      (∑ f : E, ∑ j : C, ρ.matrix (e,i) (f,j) * ((maximallyMixed E).tensor σ).matrix (f,j) (e,i)) =
        ∑ j : C, ρ.matrix (e,i) (e,j) * (r*σ.matrix j i) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    simp [h,mul_ite]
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Fintype.sum_prod_type]
  change (∑ e : E, ∑ i : C, ∑ f : E, ∑ j : C,
      ρ.matrix (e,i) (f,j) * ((maximallyMixed E).tensor σ).matrix (f,j) (e,i)) =
    r * (∑ i : C, ∑ j : C, σ.matrix i j * σ.matrix j i)
  simp_rw [hr]
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  change ∑ e, ρ.matrix (e,i) (e,j) * (r*σ.matrix j i) =
    r*((∑ e, ρ.matrix (e,i) (e,j))*σ.matrix j i)
  rw [← Finset.sum_mul]
  ring

private theorem complement_defect_gram {E C : Type*} [Fintype E] [DecidableEq E] [Nonempty E]
    [Fintype C] (ρ : Density (E × C)) :
    (Matrix.trace ((complementDefect ρ)ᴴ * complementDefect ρ)).re =
      purity ρ - (Fintype.card E : ℝ)⁻¹ * purity (traceReference ρ) := by
  let σ := traceReference ρ
  let P := ((maximallyMixed E).tensor σ).matrix
  have hp : Matrix.trace (P*P) =
      (Fintype.card E : ℂ)⁻¹ * Matrix.trace (σ.matrix * σ.matrix) := by
    change Matrix.trace (((maximallyMixed E).matrix ⊗ₖ σ.matrix) *
      ((maximallyMixed E).matrix ⊗ₖ σ.matrix)) = _
    rw [← Matrix.mul_kronecker_mul,Matrix.trace_kronecker]
    congr 1
    have hmix : (maximallyMixed E).matrix = (Fintype.card E : ℂ)⁻¹ • (1 : CMatrix E E) := by
      rw [Matrix.smul_one_eq_diagonal]
      rfl
    nth_rw 1 [hmix]
    rw [Matrix.smul_mul,Matrix.one_mul, Matrix.trace_smul, (maximallyMixed E).trace_one,smul_eq_mul,mul_one]
  have hc : Matrix.trace (ρ.matrix*P) = (Fintype.card E : ℂ)⁻¹ * Matrix.trace (σ.matrix*σ.matrix) :=
    mixed_reference_cross_trace ρ
  have hX : (complementDefect ρ)ᴴ = complementDefect ρ := by
    unfold complementDefect
    rw [Matrix.conjTranspose_sub,ρ.positive.isHermitian.eq,
      ((maximallyMixed E).tensor (traceReference ρ)).positive.isHermitian.eq]
  rw [hX]
  change (Matrix.trace ((ρ.matrix-P)*(ρ.matrix-P))).re =
    purity ρ - (Fintype.card E : ℝ)⁻¹ * purity σ
  rw [Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,Matrix.trace_sub,Matrix.trace_sub,Matrix.trace_sub,
    Matrix.trace_mul_comm P ρ.matrix, hc,hp]
  simp only [purity,Complex.sub_re,← Complex.ofReal_natCast,← Complex.ofReal_inv,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  ring

private theorem trace_reference_cut {W E : Type*} [Fintype W] [DecidableEq W]
    [Fintype E] (cut : W ≃ R ⊕ H) (ρ : Density (Basis W × E)) :
    traceReference ((ρ.reindex (referenceCut cut)).marginalRight) =
      (ρ.marginalRight.reindex (cutBasisEquiv cut)).marginalRight := by
  apply SixBirdsBH.Evaporation.density_ext
  ext a b
  simp only [traceReference,Density.marginalRight,Density.reindex,partialTraceRight,Matrix.submatrix_apply]
  rw [Finset.sum_comm]
  rfl

/-- Full trace norm of the actual reference/complement defect at a cut
whose first factor gives the accessible physical wires. -/
def referenceDecouplingDist (order : Physical Z ≃ Fin (n+1)) {L : ℕ}
    (x : History order L) (t : ℕ) (cut : Physical Z ≃ R ⊕ H) (f : QCatalog) : ℝ :=
  traceNorm (complementDefect (referenceMarginal order x t (cut.trans (Equiv.sumComm R H)) f))

private theorem invariant_decoupling_energy_le (a b : ℝ) (ha : 1 ≤ a) (hN : 1 < a*b) :
    invariantPurity a b 2 - (1/2)*invariantPurity b a 2 ≤ 3/(4*a) := by
  have hden : 0 < a^2*b^2-1 := by nlinarith [sq_nonneg (a*b-1)]
  have ha0 : 0 < a := by linarith
  have hdiff : invariantPurity a b 2 - (1/2)*invariantPurity b a 2 =
      (3/4)*(a*(b^2-1)/(a^2*b^2-1)) := by
    unfold invariantPurity
    rw [mul_comm (b^2) (a^2)]
    field_simp [hden.ne']
    ring
  rw [hdiff,show 3/(4*a) = (3/4)*(1/a) by ring]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [div_le_div_iff₀ hden ha0]
  nlinarith [sq_nonneg (a-1)]

local instance : Nonempty (Physical Z) := ⟨.inl 0⟩
local instance : MeasurableSpace (CMatrix (Basis (Physical Z)) (Basis (Physical Z))) := borel _

/-- The full reference/complement trace defect on the original finite
selected word law. Its moment error uses the centered observable. -/
theorem selected_reference_decoupling_tail (order : Physical Z ≃ Fin (n+1))
    (q : Physical Z) {η : ℝ} (net : SelectedNet (Physical Z) η)
    (t : ℕ) (ht : 0 < t) (cut : Physical Z ≃ R ⊕ H) (f : QCatalog) {z : ℝ} (hz : 0 < z) :
    let a : ℝ := Fintype.card (Basis R)
    let b : ℝ := Fintype.card (Basis H)
    eventMass (selectedLaw order q net) (fun x => z < referenceDecouplingDist order x t cut f) ≤
      ((3/2)*(b/a) + 6*b*η)/z^2 := by
  intro a b
  let ν := selectedLaw order q net
  let ρ := quantumScheduleInitial (D:=Fin 1) (Z:=Z) f
  let U (x : History order (commonLength net.length (n+1))) : Matrix.unitaryGroup (Basis (Physical Z)) ℂ :=
    ⟨(nativeSampledSchedule order x).prefixMatrix t,
      Matrix.mem_unitaryGroup_iff'.mpr ((nativeSampledSchedule order x).prefix_isometry t)⟩
  let D (x : History order (commonLength net.length (n+1))) := referenceDecouplingDist order x t cut f
  let X (x : History order (commonLength net.length (n+1))) := encodedDecouplingEnergy cut ρ.marginalRight (U x)
  have hcard : Fintype.card (Basis (Fin 1) × Basis H) = 2*Fintype.card (Basis H) := by
    norm_num [Basis,Qubit,Fintype.card_prod]
  have hpoint x : D x ^ 2 ≤ 2*b*X x := by
    let opp := cut.trans (Equiv.sumComm R H)
    let σ := referenceMarginal order x t opp f
    have h := traceNorm_sq_le_trace_gram (complementDefect σ)
    rw [complement_defect_gram,hcard] at h
    have h₁ : purity σ = encodedCutPurity cut ρ.marginalRight (U x) := by
      change purity (((physicalEvolution ρ (U x).val (U x).property.1).reindex
        (referenceCut opp)).marginalRight) = _
      have hc : opp.trans (Equiv.sumComm H R) = cut := by ext w <;> simp [opp]
      rw [reference_cut_purity opp ρ (quantumScheduleInitial_pure f) (U x),hc]
    have h₂ : purity (traceReference σ) = encodedCutPurity opp ρ.marginalRight (U x) := by
      change purity (traceReference (((physicalEvolution ρ (U x).val (U x).property.1).reindex
        (referenceCut opp)).marginalRight)) = _
      rw [trace_reference_cut,physicalEvolution_marginal]
      rfl
    rw [h₁,h₂] at h
    simpa [D, X, σ, referenceDecouplingDist, encodedDecouplingEnergy, b, Basis, Qubit] using h
  have hρ : purity ρ.marginalRight = 1/2 := by
    simpa [ρ,Basis,Qubit] using quantum_original_physical_purity (D:=Fin 1) (Z:=Z) f
  let V := nativeGramWordUnitary net.length net.word ∘ net.select
  have hUV u : U (selectedHistory order q net u) = V u := by
    apply Subtype.ext
    exact padded_history_matrix order q net.length net.word (net.select u) t ht
  have ha : 1 ≤ a := by
    change (1:ℝ) ≤ (Fintype.card (Basis R) : ℝ)
    exact_mod_cast (show (1:ℕ) ≤ Fintype.card (Basis R) from Nat.succ_le_iff.mpr Fintype.card_pos)
  have hN : 1 < a*b := by
    rw [← cut_dimension_mul cut]
    exact_mod_cast Fintype.one_lt_card (α:=Basis (Physical Z))
  have hmean : ∑ x, ν.mass x * X x ≤ 3/(4*a)+3*η := by
    rw [selected_law_average order q net X]
    simp only [X,hUV]
    exact (selected_decoupling_energy_mean cut ρ.marginalRight hρ V
      ((measurable_of_countable _).comp net.measurable_select) net.close).trans
      (add_le_add_left (invariant_decoupling_energy_le a b ha hN) _)
  have hm : ∑ x,ν.mass x * D x^2 ≤ (3/2)*(b/a)+6*b*η := by
    calc
      _ ≤ ∑ x,ν.mass x * (2*b*X x) := Finset.sum_le_sum (fun x _ =>
        mul_le_mul_of_nonneg_left (hpoint x) (ν.nonneg x))
      _ = 2*b*(∑ x,ν.mass x * X x) := by rw [Finset.mul_sum]; congr 1; funext; ring
      _ ≤ 2*b*(3/(4*a)+3*η) := mul_le_mul_of_nonneg_left hmean (by positivity)
      _ = _ := by ring
  have ht := SixBirdsBH.Limits.PurityProfileBound.finite_union_markov ν
    (fun x (_ : Unit) => D x^2) (fun _ => (3/2)*(b/a)+6*b*η)
    (fun x _ => sq_nonneg _) (fun _ => hm) (z^2) (by positivity)
  refine (eventMass_mono ν _ (fun x => z^2 ≤ D x^2) ?_).trans ?_
  · intro x hx
    exact pow_le_pow_left₀ hz.le hx.le 2
  · simpa [SixBirdsBH.Limits.PurityProfileBound.eventMass,eventMass] using ht

#print axioms mixed_defect_traceNorm_sq_le
#print axioms pure_effect_trace_defect
#print axioms selected_reference_closed_tail
#print axioms selected_reference_defect_tail
#print axioms selected_reference_decoupling_tail

end SixBirdsBH.Closure.Approximate.SelectedReferenceDefect
