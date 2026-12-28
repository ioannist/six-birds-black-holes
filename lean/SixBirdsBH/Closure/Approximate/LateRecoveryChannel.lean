import SixBirdsBH.Closure.Approximate.PurificationOverlap
import SixBirdsBH.Closure.Translation.RecoveryTolerance
import SixBirdsBH.Recovery.PhysicalChannels
import SixBirdsBH.Replica.Scrambling.Decoupling

/-! A finite complete recovery channel on an accessible purification.
The inaccessible reference and complement keep their original tensor factors. -/
noncomputable section
open scoped BigOperators Matrix Kronecker MatrixOrder ComplexOrder

namespace SixBirdsBH.Closure.Approximate.LateRecoveryChannel
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
open SixBirdsBH.Replica.Scrambling PurificationOverlap

variable {R A C G : Type} [Fintype R] [DecidableEq R] [Nonempty R]
  [Fintype A] [DecidableEq A] [Fintype C] [DecidableEq C] [Fintype G] [DecidableEq G]

private theorem transpose_isometry (U : Matrix.unitaryGroup A ℂ) : IsEncoding U.valᵀ := by
  change (U.valᴴ)ᵀ * U.valᵀ = 1
  rw [← Matrix.transpose_mul,
    show U.val*U.valᴴ = 1 from U.property.2,Matrix.transpose_one]

/-- Apply the aligning unitary in the physical amplitude convention, then
trace precisely the private output factor of the declared layout. -/
def polarDecoder (chart : A ≃ R × G) (U : Matrix.unitaryGroup A ℂ) : KrausFamily A R (Unit × G) :=
  (isometryFamily U.valᵀ (transpose_isometry U)).comp (traceFamily chart)

omit [Nonempty R] in
theorem polar_decoder_entry (chart : A ≃ R × G) (U : Matrix.unitaryGroup A ℂ)
    (g : G) (r : R) (a : A) : (polarDecoder chart U).op ((),g) r a = U.val a (chart.symm (r,g)) := by
  change (∑ i, (if chart i = (r,g) then (1:ℂ) else 0)*U.val a i) = _
  simp [Equiv.apply_eq_iff_eq_symm_apply,ite_mul]

omit [Nonempty R] in
private theorem reference_complement_gram (ρ : Density (R × (A × C))) (v : R × (A × C) → ℂ)
    (hv : ρ.matrix = Matrix.vecMulVec v (star v)) :
    let W : CMatrix A (R × C) := fun a rc => star (v (rc.1,(a,rc.2)))
    Wᴴ*W = (complementJoint ρ).matrix := by
  intro W
  ext ⟨r,c⟩ ⟨s,d⟩
  rw [complementJoint_entry ρ (fun r a c => v (r,(a,c))) hv]
  simp [W,Matrix.mul_apply,Matrix.conjTranspose_apply]

omit [DecidableEq R] [Nonempty R] in
private theorem bellCoefficient_real :
    (((Real.sqrt (Fintype.card R : ℝ))⁻¹ : ℝ) : ℂ) = bellCoefficient R := by
  rw [Complex.ofReal_inv,bellCoefficient]

private theorem bellCoefficient_star : star (bellCoefficient R) = bellCoefficient R := by
  rw [← bellCoefficient_real,Complex.star_def,Complex.conj_ofReal]

private theorem mixed_tensor_root (σ : Density C) :
    CFC.sqrt ((maximallyMixed R).tensor σ).matrix =
      bellCoefficient R • ((1 : CMatrix R R) ⊗ₖ CFC.sqrt σ.matrix) := by
  let β := ((Real.sqrt (Fintype.card R : ℝ))⁻¹ : ℝ)
  let S := CFC.sqrt σ.matrix
  let P := (maximallyMixed R).tensor σ
  have hβ : (β : ℂ) = bellCoefficient R := bellCoefficient_real
  have hpsd : (bellCoefficient R • ((1 : CMatrix R R) ⊗ₖ S)).PosSemidef := by
    rw [← hβ]
    change (β • ((1 : CMatrix R R) ⊗ₖ S)).PosSemidef
    exact (Matrix.PosSemidef.one.kronecker (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _))).smul
      (by dsimp [β]; positivity)
  apply (CFC.sqrt_eq_iff _ _ P.positive.nonneg hpsd.nonneg).mpr
  simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul,← Matrix.mul_kronecker_mul,Matrix.one_mul]
  rw [show S*S = σ.matrix from CFC.sqrt_mul_sqrt_self _ σ.positive.nonneg]
  have he := bellCoefficient_sq R
  rw [starRingEnd_apply,bellCoefficient_star] at he
  rw [he,← Matrix.smul_kronecker]
  change (((Fintype.card R : ℂ)⁻¹ • (1 : CMatrix R R)) ⊗ₖ σ.matrix) = P.matrix
  rw [Matrix.smul_one_eq_diagonal]
  rfl

private theorem bell_score_sum {J : Type} [Fintype J] (T : CMatrix (R × R) J) :
    (Matrix.trace ((bellDensity R).matrix*(T*Tᴴ))).re =
      ∑ j, ‖(Tᴴ *ᵥ bellKet R) j‖^2 := by
  let v := bellKet R
  change (Matrix.trace (Matrix.vecMulVec v (star v)*(T*Tᴴ))).re = _
  rw [Matrix.vecMulVec_mul,Matrix.trace_vecMulVec,dotProduct_comm,← Matrix.vecMul_vecMul,
    ← Matrix.dotProduct_mulVec]
  have he : star (Tᴴ *ᵥ v) = star v ᵥ* T := by rw [Matrix.star_mulVec,Matrix.conjTranspose_conjTranspose]
  rw [← he]
  simp only [dotProduct,Complex.re_sum,Pi.star_apply,Complex.star_def,
    ← Complex.normSq_eq_conj_mul_self,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
  rfl

private theorem sqrt_entries_normalized (σ : Density C) :
    (∑ p : C×C, ‖CFC.sqrt σ.matrix p.1 p.2‖^2) = 1 := by
  let S := CFC.sqrt σ.matrix
  have hS : Sᴴ = S := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg σ.matrix)).isHermitian.eq
  have ht := congrArg Complex.re (congrArg Matrix.trace (CFC.sqrt_mul_sqrt_self _ σ.positive.nonneg))
  change (Matrix.trace (S*S)).re = _ at ht
  rw [σ.trace_one,Complex.one_re,← hS] at ht
  nth_rw 1 [hS] at ht
  simpa only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
    Complex.re_sum,Complex.star_def,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq,
    Fintype.sum_prod_type] using ht

private theorem projection_at_embedded (chart : A ≃ R×G) (f : C → G) (hf : Function.Injective f)
    (U : Matrix.unitaryGroup A ℂ) (v : R × (A×C) → ℂ) (D : CMatrix (R×C) (R×C))
    (hU : let W : CMatrix A (R×C) := fun a rc => star (v (rc.1,(a,rc.2)))
      U.valᴴ * W = basisEncoding (fun rc : R×C => chart.symm (rc.1,f rc.2)) * D) (c d : C) :
    ((decodedAmplitude (polarDecoder chart U) (fun r a c => v (r,(a,c))))ᴴ *ᵥ bellKet R) (((),f c),d) =
      bellCoefficient R * ∑ r : R, D (r,c) (r,d) := by
  have he : Function.Injective (fun rc : R×C => chart.symm (rc.1,f rc.2)) := by
    intro x y he
    have h := chart.symm.injective he
    exact Prod.ext (congrArg (fun p : R×G => p.1) h) (hf (congrArg (fun p : R×G => p.2) h))
  have hentry (r : R) :
      star (∑ a, U.val a (chart.symm (r,f c)) * v (r,(a,d))) = D (r,c) (r,d) := by
    have h := congrArg (fun M : CMatrix A (R×C) => M (chart.symm (r,f c)) (r,d)) hU
    dsimp only at h
    rw [basisEncoding_mul_at _ he D (r,c) (r,d)] at h
    simpa only [Matrix.mul_apply,Matrix.conjTranspose_apply,star_sum,star_mul,mul_comm] using h
  simp only [Matrix.mulVec,dotProduct,Matrix.conjTranspose_apply,decodedAmplitude,Fintype.sum_prod_type,
    polar_decoder_entry,bellKet,mul_ite,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,if_true]
  simp_rw [hentry]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact mul_comm _ _

private theorem aligned_purification_pairing (σ : Density C) (D : CMatrix (R×C) (R×C)) :
    (Matrix.trace (CFC.sqrt ((maximallyMixed R).tensor σ).matrix*D)).re =
      (∑ p : C×C, star ((CFC.sqrt σ.matrix) p.1 p.2) *
        (bellCoefficient R * ∑ r : R, D (r,p.1) (r,p.2))).re := by
  let S := CFC.sqrt σ.matrix
  have hS : Sᴴ = S := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg σ.matrix)).isHermitian.eq
  have he (c d : C) : star (S c d) = S d c := by
    simpa only [Matrix.conjTranspose_apply] using congrArg (fun M : CMatrix C C => M d c) hS
  rw [mixed_tensor_root]
  congr 1
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.smul_apply,
    Matrix.kronecker_apply,Matrix.one_apply,ite_mul,one_mul,zero_mul,smul_eq_mul,mul_ite,mul_zero]
  have hr (r : R) (d : C) :
      (∑ q : R, ∑ c : C, if r=q then bellCoefficient R*S d c*D (q,c) (r,d) else 0) =
        ∑ c : C, (bellCoefficient R*S d c)*D (r,c) (r,d) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro c _
    simp
  change (∑ r : R, ∑ d : C, ∑ q : R, ∑ c : C,
      if r=q then bellCoefficient R*S d c*D (q,c) (r,d) else 0) =
    ∑ c : C, ∑ d : C, star (S c d) * (bellCoefficient R * ∑ r : R, D (r,c) (r,d))
  simp_rw [hr]
  calc
    _ = ∑ r : R, ∑ c : C, ∑ d : C, (bellCoefficient R*S d c)*D (r,c) (r,d) :=
      Finset.sum_congr rfl fun r _ => Finset.sum_comm
    _ = ∑ c : C, ∑ r : R, ∑ d : C, (bellCoefficient R*S d c)*D (r,c) (r,d) := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro c _
      rw [Finset.sum_comm]
      simp_rw [he,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d _
      apply Finset.sum_congr rfl
      intro r _
      ring

set_option maxHeartbeats 1000000 in
/-- An actual accessible-only unitary and trace channel recover the Bell
state with the squared overlap bound, including singular source marginals. -/
theorem decoupling_to_bell_fidelity (chart : A ≃ R×G) (f : C → G) (hf : Function.Injective f)
    (ρ : Density (R × (A×C))) (hp : HasPureKet ρ) (σ : Density C) (x : ℝ)
    (hx : x ≤ 2) (hd : traceNorm ((complementJoint ρ).matrix-((maximallyMixed R).tensor σ).matrix) ≤ x) :
    ∃ U : Matrix.unitaryGroup A ℂ, (1-x/2)^2 ≤
      (Matrix.trace ((bellDensity R).matrix*
        (((polarDecoder chart U).withReference R).apply (referenceAccess ρ)).matrix)).re := by
  obtain ⟨v,hv⟩ := hp
  let W : CMatrix A (R×C) := fun a rc => star (v (rc.1,(a,rc.2)))
  let D := CFC.sqrt (complementJoint ρ).matrix
  let e (rc : R×C) := chart.symm (rc.1,f rc.2)
  have he : Function.Injective e := by
    intro a b h
    have h' := chart.symm.injective h
    exact Prod.ext (congrArg (fun p : R×G => p.1) h') (hf (congrArg (fun p : R×G => p.2) h'))
  obtain ⟨U,hU⟩ := rectangular_purifier_alignment e he W
  rw [reference_complement_gram ρ v hv] at hU
  let T := decodedAmplitude (polarDecoder chart U) (fun r a c => v (r,(a,c)))
  let y := Tᴴ *ᵥ bellKet R
  let S := CFC.sqrt σ.matrix
  let score := (Matrix.trace ((bellDensity R).matrix*
        (((polarDecoder chart U).withReference R).apply (referenceAccess ρ)).matrix)).re
  have hscore : score = ∑ p, ‖y p‖^2 := by
    have hT : T*Tᴴ = (((polarDecoder chart U).withReference R).apply (referenceAccess ρ)).matrix :=
      decodedAmplitude_gram _ ρ _ hv
    unfold score
    rw [← hT,bell_score_sum]
  have hpair := canonical_overlap_lower (complementJoint ρ) ((maximallyMixed R).tensor σ)
  rw [aligned_purification_pairing σ D] at hpair
  have hy (c d : C) : y (((),f c),d) = bellCoefficient R * ∑ r : R, D (r,c) (r,d) :=
    projection_at_embedded chart f hf U v D hU c d
  simp_rw [← hy] at hpair
  have hread : 1-x/2 ≤ (∑ p : C×C, star (S p.1 p.2)*y (((),f p.1),p.2)).re := by
    exact (by linarith : 1-x/2 ≤ 1 - traceNorm ((complementJoint ρ).matrix-((maximallyMixed R).tensor σ).matrix)/2).trans hpair
  have hbound : 1-x/2 ≤ ∑ p : C×C, ‖S p.1 p.2‖ * ‖y (((),f p.1),p.2)‖ := by
    refine hread.trans ?_
    rw [Complex.re_sum]
    exact Finset.sum_le_sum fun p _ => (Complex.re_le_norm _).trans_eq (by simp)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (C×C))
    (fun p => ‖S p.1 p.2‖) (fun p => ‖y (((),f p.1),p.2)‖)
  rw [sqrt_entries_normalized σ,one_mul] at hcs
  refine ⟨U, (pow_le_pow_left₀ (by linarith : 0 ≤ 1-x/2) hbound 2).trans (hcs.trans ?_)⟩
  change (∑ p : C×C, ‖y (((),f p.1),p.2)‖^2) ≤ score
  rw [hscore]
  let g (p : C×C) := (((),f p.1),p.2)
  have hg : Function.Injective g := fun a b he =>
    Prod.ext (hf (congrArg (fun p => p.1.2) he)) (congrArg (fun p : (Unit×G)×C => p.2) he)
  let e' : C×C ↪ (Unit×G)×C := ⟨g,hg⟩
  have hinj : (∑ p ∈ Finset.univ.map e', ‖y p‖^2) = ∑ p : C×C, ‖y (g p)‖^2 := by
    rw [Finset.sum_map]
    rfl
  change (∑ p : C×C, ‖y (g p)‖^2) ≤ _
  rw [← hinj]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)

#print axioms decoupling_to_bell_fidelity

end SixBirdsBH.Closure.Approximate.LateRecoveryChannel
