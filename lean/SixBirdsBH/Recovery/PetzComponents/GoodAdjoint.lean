import SixBirdsBH.Recovery.PetzComponents.CompletedRecovery

noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Prediction
open P2OriginalCompletedRecovery

namespace P2OriginalGoodAdjoint

section FiniteAmplitude
variable {R A C : Type*} [Fintype R] [DecidableEq R] [Nonempty R]
  [Fintype A] [DecidableEq A] [Fintype C] [DecidableEq C]

/-- Raw Choi amplitudes, with no normalization/complete-channel premise. -/
def amplitudeKraus (ψ : R → A → C → ℂ) (c : C) : CMatrix A R :=
  fun a r => ψ r a c

/-- Concrete three-sum reversal used to preserve the actual Born/Choi indices. -/
theorem sum_reverse {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]
    (f : I → J → K → ℂ) :
    (∑ i,∑ j,∑ k,f i j k)=(∑ k,∑ j,∑ i,f i j k) := by
  calc
    _=(∑ j,∑ i,∑ k,f i j k) := Finset.sum_comm
    _=(∑ j,∑ k,∑ i,f i j k) := by
      apply Finset.sum_congr rfl
      intro j _
      exact Finset.sum_comm
    _=_ := Finset.sum_comm

/-- Full complex response of the ACTUAL pure Choi source, including its d factor. -/
theorem choi_response_as_raw_kraus (ρ : Density (R × (A × C)))
    (ψ : R → A → C → ℂ)
    (hp : ρ.matrix=Matrix.vecMulVec (fun p => ψ p.1 p.2.1 p.2.2)
      (star (fun p => ψ p.1 p.2.1 p.2.2))) (P : CMatrix R R) :
    encodedOperator (referenceAccess ρ) P=
      (Fintype.card R : ℂ) • krausMap (amplitudeKraus ψ) P := by
  have he (a b : A) :
      (∑ r,∑ s,P r s*(∑ c,ψ r a c*star (ψ s b c)))=
        krausMap (amplitudeKraus ψ) P a b := by
    simp only [krausMap,Matrix.sum_apply,Matrix.mul_apply,
      Matrix.conjTranspose_apply,amplitudeKraus,Finset.mul_sum,Finset.sum_mul]
    rw [sum_reverse (fun (r s : R) (c : C) => P r s*(ψ r a c*star (ψ s b c)))]
    apply Finset.sum_congr rfl
    intro c _
    apply Finset.sum_congr rfl
    intro s _
    apply Finset.sum_congr rfl
    intro r _
    ring
  ext a b
  simp only [encodedOperator,Matrix.smul_apply,Matrix.sum_apply,smul_eq_mul,referenceBlock]
  simp_rw [referenceAccess_entry ρ ψ hp]
  rw [he]

/-- Scaling a rectangular Kraus family earns the complex squared scalar factor. -/
theorem scaled_kraus_map {K : Type*} [Fintype K]
    (M : K → CMatrix R A) (z : ℂ) (Y : CMatrix A A) :
    krausMap (fun k => z • M k) Y=(star z*z) • krausMap M Y := by
  have ht (k : K) : (z • M k)*Y*(z • M k)ᴴ=
      (star z*z) • (M k*Y*(M k)ᴴ) := by
    ext r s
    simp only [Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,
      smul_smul,Matrix.smul_apply,smul_eq_mul] <;> ring
  simp only [krausMap,ht,Finset.smul_sum]

/-- The EXISTING canonical goodRecovery is inverseSqrt times raw amplitude-adjoint. -/
theorem goodRecovery_as_smul (ψ : R → A → C → ℂ) (α : ℝ) (c : C) :
    goodRecovery ψ α c=inverseSqrt α • (amplitudeKraus ψ c)ᴴ := by
  ext r a
  simp only [goodRecovery,amplitudeKraus,Matrix.conjTranspose_apply,
    Matrix.smul_apply,smul_eq_mul]

/-- The good branch's α inverse is derived from actual inverseSqrt normalization. -/
theorem good_map_as_raw_adjoint (ψ : R → A → C → ℂ)
    (α : ℝ) (hα : 0<α) (Y : CMatrix A A) :
    krausMap (goodRecovery ψ α) Y=
      ((α⁻¹ : ℝ) : ℂ) • krausMap (fun c => (amplitudeKraus ψ c)ᴴ) Y := by
  have he : goodRecovery ψ α=(fun c => inverseSqrt α • (amplitudeKraus ψ c)ᴴ) := by
    funext c
    exact goodRecovery_as_smul ψ α c
  rw [he,scaled_kraus_map,inverseSqrt_norm α hα]

/-- Exact dα scaling, before any spectral/coset or recovery assumption. -/
theorem scaled_good_map (ψ : R → A → C → ℂ)
    (α : ℝ) (hα : 0<α) (Y : CMatrix A A) :
    ((Fintype.card R : ℂ)*(α : ℂ)) • krausMap (goodRecovery ψ α) Y=
      (Fintype.card R : ℂ) • krausMap (fun c => (amplitudeKraus ψ c)ᴴ) Y := by
  have ha : (α : ℂ)≠0 := by exact_mod_cast (ne_of_gt hα)
  rw [good_map_as_raw_adjoint ψ α hα,smul_smul]
  simp only [Complex.ofReal_inv,mul_assoc,mul_inv_cancel₀ ha,mul_one]

/-- Full trace-HS adjoint pairing for an arbitrary rectangular Kraus operator list. -/
theorem kraus_hs_pairing {I O K : Type*} [Fintype I] [DecidableEq I]
    [Fintype O] [DecidableEq O] [Fintype K]
    (M : K → CMatrix O I) (P : CMatrix I I) (Y : CMatrix O O) :
    Matrix.trace ((krausMap M P)ᴴ*Y)=
      Matrix.trace (Pᴴ*krausMap (fun k => (M k)ᴴ) Y) := by
  simp only [krausMap,Matrix.conjTranspose_sum,Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose,Matrix.sum_mul,Matrix.mul_sum,Matrix.trace_sum,
    Matrix.mul_assoc]
  apply Finset.sum_congr rfl
  intro k _
  calc
    Matrix.trace (M k*(Pᴴ*((M k)ᴴ*Y)))=
        Matrix.trace ((Pᴴ*((M k)ᴴ*Y))*M k) := Matrix.trace_mul_comm _ _
    _=Matrix.trace (Pᴴ*((M k)ᴴ*(Y*M k))) := by simp only [Matrix.mul_assoc]

/-- Actual pure Choi response determines the scaled good branch as its HS adjoint. -/
theorem pure_choi_good_hs_pairing (ρ : Density (R × (A × C)))
    (ψ : R → A → C → ℂ)
    (hp : ρ.matrix=Matrix.vecMulVec (fun p => ψ p.1 p.2.1 p.2.2)
      (star (fun p => ψ p.1 p.2.1 p.2.2)))
    (α : ℝ) (hα : 0<α) (P : CMatrix R R) (Y : CMatrix A A) :
    Matrix.trace ((encodedOperator (referenceAccess ρ) P)ᴴ*Y)=
      Matrix.trace (Pᴴ*(((Fintype.card R : ℂ)*(α : ℂ)) •
        krausMap (goodRecovery ψ α) Y)) := by
  rw [choi_response_as_raw_kraus ρ ψ hp,scaled_good_map ψ α hα]
  simp only [Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,Matrix.trace_smul]
  rw [kraus_hs_pairing]
  simp

end FiniteAmplitude

section ActualOriginal
variable {D F Z : Type*} [Fintype D] [DecidableEq D]
  [Fintype F] [DecidableEq F] [Fintype Z] [DecidableEq Z]
  {n : Nat} {order : ClassicalWires D F Z ≃ Fin n}

/-- ALL original complex logical/access matrices; actual chosen source witness and α. -/
theorem original_good_hs_pairing (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (P : CMatrix (Basis D) _)
    (Y : CMatrix (Basis (Selected (accessSet (order:=order) c J))) _) :
    Matrix.trace ((krausMap (accessEncodingChannel S c J).op P)ᴴ*Y)=
      Matrix.trace (Pᴴ*(((Fintype.card (Basis D) : ℂ)*(originalAlpha S c J : ℂ)) •
        krausMap (goodRecovery (fun r a t => originalKet S c J (r,(a,t)))
          (originalAlpha S c J)) Y)) := by
  classical
  rw [← accessEncodingChannel_response]
  exact pure_choi_good_hs_pairing (coherentScheduleState S c J)
    (fun r a t => originalKet S c J (r,(a,t))) (originalKet_matrix S c J)
    (originalAlpha S c J) (originalAlpha_pos S c J) P Y

/-- Nondegenerate full complex trace pairing earns an actual MATRIX adjoint identity. -/
theorem original_scaled_good_is_actual_adjoint
    (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z))
    (Y : CMatrix (Basis (Selected (accessSet (order:=order) c J))) _) :
    ((Fintype.card (Basis D) : ℂ)*(originalAlpha S c J : ℂ)) •
      krausMap (goodRecovery (fun r a t => originalKet S c J (r,(a,t)))
        (originalAlpha S c J)) Y=
      krausMap (fun k => ((accessEncodingChannel S c J).op k)ᴴ) Y := by
  classical
  apply Matrix.ext_iff_trace_mul_left.mpr
  intro X
  have hg := original_good_hs_pairing S c J Xᴴ Y
  have ha := kraus_hs_pairing (accessEncodingChannel S c J).op Xᴴ Y
  simpa only [Matrix.conjTranspose_conjTranspose] using hg.symm.trans ha

/-- The actual coefficient dα is nonzero, including empty wire registers. -/
theorem original_coefficient_ne_zero (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) :
    (Fintype.card (Basis D) : ℂ)*(originalAlpha S c J : ℂ)≠0 := by
  apply mul_ne_zero
  · exact_mod_cast Fintype.card_ne_zero
  · exact_mod_cast (ne_of_gt (originalAlpha_pos S c J))

/-- The actual original good branch equals the SCALED canonical Kraus HS adjoint. -/
theorem original_good_is_scaled_actual_adjoint
    (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z))
    (Y : CMatrix (Basis (Selected (accessSet (order:=order) c J))) _) :
    krausMap (goodRecovery (fun r a t => originalKet S c J (r,(a,t)))
      (originalAlpha S c J)) Y=
      ((Fintype.card (Basis D) : ℂ)*(originalAlpha S c J : ℂ))⁻¹ •
        krausMap (fun k => ((accessEncodingChannel S c J).op k)ᴴ) Y := by
  classical
  have h := congrArg
    (fun Q => ((Fintype.card (Basis D) : ℂ)*(originalAlpha S c J : ℂ))⁻¹ • Q)
    (original_scaled_good_is_actual_adjoint S c J Y)
  simpa only [smul_smul,inv_mul_cancel₀ (original_coefficient_ne_zero S c J),one_smul] using h

/-- COMPLETE actual uniform CPTP map, now with earned actual N-adjoint good term. -/
theorem original_completed_map_actual_adjoint
    (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z))
    (Y : CMatrix (Basis (Selected (accessSet (order:=order) c J))) _) :
    krausMap (originalCompletedFamily S c J).op Y=
      ((Fintype.card (Basis D) : ℂ)*(originalAlpha S c J : ℂ))⁻¹ •
        krausMap (fun k => ((accessEncodingChannel S c J).op k)ᴴ) Y+
      Matrix.trace ((1-originalSupport S c J)*Y) • (maximallyMixed (Basis D)).matrix := by
  classical
  rw [original_completed_map,original_good_is_scaled_actual_adjoint]

/-- Actual support trace k=α inverse; no supplied rank/spectral/source assumption. -/
theorem original_support_trace (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) :
    Matrix.trace (originalSupport S c J)=(((originalAlpha S c J)⁻¹ : ℝ) : ℂ) := by
  classical
  simp only [originalSupport,accessSupport,Matrix.trace_smul,
    (accessMarginal (coherentScheduleState S c J)).trace_one,Complex.real_smul,smul_eq_mul,mul_one]

end ActualOriginal
end P2OriginalGoodAdjoint

#print axioms P2OriginalGoodAdjoint.amplitudeKraus
#print axioms P2OriginalGoodAdjoint.sum_reverse
#print axioms P2OriginalGoodAdjoint.choi_response_as_raw_kraus
#print axioms P2OriginalGoodAdjoint.scaled_kraus_map
#print axioms P2OriginalGoodAdjoint.goodRecovery_as_smul
#print axioms P2OriginalGoodAdjoint.good_map_as_raw_adjoint
#print axioms P2OriginalGoodAdjoint.scaled_good_map
#print axioms P2OriginalGoodAdjoint.kraus_hs_pairing
#print axioms P2OriginalGoodAdjoint.pure_choi_good_hs_pairing
#print axioms P2OriginalGoodAdjoint.original_good_hs_pairing
#print axioms P2OriginalGoodAdjoint.original_scaled_good_is_actual_adjoint
#print axioms P2OriginalGoodAdjoint.original_coefficient_ne_zero
#print axioms P2OriginalGoodAdjoint.original_good_is_scaled_actual_adjoint
#print axioms P2OriginalGoodAdjoint.original_completed_map_actual_adjoint
#print axioms P2OriginalGoodAdjoint.original_support_trace
