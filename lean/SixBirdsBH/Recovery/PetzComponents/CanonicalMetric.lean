import SixBirdsBH.Adequacy.PhysicalTangent
import SixBirdsBH.Evaporation.StabilizerExpansion
import SixBirdsBH.Evaporation.Formation
import Mathlib.Tactic

noncomputable section
open scoped BigOperators Matrix Kronecker InnerProductSpace
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Prediction
open SixBirdsBH.Recovery SixBirdsBH.Adequacy

namespace P2OriginalCanonicalMetric

section MatrixPreparation
variable {I O T G : Type*} [Fintype I] [DecidableEq I]
  [Fintype O] [DecidableEq O] [Fintype T] [DecidableEq T] [Fintype G]

/-- Orthogonality is earned from actual computational basis-state entries. -/
theorem basis_state_hs_trace (t u : T) :
    Matrix.trace ((basisState t).matrixᴴ*(basisState u).matrix)=
      if t=u then (1 : ℂ) else 0 := by
  by_cases he : t=u
  · subst u
    simp [basisState,Density.pure,Matrix.vecMulVec,Matrix.trace,Matrix.diag,
      Matrix.mul_apply,Matrix.conjTranspose_apply,apply_ite,ite_mul,mul_ite]
  · simp [basisState,Density.pure,Matrix.vecMulVec,Matrix.trace,Matrix.diag,
      Matrix.mul_apply,Matrix.conjTranspose_apply,apply_ite,ite_mul,mul_ite,he,Ne.symm he]

/-- All complex logical matrices, including off-diagonal coherences.
The rectangular preparation is the canonical appendBasisFamily, not an assumed isometry. -/
theorem append_basis_cross_hs_trace (e : I ≃ (O × T)) (t u : T)
    (P Q : CMatrix O O) :
    Matrix.trace ((krausMap (appendBasisFamily e t).op P)ᴴ*
      krausMap (appendBasisFamily e u).op Q)=
      if t=u then Matrix.trace (Pᴴ*Q) else 0 := by
  rw [appendBasisFamily_map,appendBasisFamily_map]
  change Matrix.trace ((relocate e.symm (P ⊗ₖ (basisState t).matrix))ᴴ*
    relocate e.symm (Q ⊗ₖ (basisState u).matrix))= _
  rw [← relocate_adjoint,← relocate_mul,relocate_trace,
    Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,
    Matrix.trace_kronecker,basis_state_hs_trace]
  by_cases he : t=u <;> simp [he]

/-- Finite matrix bilinearity, immediately consumed by the actual formation sum. -/
theorem scaled_sum_hs_trace (c : ℂ) (P Q : G → CMatrix I I) :
    Matrix.trace ((c • ∑ g,P g)ᴴ*(c • ∑ h,Q h))=
      (star c*c)*(∑ g,∑ h,Matrix.trace ((P g)ᴴ*Q h)) := by
  simp only [Matrix.conjTranspose_smul,Matrix.conjTranspose_sum,
    Matrix.smul_mul,Matrix.mul_smul,smul_smul,Matrix.sum_mul,Matrix.mul_sum,
    Matrix.trace_smul,Matrix.trace_sum,smul_eq_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro g _
  apply Finset.sum_congr rfl
  intro h _
  ring

end MatrixPreparation

section OriginalPreparation
variable {D F Z : Type*} [Fintype D] [DecidableEq D]
  [Fintype F] [DecidableEq F] [Fintype Z] [DecidableEq Z]
  {n : Nat} {order : ClassicalWires D F Z ≃ Fin n}

/-- The original F→Bool labels enumerate distinct physical basis flags.
Z remains the SAME fixed-zero spectator register, including the empty case. -/
theorem original_formation_flag_injective :
    Function.Injective (fun f : F → Bool => flagWord (formationFlags (Z:=Z) f)) := by
  intro f g h
  have he : flagWordEquiv (F ⊕ Z) (formationFlags (Z:=Z) f)=
      flagWordEquiv (F ⊕ Z) (formationFlags (Z:=Z) g) := by
    simpa only [flagWordEquiv_apply] using h
  have hf := (flagWordEquiv (F ⊕ Z)).injective he
  funext x
  exact congrFun hf (.inl x)

/-- Explicit original prepare/evolve action on ALL matrices. -/
theorem conditioned_physical_map (S : LegalSchedule order) (t : Nat)
    (f : F → Bool) (P : CMatrix (Basis D) _) :
    krausMap (conditionedPhysicalChannel S t f).op P=
      S.cumulative t*(krausMap (diaryPreparationChannel (D:=D) (Z:=Z) f).op P)*
        (S.cumulative t)ᴴ := by
  rw [conditionedPhysicalChannel,KrausFamily.comp_map]
  simp only [krausMap,isometryFamily,Fintype.sum_unique]

/-- Actual different-formation cross terms vanish; same-formation HS pairing
is unchanged by the actual cumulative unitary. No desired metric law is an input. -/
theorem conditioned_physical_cross_hs_trace (S : LegalSchedule order) (t : Nat)
    (f g : F → Bool) (P Q : CMatrix (Basis D) _) :
    Matrix.trace ((krausMap (conditionedPhysicalChannel S t f).op P)ᴴ*
      krausMap (conditionedPhysicalChannel S t g).op Q)=
      if f=g then Matrix.trace (Pᴴ*Q) else 0 := by
  rw [conditioned_physical_map,conditioned_physical_map,
    encoding_hs_trace _ _ _ (S.cumulative_isClifford t).1]
  unfold diaryPreparationChannel
  rw [append_basis_cross_hs_trace]
  simp only [(original_formation_flag_injective (F:=F) (Z:=Z)).eq_iff]

/-- The missing full original physical HS pairing: formation average contributes
EXACTLY1/f, with f=number of complete formation basis configurations. -/
theorem physical_encoding_hs_trace (S : LegalSchedule order) (t : Nat)
    (P Q : CMatrix (Basis D) _) :
    Matrix.trace ((krausMap (physicalEncodingChannel S t).op P)ᴴ*
      krausMap (physicalEncodingChannel S t).op Q)=
      (Fintype.card (F → Bool) : ℂ)⁻¹*Matrix.trace (Pᴴ*Q) := by
  have hd : (Fintype.card (F → Bool) : ℂ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  have hc : star ((Fintype.card (F → Bool) : ℂ)⁻¹)=
      (Fintype.card (F → Bool) : ℂ)⁻¹ := by simp
  have hdiag (z : ℂ) :
      (∑ f : F → Bool,∑ g : F → Bool,if f=g then z else 0)=
        (Fintype.card (F → Bool) : ℂ)*z := by simp
  simp only [physicalEncodingChannel,uniformFamily_map]
  rw [scaled_sum_hs_trace]
  simp_rw [conditioned_physical_cross_hs_trace]
  rw [hdiag,hc]
  field_simp [hd]
  <;> ring

/-- Same factor stated using the ACTUAL formation Hilbert dimension. -/
theorem physical_encoding_hs_basis_dimension (S : LegalSchedule order) (t : Nat)
    (P Q : CMatrix (Basis D) _) :
    Matrix.trace ((krausMap (physicalEncodingChannel S t).op P)ᴴ*
      krausMap (physicalEncodingChannel S t).op Q)=
      (Fintype.card (Basis F) : ℂ)⁻¹*Matrix.trace (Pᴴ*Q) := by
  rw [physical_encoding_hs_trace]
  have hcard : Fintype.card (F → Bool)=Fintype.card (Basis F) :=
    Fintype.card_congr (flagWordEquiv F)
  rw [hcard]

/-- Return to the actual imported real-Hermitian HS structure, with no custom metric. -/
theorem physical_encoding_hermitian_inner (S : LegalSchedule order) (t : Nat)
    (v w : HS.HermitianSpace (Basis D)) :
    inner ℝ ((physicalEncodingChannel S t).hermitianMap v)
      ((physicalEncodingChannel S t).hermitianMap w)=
      (Fintype.card (F → Bool) : ℝ)⁻¹*inner ℝ v w := by
  have hh := physical_encoding_hs_trace S t (HS.toMatrix v) (HS.toMatrix w)
  simp only [krausMap_adjoint,HS.toMatrix_hermitian] at hh
  have hcast : (Fintype.card (F → Bool) : ℂ)⁻¹=
      (((Fintype.card (F → Bool) : ℝ)⁻¹ : ℝ) : ℂ) := by simp
  rw [hcast] at hh
  have hr := congrArg Complex.re hh
  simpa only [HS.inner_eq_trace,KrausFamily.hermitianMap_matrix,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] using hr

/-- THE canonical PhysicalTangent embedding has the derived1/f inherited metric.
This is the precise original source adapter required before Xi/Schur cancellation. -/
theorem canonical_physicalEmbedding_inner (S : LegalSchedule order) (c : EvaporationClock n)
    (v w : HS.TracelessSpace (Basis D)) :
    inner ℝ (physicalEmbedding S c v) (physicalEmbedding S c w)=
      (Fintype.card (F → Bool) : ℝ)⁻¹*inner ℝ v w := by
  exact physical_encoding_hermitian_inner S c.val v.val w.val

/-- Pairing on the actual encoded subspace, not only its ambient carrier. -/
theorem canonical_encodingEquiv_inner (S : LegalSchedule order) (c : EvaporationClock n)
    (v w : HS.TracelessSpace (Basis D)) :
    inner ℝ (encodingEquiv S c v) (encodingEquiv S c w)=
      (Fintype.card (F → Bool) : ℝ)⁻¹*inner ℝ v w := by
  exact canonical_physicalEmbedding_inner S c v w

end OriginalPreparation
end P2OriginalCanonicalMetric

#print axioms P2OriginalCanonicalMetric.basis_state_hs_trace
#print axioms P2OriginalCanonicalMetric.append_basis_cross_hs_trace
#print axioms P2OriginalCanonicalMetric.scaled_sum_hs_trace
#print axioms P2OriginalCanonicalMetric.original_formation_flag_injective
#print axioms P2OriginalCanonicalMetric.conditioned_physical_map
#print axioms P2OriginalCanonicalMetric.conditioned_physical_cross_hs_trace
#print axioms P2OriginalCanonicalMetric.physical_encoding_hs_trace
#print axioms P2OriginalCanonicalMetric.physical_encoding_hs_basis_dimension
#print axioms P2OriginalCanonicalMetric.physical_encoding_hermitian_inner
#print axioms P2OriginalCanonicalMetric.canonical_physicalEmbedding_inner
#print axioms P2OriginalCanonicalMetric.canonical_encodingEquiv_inner
