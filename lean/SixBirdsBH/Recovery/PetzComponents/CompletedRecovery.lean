import SixBirdsBH.Recovery.FormationEncoding
import SixBirdsBH.Recovery.FlatRecovery
import SixBirdsBH.Recovery.CoherentSource
import SixBirdsBH.Recovery.ResponseObstruction
import Mathlib.Tactic

noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Prediction

namespace P2OriginalCompletedRecovery

section UniformFallback
variable {R A C : Type*} [Fintype R] [DecidableEq R] [Nonempty R]
  [Fintype A] [DecidableEq A] [Fintype C] [DecidableEq C]

/-- Uniform completion is an ACTUAL finite complete Kraus family.
The fixed fallback is maximally mixed, rather than one chosen pure basis state. -/
def uniformFlatFamily (ρ : Density (R × (A × C))) (ψ : R → A → C → ℂ)
    (hp : ρ.matrix=Matrix.vecMulVec (fun p => ψ p.1 p.2.1 p.2.2)
      (star (fun p => ψ p.1 p.2.1 p.2.2)))
    (α : ℝ) (hα : 0<α)
    (hf : (accessMarginal ρ).matrix*(accessMarginal ρ).matrix=
      α • (accessMarginal ρ).matrix) : KrausFamily A R (R × (C ⊕ A)) :=
  uniformFamily (fun r0 : R => flatRecoveryFamily ρ ψ hp α hα hf r0)

/-- All matrices are allowed, not only encoded states or the reached support. -/
theorem flat_family_map_split (ρ : Density (R × (A × C))) (ψ : R → A → C → ℂ)
    (hp : ρ.matrix=Matrix.vecMulVec (fun p => ψ p.1 p.2.1 p.2.2)
      (star (fun p => ψ p.1 p.2.1 p.2.2)))
    (α : ℝ) (hα : 0<α)
    (hf : (accessMarginal ρ).matrix*(accessMarginal ρ).matrix=
      α • (accessMarginal ρ).matrix) (r0 : R) (Y : CMatrix A A) :
    krausMap (flatRecoveryFamily ρ ψ hp α hα hf r0).op Y=
      krausMap (goodRecovery ψ α) Y+krausMap (unusedRecovery ρ α r0) Y := by
  simp only [krausMap,flatRecoveryFamily,Fintype.sum_sum_type,
    Sum.elim_inl,Sum.elim_inr]

/-- The entire unused-support branch, retaining both matrix indices. -/
theorem unused_map_entry (ρ : Density (R × (A × C))) (α : ℝ)
    (r0 r s : R) (Y : CMatrix A A) :
    krausMap (unusedRecovery ρ α r0) Y r s=
      if r=r0 ∧ s=r0 then
        Matrix.trace ((1-accessSupport ρ α)*Y*(1-accessSupport ρ α)ᴴ) else 0 := by
  by_cases hr : r=r0 <;> by_cases hs : s=r0 <;>
    simp [krausMap,unusedRecovery,Matrix.sum_apply,Matrix.mul_apply,
      Matrix.conjTranspose_apply,Matrix.trace,Matrix.diag,Matrix.one_apply,hr,hs,
      apply_ite,ite_mul,mul_ite,eq_comm]

/-- Summing every pure fallback gives an identity matrix, not a pure-state reset. -/
theorem sum_unused_map (ρ : Density (R × (A × C))) (α : ℝ)
    (Y : CMatrix A A) :
    (∑ r0 : R,krausMap (unusedRecovery ρ α r0) Y)=
      Matrix.trace ((1-accessSupport ρ α)*Y*(1-accessSupport ρ α)ᴴ) • (1 : CMatrix R R) := by
  ext r s
  simp only [Matrix.sum_apply,unused_map_entry,Matrix.smul_apply,smul_eq_mul]
  by_cases he : r=s
  · subst s
    simp [Matrix.one_apply]
  · have hn (r0 : R) : ¬(r=r0 ∧ s=r0) := by
      rintro ⟨hr,hs⟩
      exact he (hr.trans hs.symm)
    simp [hn,Matrix.one_apply,he]

/-- Complement projection, earned from the actual flat density law. -/
theorem unused_trace_collapse (ρ : Density (R × (A × C))) (α : ℝ) (hα : 0<α)
    (hf : (accessMarginal ρ).matrix*(accessMarginal ρ).matrix=
      α • (accessMarginal ρ).matrix) (Y : CMatrix A A) :
    Matrix.trace ((1-accessSupport ρ α)*Y*(1-accessSupport ρ α)ᴴ)=
      Matrix.trace ((1-accessSupport ρ α)*Y) := by
  rw [Matrix.trace_mul_cycle,support_complement_gram ρ α hα hf]

/-- Explicit completed matrix map, valid on the ENTIRE complex matrix carrier.
This is the downstream completion term in written equations(7)-(9).
Identifying the good branch with scaled original N-adjoint remains separate. -/
theorem uniform_flat_map (ρ : Density (R × (A × C))) (ψ : R → A → C → ℂ)
    (hp : ρ.matrix=Matrix.vecMulVec (fun p => ψ p.1 p.2.1 p.2.2)
      (star (fun p => ψ p.1 p.2.1 p.2.2)))
    (α : ℝ) (hα : 0<α)
    (hf : (accessMarginal ρ).matrix*(accessMarginal ρ).matrix=
      α • (accessMarginal ρ).matrix) (Y : CMatrix A A) :
    krausMap (uniformFlatFamily ρ ψ hp α hα hf).op Y=
      krausMap (goodRecovery ψ α) Y+
        Matrix.trace ((1-accessSupport ρ α)*Y) • (maximallyMixed R).matrix := by
  have hd : (Fintype.card R : ℂ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  rw [uniformFlatFamily,uniformFamily_map]
  simp_rw [flat_family_map_split]
  rw [Finset.sum_add_distrib,sum_unused_map,unused_trace_collapse ρ α hα hf,
    smul_add]
  have hgood (G : CMatrix R R) :
      (Fintype.card R : ℂ)⁻¹ • (∑ _ : R,G)=G := by
    rw [Finset.sum_const,Finset.card_univ,← Nat.cast_smul_eq_nsmul ℂ,
      smul_smul,inv_mul_cancel₀ hd,one_smul]
  rw [hgood]
  congr 1
  ext r s
  by_cases he : r=s <;>
    simp [maximallyMixed,Matrix.diagonal_apply,Matrix.smul_apply,
      Matrix.one_apply,he,smul_eq_mul,mul_comm,mul_left_comm]

/-- Uniform logical reference is the actual access marginal of its Choi source.
The all-source adapter below invokes this on actual FormationEncoding. -/
theorem encoded_uniform_input (ρ : Density (R × (A × C))) :
    encodedOperator (referenceAccess ρ) (maximallyMixed R).matrix=
      (accessMarginal ρ).matrix := by
  have hd : (Fintype.card R : ℂ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  ext a b
  simp [encodedOperator,referenceBlock,maximallyMixed,Matrix.diagonal_apply,
    referenceAccess,accessMarginal,Density.marginalRight,Density.reindex,
    partialTraceRight,accessFirst,Matrix.submatrix_apply,Equiv.coe_fn_symm_mk,
    Matrix.smul_apply,Matrix.sum_apply,Fintype.sum_prod_type,smul_eq_mul,
    Finset.mul_sum,Finset.sum_mul,hd]

end UniformFallback

section ActualOriginal
variable {D F Z : Type*} [Fintype D] [DecidableEq D]
  [Fintype F] [DecidableEq F] [Fintype Z] [DecidableEq Z]
  {n : Nat} {order : ClassicalWires D F Z ≃ Fin n}

/-- Derived from actual Clifford preparation, with no Pi/flatness premise. -/
def originalAlpha (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) : ℝ :=
  Classical.choose (coherentScheduleState_flat S c J)

theorem originalAlpha_pos (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) : 0<originalAlpha S c J :=
  (Classical.choose_spec (coherentScheduleState_flat S c J)).1

theorem originalAlpha_flat (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) :
    (accessMarginal (coherentScheduleState S c J)).matrix*
      (accessMarginal (coherentScheduleState S c J)).matrix=
        originalAlpha S c J • (accessMarginal (coherentScheduleState S c J)).matrix :=
  (Classical.choose_spec (coherentScheduleState_flat S c J)).2

/-- A pure amplitude witness of the ACTUAL original Ref/Access/complement state. -/
def originalKet (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) :=
  Classical.choose (coherentScheduleState_pure S c J)

theorem originalKet_matrix (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) :
    (coherentScheduleState S c J).matrix=
      Matrix.vecMulVec (originalKet S c J) (star (originalKet S c J)) :=
  Classical.choose_spec (coherentScheduleState_pure S c J)

/-- Constructed CPTP completion for EVERY actual original finite Clifford access.
Neither Xi=0 nor any supplied recovery/target equality is an input. -/
def originalCompletedFamily (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) :
    KrausFamily (Basis (Selected (accessSet (order:=order) c J))) (Basis D)
      (Basis D × ((Basis (Unselected (accessSet (order:=order) c J)) × Basis F) ⊕
        Basis (Selected (accessSet (order:=order) c J)))) := by
  classical
  exact uniformFlatFamily (coherentScheduleState S c J)
    (fun r a t => originalKet S c J (r,(a,t))) (originalKet_matrix S c J)
    (originalAlpha S c J) (originalAlpha_pos S c J) (originalAlpha_flat S c J)

/-- Exact output density of the uniform reference under the actual access channel. -/
theorem original_uniform_output (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) :
    (accessEncodingChannel S c J).apply (maximallyMixed (Basis D))=
      accessMarginal (coherentScheduleState S c J) := by
  classical
  apply density_ext
  rw [show ((accessEncodingChannel S c J).apply (maximallyMixed (Basis D))).matrix=
    krausMap (accessEncodingChannel S c J).op (maximallyMixed (Basis D)).matrix from rfl,
    ← accessEncodingChannel_response,encoded_uniform_input]

/-- A genuine Hermitian projection derived from that same output. -/
def originalSupport (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) :=
  accessSupport (coherentScheduleState S c J) (originalAlpha S c J)

theorem originalSupport_square (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) :
    originalSupport S c J*originalSupport S c J=originalSupport S c J := by
  classical
  exact accessSupport_square _ _ (originalAlpha_pos S c J) (originalAlpha_flat S c J)

theorem originalSupport_adjoint (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) :
    (originalSupport S c J)ᴴ=originalSupport S c J := by
  classical
  exact accessSupport_adjoint _ _

/- Actual channel action with the ENTIRE uniform fallback term displayed. -/
set_option maxHeartbeats 600000 in
theorem original_completed_map (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z))
    (Y : CMatrix (Basis (Selected (accessSet (order:=order) c J))) _) :
    krausMap (originalCompletedFamily S c J).op Y=
      krausMap (goodRecovery (fun r a t => originalKet S c J (r,(a,t)))
        (originalAlpha S c J)) Y+
      Matrix.trace ((1-originalSupport S c J)*Y) • (maximallyMixed (Basis D)).matrix :=
  by
    classical
    exact uniform_flat_map _ _ _ _ _ _ Y

/-- Choi/source coupling is the ACTUAL original formation-averaged access channel.
This records the consuming interface, not equality with Xi's decoder. -/
theorem original_choi_return (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) :
    ((accessEncodingChannel S c J).withReference (Basis D)).apply (bellDensity (Basis D))=
      referenceAccess (coherentScheduleState S c J) := accessEncodingChannel_choi S c J

end ActualOriginal
end P2OriginalCompletedRecovery

#print axioms P2OriginalCompletedRecovery.uniformFlatFamily
#print axioms P2OriginalCompletedRecovery.flat_family_map_split
#print axioms P2OriginalCompletedRecovery.unused_map_entry
#print axioms P2OriginalCompletedRecovery.sum_unused_map
#print axioms P2OriginalCompletedRecovery.unused_trace_collapse
#print axioms P2OriginalCompletedRecovery.uniform_flat_map
#print axioms P2OriginalCompletedRecovery.encoded_uniform_input
#print axioms P2OriginalCompletedRecovery.originalAlpha
#print axioms P2OriginalCompletedRecovery.originalAlpha_pos
#print axioms P2OriginalCompletedRecovery.originalAlpha_flat
#print axioms P2OriginalCompletedRecovery.originalKet
#print axioms P2OriginalCompletedRecovery.originalKet_matrix
#print axioms P2OriginalCompletedRecovery.originalCompletedFamily
#print axioms P2OriginalCompletedRecovery.original_uniform_output
#print axioms P2OriginalCompletedRecovery.originalSupport
#print axioms P2OriginalCompletedRecovery.originalSupport_square
#print axioms P2OriginalCompletedRecovery.originalSupport_adjoint
#print axioms P2OriginalCompletedRecovery.original_completed_map
#print axioms P2OriginalCompletedRecovery.original_choi_return
