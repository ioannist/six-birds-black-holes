import SixBirdsBH.Recovery.PetzComponents.CompletedRecovery
import SixBirdsBH.Recovery.DecouplingReturn
import SixBirdsBH.Recovery.BellMixtures
import SixBirdsBH.Adequacy.PrimaryConverse
import SixBirdsBH.Recovery.PetzComponents.GenericNoBadQ
import SixBirdsBH.Access.BellMarginal
import SixBirdsBH.Decoding.LiteralNative.Terminal

/- Unfrozen SOURCE candidate. Named original CPTP recovery and the whole
   untouched complement are returned; no runtime/build acceptance is claimed.
   CompletedRecovery is a prospective fresh provider, not an old private object. -/
noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder Classical
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Prediction
open P2OriginalCompletedRecovery SixBirdsBH.Adequacy

namespace P2OriginalNamedFullReturn

section FiniteSource
variable {R A C : Type*} [Fintype R] [DecidableEq R] [Nonempty R]
  [Fintype A] [DecidableEq A] [Fintype C] [DecidableEq C]

/- The canonical entry proof, with arbitrary r0 instead of an existential choice. -/
theorem flat_named_decoupled_recovers (ρ : Density (R × (A × C))) (ψ : R → A → C → ℂ)
    (hp : ρ.matrix=Matrix.vecMulVec (fun p => ψ p.1 p.2.1 p.2.2) (star (fun p => ψ p.1 p.2.1 p.2.2)))
    (α : ℝ) (hα : 0<α)
    (hf : (accessMarginal ρ).matrix*(accessMarginal ρ).matrix=α • (accessMarginal ρ).matrix)
    (hd : Decoupled ρ) (r0 : R) :
    ((flatRecoveryFamily ρ ψ hp α hα hf r0).withReference R).apply
      (referenceAccess ρ)=bellDensity R := by
  classical
  obtain ⟨σ,hd⟩ := hd
  let M := flatRecoveryFamily ρ ψ hp α hα hf r0
  let out := (M.withReference R).apply (referenceAccess ρ)
  let w : C → C → ℂ := fun c t => inverseSqrt α*(Fintype.card R : ℂ)⁻¹*σ.matrix t c
  let z : ℂ := ∑ c,∑ t,w c t*star (w c t)
  have he (r s o p : R) : out.matrix (r,o) (s,p)=if r=o ∧ s=p then z else 0 := by
    rw [show out.matrix (r,o) (s,p)=
      ∑ k,∑ t,(∑ a,M.op k o a*ψ r a t)*star (∑ b,M.op k p b*ψ s b t) from
        M.pure_input_entry ρ ψ hp r s o p]
    rw [Fintype.sum_sum_type]
    change (∑ c : C,∑ t,(∑ a,goodRecovery ψ α c o a*ψ r a t)*
      star (∑ b,goodRecovery ψ α c p b*ψ s b t))+
      (∑ a0 : A,∑ t,(∑ a,unusedRecovery ρ α r0 a0 o a*ψ r a t)*
        star (∑ b,unusedRecovery ρ α r0 a0 p b*ψ s b t))= _
    simp_rw [goodRecovery_decoupled_action ρ ψ hp α σ hd,
      unusedRecovery_action ρ ψ hp α hα hf]
    by_cases hr : r=o <;> by_cases hs : s=p <;> simp [hr,hs,z,w]
  have ht : (Fintype.card R : ℂ)*z=1 := by
    have hh := out.trace_one
    simpa only [Matrix.trace,Matrix.diag,Fintype.sum_prod_type,he,and_self,
      Finset.sum_ite_eq',Finset.sum_ite_eq,Finset.mem_univ,if_true,Finset.sum_const,Finset.card_univ,
      nsmul_eq_mul] using hh
  have hn : (Fintype.card R : ℂ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  have hz : z=(Fintype.card R : ℂ)⁻¹ := by
    calc
      _ = (Fintype.card R : ℂ)⁻¹*((Fintype.card R : ℂ)*z) := by
        rw [← mul_assoc,inv_mul_cancel₀ hn,one_mul]
      _ = _ := by rw [ht,mul_one]
  apply density_ext
  ext ⟨r,o⟩ ⟨s,p⟩
  change out.matrix (r,o) (s,p)=(bellDensity R).matrix (r,o) (s,p)
  rw [he,hz]
  by_cases hr : r=o <;> by_cases hs : s=p <;>
    simp [bellDensity,Density.pure,Matrix.vecMulVec,bellKet,hr,hs,bellCoefficient_sq]

/- The actual uniform fallback recovers, rather than some unspecified family. -/
theorem uniform_named_decoupled_recovers (ρ : Density (R × (A × C)))
    (ψ : R → A → C → ℂ)
    (hp : ρ.matrix=Matrix.vecMulVec (fun p => ψ p.1 p.2.1 p.2.2)
      (star (fun p => ψ p.1 p.2.1 p.2.2)))
    (α : ℝ) (hα : 0<α)
    (hf : (accessMarginal ρ).matrix*(accessMarginal ρ).matrix=
      α • (accessMarginal ρ).matrix) (hd : Decoupled ρ) :
    ((uniformFlatFamily ρ ψ hp α hα hf).withReference R).apply
      (referenceAccess ρ)=bellDensity R := by
  apply density_ext
  rw [uniformFlatFamily,uniformFamily_reference]
  simp_rw [flat_named_decoupled_recovers ρ ψ hp α hα hf hd]
  have hn : (Fintype.card R : ℂ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  rw [Finset.sum_const,Finset.card_univ,← Nat.cast_smul_eq_nsmul ℂ,
    smul_smul,inv_mul_cancel₀ hn,one_smul]

/- This permutation retains both indices of C, including any E_F coherences. -/
def complementFirst : (R × (A × C)) ≃ (C × (R × A)) where
  toFun p := (p.2.2,(p.1,p.2.1))
  invFun p := (p.2.1,(p.2.2,p.1))
  left_inv _ := rfl
  right_inv _ := rfl

theorem complementFirst_referenceAccess (ρ : Density (R × (A × C))) :
    ((ρ.reindex complementFirst).reindex (Equiv.prodComm C (R × A))).marginalRight=
      referenceAccess ρ := by
  apply density_ext
  ext ⟨r,a⟩ ⟨s,b⟩
  rfl

/- The SAME M acts only on A; C and Ref are tensor identities. -/
def fullDecoded {K : Type*} [Fintype K] (M : KrausFamily A R K)
    (ρ : Density (R × (A × C))) : Density (C × (R × R)) :=
  ((M.withReference R).withReference C).apply (ρ.reindex complementFirst)

variable [Nonempty C]

theorem fullDecoded_bell_marginal {K : Type*} [Fintype K]
    (M : KrausFamily A R K) (ρ : Density (R × (A × C))) :
    ((fullDecoded M ρ).reindex (Equiv.prodComm C (R × R))).marginalRight=
      (M.withReference R).apply (referenceAccess ρ) := by
  let N : KrausFamily (R × A) (R × R) K := M.withReference R
  let τ : Density (C × (R × A)) := ρ.reindex complementFirst
  change (((N.withReference C).apply τ).reindex (Equiv.prodComm C (R × R))).marginalRight=
    N.apply (referenceAccess ρ)
  rw [← complementFirst_referenceAccess ρ]
  apply density_ext
  ext o p
  change (∑ t,((N.withReference C).apply τ).matrix (t,o) (t,p))=_
  simp only [N.withReference_entry]
  have hN := (SixBirdsBH.Instruments.Instrument.ofChannel N).branch_entry ()
    ((τ.reindex (Equiv.prodComm C (R × A))).marginalRight).matrix o p
  change (N.apply ((τ.reindex (Equiv.prodComm C (R × A))).marginalRight)).matrix o p=_ at hN
  rw [hN]
  change (∑ t,∑ k,∑ a,∑ b,N.op k o a*τ.matrix (t,a) (t,b)*star (N.op k p b))=
    ∑ k,∑ a,∑ b,N.op k o a*((τ.reindex (Equiv.prodComm C (R × A))).marginalRight.matrix a b)*
      star (N.op k p b)
  simp only [Density.marginalRight,Density.reindex,partialTraceRight,Matrix.submatrix_apply,
    Equiv.prodComm_symm,Equiv.prodComm_apply,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  exact Finset.sum_comm

/- Generic channel locality is used only AFTER earning the named Bell return. -/
theorem fullDecoded_product {K : Type*} [Fintype K]
    (M : KrausFamily A R K) (ρ : Density (R × (A × C)))
    (hM : (M.withReference R).apply (referenceAccess ρ)=bellDensity R) :
    fullDecoded M ρ=(ρ.reindex complementFirst).marginalRight.tensor (bellDensity R) := by
  have hbell := fullDecoded_bell_marginal M ρ
  rw [hM] at hbell
  have hprod := SixBirdsBH.Access.bell_marginal_product (fullDecoded M ρ) hbell
  have hC : (fullDecoded M ρ).marginalRight=(ρ.reindex complementFirst).marginalRight :=
    SixBirdsBH.Decoding.quantum_reference_marginal (M.withReference R)
      (ρ.reindex complementFirst)
  rw [hC] at hprod
  exact hprod

end FiniteSource

section ActualOriginal
variable {D F Z : Type*} [Fintype D] [DecidableEq D]
  [Fintype F] [DecidableEq F] [Fintype Z] [DecidableEq Z]
  {n : ℕ} {order : ClassicalWires D F Z ≃ Fin n}

theorem original_named_recovers_of_decoupled (S : LegalSchedule order)
    (c : EvaporationClock n) (J : Finset (ClassicalWires D F Z))
    (hd : CoherentSuccess S c J) :
    ((originalCompletedFamily S c J).withReference (Basis D)).apply
      (referenceAccess (coherentScheduleState S c J))=bellDensity (Basis D) := by
  exact uniform_named_decoupled_recovers (coherentScheduleState S c J)
    (fun r a t => originalKet S c J (r,(a,t))) (originalKet_matrix S c J)
    (originalAlpha S c J) (originalAlpha_pos S c J) (originalAlpha_flat S c J) hd

theorem original_named_recovers_of_Xi_zero (S : LegalSchedule order)
    (c : EvaporationClock n) (J : Finset (ClassicalWires D F Z))
    (hXi : physicalXi S c J=0) :
    ((originalCompletedFamily S c J).withReference (Basis D)).apply
      (referenceAccess (coherentScheduleState S c J))=bellDensity (Basis D) :=
  original_named_recovers_of_decoupled S c J (zero_physicalXi_coherent_success S c J hXi)

set_option maxHeartbeats 1000000 in
theorem original_named_recovers_of_NoBadQ (S : LegalSchedule order)
    (c : EvaporationClock n) (J : Finset (ClassicalWires D F Z))
    (hQ : SixBirdsBH.Recovery.InputKernel.NoBadQ (S.compiled c.val)
      (accessSet (order:=order) c J)) :
    ((originalCompletedFamily S c J).withReference (Basis D)).apply
      (referenceAccess (coherentScheduleState S c J))=bellDensity (Basis D) := by
  have hd : CoherentSuccess S c J :=
    P2OriginalGenericNoBadQ.noBadQ_coherent_success
      (D:=D) (F:=F) (Z:=Z) (n:=n) (order:=order) S c J hQ
  exact original_named_recovers_of_decoupled S c J hd

/- The named family is fixed BEFORE the unknown formation input f. -/
theorem original_named_uniform_formation (S : LegalSchedule order)
    (c : EvaporationClock n) (J : Finset (ClassicalWires D F Z))
    (hd : CoherentSuccess S c J) :
    ∀ f : F → Bool,((originalCompletedFamily S c J).withReference (Basis D)).apply
      (conditionedReferenceAccess S c J f)=bellDensity (Basis D) :=
  coherent_recovery_uniform_formation S c J (originalCompletedFamily S c J)
    (original_named_recovers_of_decoupled S c J hd)

/- Full C=Basis(Unselected access)×Basis F is retained, not traced or dephased. -/
theorem original_named_full_return (S : LegalSchedule order)
    (c : EvaporationClock n) (J : Finset (ClassicalWires D F Z))
    (hd : CoherentSuccess S c J) :
    fullDecoded (originalCompletedFamily S c J) (coherentScheduleState S c J)=
      ((coherentScheduleState S c J).reindex complementFirst).marginalRight.tensor
        (bellDensity (Basis D)) :=
  fullDecoded_product (originalCompletedFamily S c J) (coherentScheduleState S c J)
    (original_named_recovers_of_decoupled S c J hd)

theorem original_named_full_return_of_Xi_zero (S : LegalSchedule order)
    (c : EvaporationClock n) (J : Finset (ClassicalWires D F Z))
    (hXi : physicalXi S c J=0) :
    fullDecoded (originalCompletedFamily S c J) (coherentScheduleState S c J)=
      ((coherentScheduleState S c J).reindex complementFirst).marginalRight.tensor
        (bellDensity (Basis D)) :=
  original_named_full_return S c J (zero_physicalXi_coherent_success S c J hXi)

set_option maxHeartbeats 1000000 in
theorem original_named_full_return_of_NoBadQ (S : LegalSchedule order)
    (c : EvaporationClock n) (J : Finset (ClassicalWires D F Z))
    (hQ : SixBirdsBH.Recovery.InputKernel.NoBadQ (S.compiled c.val)
      (accessSet (order:=order) c J)) :
    fullDecoded (originalCompletedFamily S c J) (coherentScheduleState S c J)=
      ((coherentScheduleState S c J).reindex complementFirst).marginalRight.tensor
        (bellDensity (Basis D)) := by
  have hd : CoherentSuccess S c J :=
    P2OriginalGenericNoBadQ.noBadQ_coherent_success
      (D:=D) (F:=F) (Z:=Z) (n:=n) (order:=order) S c J hQ
  exact original_named_full_return S c J hd

end ActualOriginal
end P2OriginalNamedFullReturn

#print axioms P2OriginalNamedFullReturn.flat_named_decoupled_recovers
#print axioms P2OriginalNamedFullReturn.uniform_named_decoupled_recovers
#print axioms P2OriginalNamedFullReturn.complementFirst
#print axioms P2OriginalNamedFullReturn.complementFirst_referenceAccess
#print axioms P2OriginalNamedFullReturn.fullDecoded
#print axioms P2OriginalNamedFullReturn.fullDecoded_bell_marginal
#print axioms P2OriginalNamedFullReturn.fullDecoded_product
#print axioms P2OriginalNamedFullReturn.original_named_recovers_of_decoupled
#print axioms P2OriginalNamedFullReturn.original_named_recovers_of_Xi_zero
#print axioms P2OriginalNamedFullReturn.original_named_recovers_of_NoBadQ
#print axioms P2OriginalNamedFullReturn.original_named_uniform_formation
#print axioms P2OriginalNamedFullReturn.original_named_full_return
#print axioms P2OriginalNamedFullReturn.original_named_full_return_of_Xi_zero
#print axioms P2OriginalNamedFullReturn.original_named_full_return_of_NoBadQ
