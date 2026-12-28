import SixBirdsBH.Access.Partner.History
import SixBirdsBH.Access.Partner.SourceBlocks

/-! STAGED, NOT KERNEL-CHECKED. Actual Born history/support/splits returned from
original-source blocks, not supplied support/probability fields. The final
original-cut terminal-Z code denotation chart remains an explicit next join. -/
noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder
namespace SixBirdsBH.Exploration.PartnerHistory
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
  SixBirdsBH.Instruments SixBirdsBH.Decoding SixBirdsBH.Access

theorem actual_base_operator (b z : Qubit × Qubit) :
    baseInstrument.op (b,z) ((),())=baseEffect b z := by
  change ((1 : CMatrix (Qubit × Qubit) _) ⊗ₖ (basisPOVM (Qubit × Qubit)).effect z)*
    (bellPOVM.effect b ⊗ₖ (1 : CMatrix (Qubit × Qubit) _))=_
  rw [←Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]
  rfl

theorem actual_base_branch (b z : Qubit × Qubit) (P : CMatrix Quad Quad) :
    baseInstrument.branch (b,z) P=baseEffect b z*P*baseEffect b z :=
  disjoint_joint_branch bellPOVM (basisPOVM (Qubit × Qubit))
    bell_povm_projective basis_povm_projective b z P

/-- Actual target-first experiment, on the ORIGINAL physical source. -/
theorem actual_target_first_branch (d : Bool) (t : Qubit) (b z : Qubit × Qubit) :
    targetFirst.branch (t,(b,z)) (preparedPhysical d).matrix=
      (if z.1=z.2 then (1/16 : ℂ) else 0) • baseEffect b z := by
  rw [targetFirst,Instrument.comp_branch]
  have ht : (partnerLuders.withReference (Qubit × Qubit)).branch t (preparedPhysical d).matrix=
      globalTarget t*(preparedPhysical d).matrix*globalTarget t := by
    rw [partnerLuders,reference_luders,luders_branch]
    rfl
  rw [ht,actual_base_branch]
  simpa only [Matrix.mul_assoc] using original_target_source_block d t b z

theorem actual_history_mass (d : Bool) (t : Qubit) (b z : Qubit × Qubit) :
    (actualHistoryLaw d).mass (t,(b,z))=if z.1=z.2 then (1/16 : ℝ) else 0 := by
  change (Matrix.trace (targetFirst.branch (t,(b,z)) (preparedPhysical d).matrix)).re=_
  rw [actual_target_first_branch,Matrix.trace_smul,actual_base_trace]
  by_cases hz : z.1=z.2 <;> simp [hz,smul_eq_mul]

theorem original_base_mass (d : Bool) (b z : Qubit × Qubit) :
    (originalBaseLaw d).mass (b,z)=if z.1=z.2 then (1/8 : ℝ) else 0 := by
  change (Matrix.trace (baseInstrument.branch (b,z) (preparedPhysical d).matrix)).re=_
  rw [actual_base_branch,original_base_source_block,Matrix.trace_smul,actual_base_trace]
  by_cases hz : z.1=z.2 <;> simp [hz,smul_eq_mul]

/-- Earned FULL raw Bell/Z classical law return; not a simultaneous-P/Z claim. -/
theorem actual_history_base_law_return (d : Bool) :
    (actualHistoryLaw d).push Prod.snd=originalBaseLaw d := by
  apply FiniteLaw.ext
  rintro ⟨b,z⟩
  by_cases hz : z.1=z.2 <;>
    norm_num [FiniteLaw.push,Fintype.sum_prod_type,actual_history_mass,original_base_mass,
      Prod.mk.injEq,Fin.sum_univ_succ,Qubit,hz]

/-- Every unrestricted map of the ENTIRE joint raw record inherits the return. -/
theorem actual_every_free_map_law_return {K : Type*} [Fintype K] [DecidableEq K]
    (d : Bool) (f : (BellOutcome × EarlyZOutcome) → K) :
    ((actualHistoryLaw d).push Prod.snd).push f=(originalBaseLaw d).push f := by
  rw [actual_history_base_law_return]

/-- Support comes from Born probabilities, never from desired labels. -/
def supportedCoordinate (d : Bool) (t : Qubit) (b z : Qubit × Qubit) (hz : z.1=z.2) :
    SupportedHistory d :=
  ⟨(t,(b,z)),by rw [actual_history_mass,if_pos hz];norm_num⟩

theorem actual_support_iff (d : Bool) (h : RawHistory) :
    0<(actualHistoryLaw d).mass h ↔ h.2.2.1=h.2.2.2 := by
  rcases h with ⟨t,b,z⟩
  rw [actual_history_mass]
  by_cases hz : z.1=z.2 <;> simp [hz,smul_eq_mul] <;> norm_num

abbrev CanonicalPartnerHistory := Qubit × (BellOutcome × Qubit)

def supportedHistoryEquiv (d : Bool) : CanonicalPartnerHistory ≃ SupportedHistory d where
  toFun h := supportedCoordinate d h.1 h.2.1 (h.2.2,h.2.2) rfl
  invFun h := (h.val.1,(h.val.2.1,h.val.2.2.1))
  left_inv _ := rfl
  right_inv h := by
    rcases h with ⟨⟨t,b,⟨u,v⟩⟩,hp⟩
    apply Subtype.ext
    have huv : u=v := (actual_support_iff d (t,(b,(u,v)))).mp hp
    subst v
    rfl

theorem supported_history_card (d : Bool) : Nat.card (SupportedHistory d)=16 := by
  calc
    _=Nat.card CanonicalPartnerHistory := (Nat.card_congr (supportedHistoryEquiv d)).symm
    _=16 := by norm_num [CanonicalPartnerHistory,BellOutcome,Qubit,Nat.card_eq_fintype_card]

/-- Fixed supported split against EVERY free classical map of the whole record.
The target coordinate is an actual measured partner outcome, not diary d. -/
theorem every_joint_free_record_split {K : Type*} (d : Bool)
    (f : (BellOutcome × EarlyZOutcome) → K) :
    ∃ h₀ h₁ : SupportedHistory d,
      f (qA d h₀,h₀.val.2.2)=f (qA d h₁,h₁.val.2.2) ∧ qB d h₀≠qB d h₁ := by
  refine ⟨supportedCoordinate d 0 (0,0) (0,0) rfl,
    supportedCoordinate d 1 (0,0) (0,0) rfl,rfl,?_⟩
  change (0 : Qubit)≠1
  decide

/-- No set-theoretic/free postprocessor of any whole raw record returns the
partner. This is stronger than separate marginal independence or an XOR test. -/
theorem no_partner_from_joint_free_record {K : Type*} (d : Bool)
    (f : (BellOutcome × EarlyZOutcome) → K) :
    ¬∃ decode : K → Qubit,∀ h : SupportedHistory d,
      decode (f (qA d h,h.val.2.2))=qB d h := by
  obtain ⟨h₀,h₁,he,hs⟩ := every_joint_free_record_split d f
  rintro ⟨decode,hd⟩
  apply hs
  rw [← hd h₀,← hd h₁,he]

#print axioms actual_base_operator
#print axioms actual_base_branch
#print axioms actual_target_first_branch
#print axioms actual_history_mass
#print axioms original_base_mass
#print axioms actual_history_base_law_return
#print axioms actual_every_free_map_law_return
#print axioms actual_support_iff
#print axioms supported_history_card
#print axioms every_joint_free_record_split
#print axioms no_partner_from_joint_free_record

/- Still unpaid: all these statements are UNCOMPILED. To count the original
C.5 gate language, complete the actual cut2 radiation basis chart and literal
terminalZProgram native probability bridge for each zero-prefix code (plus
any declared fresh-zero ancilla chart). Source-wise Bell outcome preservation
alone has not been shown to imply the stronger SharpJointCoarsening contract.
The broader stochastic refinement common carrier remains separately scoped. -/
end SixBirdsBH.Exploration.PartnerHistory
