import SixBirdsBH.Access.Partner.ParallelXX
import SixBirdsBH.Decoding.NativeClassicalOutput.Code

noncomputable section
set_option maxHeartbeats 4000000
open scoped BigOperators Matrix Kronecker ComplexOrder
namespace SixBirdsBH.Exploration.PartnerHistory.NamedXX
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
  SixBirdsBH.Instruments SixBirdsBH.Decoding SixBirdsBH.Access
open SixBirdsBH.Decoding.NativeClassicalOutput

/-- A named old-language code: zero actual fresh ancillas at EVERY permitted cap,
original parallel-H prefix, mandatory FULL-Z, free parity, ALL outputs retained. -/
def code (cap : ℕ) : MultiCode Bool Qubit cap 2 :=
  ⟨⟨0,by omega⟩,⟨terminalZProgram false ParallelXX.layers,
    (mem_multiBoundedWords _ _).mpr (by
      have h := (terminal_z_cost false ParallelXX.layers).2.2
      simpa only [ParallelXX.layers,List.length_singleton] using h.le)⟩,
    Finset.univ,fun h => ParallelXX.parity (ParallelXX.chart h)⟩

def capZeroCode : MultiCode Bool Qubit 0 2 := code 0

theorem same_program_and_handler (cap : ℕ) :
    (code cap).1.val=0 ∧ (code cap).2.1.val=terminalZProgram false ParallelXX.layers ∧
      (code cap).2.2.1=Finset.univ ∧
        (code cap).2.2.2=(fun h => ParallelXX.parity (ParallelXX.chart h)) :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem exact_exterior_bill (cap : ℕ) :
    (code cap).1.val=0 ∧ multiGateDepth (code cap).2.1.val=1 ∧
      multiMeasurementRounds (code cap).2.1.val=1 ∧ multiDepth (code cap).2.1.val=2 := by
  exact ⟨rfl,by simpa only [code,ParallelXX.layers,List.length_singleton] using
    terminal_z_cost false ParallelXX.layers⟩

theorem readout_return (cap : ℕ) (ρ : Density (Basis Bool)) :
    codeReadout (code cap) ρ=
      terminalZReadout false ParallelXX.layers (ParallelXX.parity ∘ twoBasisEquiv) ρ := by
  exact zero_ancilla_readout _ _ _ ρ

theorem physical_evolved_density (ρ : Density (Qubit × Qubit)) :
    (((ρ.reindex twoBasisEquiv.symm).encode (layerWordMatrix ParallelXX.layers)
      (layer_word_isometry _)).reindex twoBasisEquiv)=
        ρ.encode ParallelXX.U ParallelXX.U_isometry := by
  have hr : (ρ.reindex twoBasisEquiv.symm).reindex twoBasisEquiv=ρ := by
    simpa only [Equiv.symm_symm] using density_reindex_symm ρ twoBasisEquiv.symm
  rw [density_reindex_encode,hr]
  apply density_ext
  simp only [Density.encode,ParallelXX.actual_layer_matrix]

theorem physical_readout_return (cap : ℕ) (ρ : Density (Qubit × Qubit)) :
    codeReadout (code cap) (ρ.reindex twoBasisEquiv.symm)=
      (diagonalLaw (ρ.encode ParallelXX.U ParallelXX.U_isometry)).push ParallelXX.parity := by
  rw [readout_return,terminal_z_diagonal_law,←physical_evolved_density,
    diagonalLaw_reindex,law_push_comp]

private theorem rows_complete :
    (∑ z : EarlyZOutcome,((basisState z).matrix*ParallelXX.U)ᴴ*
      ((basisState z).matrix*ParallelXX.U))=1 := by
  calc
    _=ParallelXX.Uᴴ*(∑ z : EarlyZOutcome,(basisPOVM EarlyZOutcome).effect z)*ParallelXX.U := by
      simp only [Matrix.mul_sum,Matrix.sum_mul]
      apply Finset.sum_congr rfl
      intro z _
      rw [Matrix.conjTranspose_mul,(basisState z).positive.isHermitian.eq]
      change (ParallelXX.Uᴴ*(basisState z).matrix)*((basisState z).matrix*ParallelXX.U)=_
      rw [Matrix.mul_assoc,←Matrix.mul_assoc (basisState z).matrix,
        show (basisState z).matrix*(basisState z).matrix=(basisState z).matrix from
          basis_povm_projective z]
      noncomm_ring
    _=1 := by rw [(basisPOVM EarlyZOutcome).complete,Matrix.mul_one]; exact ParallelXX.U_isometry

/-- Actual ALL-input parity effect, derived from selective rows and completeness. -/
theorem parity_effect (t : Qubit) :
    (∑ z : EarlyZOutcome,if ParallelXX.parity z=t then
      ((basisState z).matrix*ParallelXX.U)ᴴ*((basisState z).matrix*ParallelXX.U) else 0)=
        partnerPOVM.effect t := by
  calc
    _=∑ z : EarlyZOutcome,((basisState z).matrix*ParallelXX.U)ᴴ*
        (((basisState z).matrix*ParallelXX.U)*partnerPOVM.effect t) := by
      simp_rw [ParallelXX.row_refines_target]
      apply Finset.sum_congr rfl
      intro z _
      by_cases h : t=ParallelXX.parity z <;> simp [h,eq_comm]
    _=(∑ z : EarlyZOutcome,((basisState z).matrix*ParallelXX.U)ᴴ*
        ((basisState z).matrix*ParallelXX.U))*partnerPOVM.effect t := by
      simp only [Matrix.sum_mul,Matrix.mul_assoc]
    _=partnerPOVM.effect t := by rw [rows_complete,Matrix.one_mul]

private theorem row_trace (ρ : Density (Qubit × Qubit)) (z : EarlyZOutcome) :
    Matrix.trace (((basisState z).matrix*ParallelXX.U)*ρ.matrix*
      ((basisState z).matrix*ParallelXX.U)ᴴ)=
        (ρ.encode ParallelXX.U ParallelXX.U_isometry).matrix z z := by
  rw [Matrix.conjTranspose_mul,(basisState z).positive.isHermitian.eq]
  change Matrix.trace (((basisState z).matrix*ParallelXX.U)*ρ.matrix*
    (ParallelXX.Uᴴ*(basisState z).matrix))=_
  calc
    _=Matrix.trace ((basisState z).matrix*(ParallelXX.U*ρ.matrix*ParallelXX.Uᴴ)*
        (basisState z).matrix) := by congr 1; noncomm_ring
    _=Matrix.trace ((basisState z).matrix*((basisState z).matrix*
        (ParallelXX.U*ρ.matrix*ParallelXX.Uᴴ))) := Matrix.trace_mul_comm _ _
    _=Matrix.trace (((basisState z).matrix*(basisState z).matrix)*
        (ParallelXX.U*ρ.matrix*ParallelXX.Uᴴ)) := by simp only [Matrix.mul_assoc]
    _=_ := by
      rw [(basisState_hasPureKet z).idempotent]
      simp [Matrix.trace,Matrix.diag,Matrix.mul_apply,basisState,Density.pure,Matrix.vecMulVec,Density.encode]

/-- The fixed named code returns the ACTUAL decoded-partner target on every input. -/
theorem actual_target_readout (cap : ℕ) (ρ : Density (Qubit × Qubit)) (t : Qubit) :
    (codeReadout (code cap) (ρ.reindex twoBasisEquiv.symm)).mass t=
      outcomeProbability partnerPOVM t ρ := by
  rw [physical_readout_return]
  unfold outcomeProbability
  rw [←parity_effect,Matrix.sum_mul,Matrix.trace_sum,Complex.re_sum]
  change (∑ z : EarlyZOutcome,if ParallelXX.parity z=t then
    ((ρ.encode ParallelXX.U ParallelXX.U_isometry).matrix z z).re else 0)=_
  apply Finset.sum_congr rfl
  intro z _
  by_cases h : ParallelXX.parity z=t
  · simp only [h,ite_true]
    rw [←Matrix.trace_mul_cycle,row_trace]
  · simp [h]

section RetainedOutput
variable {W : Type*} [Fintype W] [DecidableEq W]

def selectAll (b : Basis W) : Basis (Selected (Finset.univ : Finset W)) := fun q => b q.val

def selectAllEquiv : Basis W ≃ Basis (Selected (Finset.univ : Finset W)) where
  toFun := selectAll
  invFun b w := b ⟨w,Finset.mem_univ w⟩
  left_inv _ := rfl
  right_inv b := by funext q; rfl

private theorem all_output_operator (k : Basis (Unselected (Finset.univ : Finset W)))
    (x y : Basis W) :
    (outputFamily (Finset.univ : Finset W)).op k (selectAll x) y=if x=y then 1 else 0 := by
  have he : outputChart (Finset.univ : Finset W) y=(selectAll x,k) ↔ x=y := by
    constructor
    · intro h
      funext w
      exact (congrArg (fun p : Basis (Selected (Finset.univ : Finset W)) ×
        Basis (Unselected (Finset.univ : Finset W)) => p.1 ⟨w,Finset.mem_univ w⟩) h).symm
    · intro h
      subst y
      apply Prod.ext
      · rfl
      · funext q; exact False.elim (q.property (Finset.mem_univ q.val))
  change (if outputChart (Finset.univ : Finset W) y=(selectAll x,k) then (1 : ℂ) else 0)=_
  simp only [he]

/-- Actual preparation/program/output Kraus return, not an asserted output chart. -/
theorem realized_all_operator (w : List (MultiInstruction W)) (h : MultiHistory w)
    (k : Basis (Unselected (Finset.univ : Finset W))) (x y : Basis W) :
    (realizedProgram 0 w Finset.univ).op (((),h),()) (((),()),k) (selectAll x) y=
      programWord MultiInstruction.instrument w h x y := by
  change ((outputFamily (Finset.univ : Finset W)).op k*
    (programWord MultiInstruction.instrument w h*(1 : CMatrix (Basis W) _))) (selectAll x) y=_
  rw [Matrix.mul_one]
  simp [Matrix.mul_apply,all_output_operator]

variable {R : Type*} [Fintype R] [DecidableEq R]

private theorem realized_reference_operator (w : List (MultiInstruction W)) (h : MultiHistory w)
    (k : Basis (Unselected (Finset.univ : Finset W))) (r s : R) (x y : Basis W) :
    ((realizedProgram 0 w Finset.univ).withReference R).op (((),h),()) (((),()),k)
      (r,selectAll x) (s,y)=((multiProgram w).withReference R).op h () (r,x) (s,y) := by
  simp only [Instrument.withReference,Matrix.kronecker_apply,realized_all_operator,
    multiProgram,program]

/-- Complete realized poststate retains all input-reference correlations. -/
theorem realized_all_reference_branch (w : List (MultiInstruction W)) (h : MultiHistory w)
    (P : CMatrix (R × Basis W) (R × Basis W)) (r s : R) (x y : Basis W) :
    ((realizedProgram 0 w Finset.univ).withReference R).branch (((),h),()) P
      (r,selectAll x) (s,selectAll y)=((multiProgram w).withReference R).branch h P (r,x) (s,y) := by
  letI : Unique (Basis (Unselected (Finset.univ : Finset W))) :=
    { default := fun q => False.elim (q.property (Finset.mem_univ q.val))
      uniq := fun f => by funext q; exact False.elim (q.property (Finset.mem_univ q.val)) }
  letI : Unique ((Unit × Unit) ×
      Basis (Unselected (Finset.univ : Finset (AncillaWires W 0)))) :=
    { default := (((),()),fun q => False.elim (q.property (Finset.mem_univ q.val)))
      uniq := fun k => by
        rcases k with ⟨⟨u,v⟩,f⟩
        cases u
        cases v
        congr 1
        funext q
        exact False.elim (q.property (Finset.mem_univ q.val)) }
  rw [Instrument.branch_entry,Instrument.branch_entry]
  simp only [Fintype.sum_unique]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  rcases a with ⟨ra,xa⟩; rcases b with ⟨rb,xb⟩
  rw [realized_reference_operator,realized_reference_operator]

/-- FULL raw record and quantum output, compared at every cell of actual old code. -/
theorem realized_all_recorded_entry (w : List (MultiInstruction W)) (ρ : Density (R × Basis W))
    (h g : MultiHistory w) (r s : R) (x y : Basis W) :
    (((realizedProgram 0 w Finset.univ).withReference R).recorded.apply ρ).matrix
      ((((),h),()),(r,selectAll x)) ((((),g),()),(s,selectAll y))=
        (((multiProgram w).withReference R).recorded.apply ρ).matrix (h,(r,x)) (g,(s,y)) := by
  rw [Instrument.recorded_entry,Instrument.recorded_entry]
  by_cases hh : h=g
  · subst g
    simp only [ite_true]
    exact realized_all_reference_branch _ _ _ _ _ _ _
  · simp [hh]
end RetainedOutput

/-- The all-cap embedding has the SAME all-output quantum instrument, not just equal scores. -/
theorem code_retained_recorded_entry (cap : ℕ) {R : Type*} [Fintype R] [DecidableEq R]
    (ρ : Density (R × Basis Bool)) (h g : ParallelXX.History) (r s : R) (x y : Basis Bool) :
    (((realizedProgram (code cap).1.val (code cap).2.1.val (code cap).2.2.1).withReference R).recorded.apply ρ).matrix ((((),h),()),(r,selectAll x)) ((((),g),()),(s,selectAll y))=
        (((multiProgram (terminalZProgram false ParallelXX.layers)).withReference R).recorded.apply ρ).matrix (h,(r,x)) (g,(s,y)) :=
  realized_all_recorded_entry _ _ _ _ _ _ _ _

/-- Literal original source: all hole A/B and all formation E_F are reference,
while the code acts only on the actual C/D early radiation. -/
def originalInput (d : Bool) : Density ((Basis Unit × (Qubit × Qubit)) × Basis Bool) :=
  (ParallelXX.originalReferenceSource d).reindex
    ((Equiv.prodAssoc (Basis Unit) (Qubit × Qubit) (Qubit × Qubit)).symm.trans
      (Equiv.prodCongr (Equiv.refl _) twoBasisEquiv.symm))

/-- Concrete original catalog consumer of the realized FULL recorded-code return. -/
theorem original_retained_return (cap : ℕ) (d : Bool) (h g : ParallelXX.History)
    (r s : Basis Unit × (Qubit × Qubit)) (x y : Basis Bool) :
    (((realizedProgram (code cap).1.val (code cap).2.1.val (code cap).2.2.1).withReference (Basis Unit × (Qubit × Qubit))).recorded.apply (originalInput d)).matrix
        ((((),h),()),(r,selectAll x)) ((((),g),()),(s,selectAll y))=
      (((multiProgram (terminalZProgram false ParallelXX.layers)).withReference
        (Basis Unit × (Qubit × Qubit))).recorded.apply (originalInput d)).matrix (h,(r,x)) (g,(s,y)) :=
  code_retained_recorded_entry _ _ _ _ _ _ _ _

end SixBirdsBH.Exploration.PartnerHistory.NamedXX
