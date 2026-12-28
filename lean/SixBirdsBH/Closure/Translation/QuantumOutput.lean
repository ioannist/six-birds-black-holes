import SixBirdsBH.Closure.TemporalNativeReturn
import SixBirdsBH.Closure.NativeEvolution
import SixBirdsBH.Closure.Translation.NativeRelabel
import SixBirdsBH.Decoding.NativeOutput.Run
import SixBirdsBH.Decoding.CoherentCircuit

/-! Actual completed-context quantum outputs. The selected physical/fresh
wires survive; only their complement is traced. The old AncillaWires zero
branch is transported by an earned W ≃ W ⊕ Fin 0 wire equivalence. No swap,
extra measurement, T-gate approximation or changed resource currency is used.
Full reference/Hole blocks are retained before the Hole is optionally traced
for the operational decoder comparison. The classical-record end trace in
the accepted Layer is a different, unchanged completed-context interface. -/
noncomputable section
open scoped BigOperators Matrix Kronecker

namespace SixBirdsBH.Closure.Translation.QuantumOutput

open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
open SixBirdsBH.Instruments SixBirdsBH.Decoding
open SixBirdsBH.Closure.TemporalProgram SixBirdsBH.Closure.TemporalSource
open SixBirdsBH.Closure.TemporalNativeReturn
attribute [local instance] Classical.propDecidable

section End
variable {I W R Ψ L : Type} [Fintype I] [DecidableEq I]
  [Fintype W] [DecidableEq W] [Fintype R] [DecidableEq R]
  [Fintype Ψ] [DecidableEq Ψ] [Fintype L]

/-- A genuine end instrument on the selected wire set. -/
def finish (M : Instrument I (Basis W) Ψ L) (out : Finset W) :=
  M.comp (Instrument.ofChannel (outputFamily out))

def run (M : Instrument I (Basis W) Ψ L) (out : Finset W) (rho : Density (R × I)) :=
  ((finish M out).forget.withReference R).apply rho

/-- Actual instrument composition, including all measurement outcomes and
private Kraus alternatives; no code-equivalence field is an input. -/
theorem run_reference (M : Instrument I (Basis W) Ψ L) (out : Finset W)
    (rho : Density (R × I)) :
    run M out rho = ((outputFamily out).withReference R).apply
      ((M.forget.withReference R).apply rho) := by
  rw [run,finish,Instrument.quantum_comp_reference,Instrument.ofChannel_quantum_reference]

theorem run_trace (M : Instrument I (Basis W) Ψ L) (out : Finset W)
    (rho : Density (R × I)) :
    run M out rho = (((M.forget.withReference R).apply rho).reindex
      (referenceTraceChart R (outputChart out))).marginalRight := by
  rw [run_reference,output_reference]

end End

variable {P R : Type} {n : ℕ} [Fintype P] [DecidableEq P]
  [Fintype R] [DecidableEq R] {order : P ≃ Fin n} {a : ℕ}
  {F : Fin (n+1) → Type} [∀ t,Fintype (F t)]
  (Ω K : Sigma F → Type) [∀ i,Fintype (Ω i)] [∀ i,DecidableEq (Ω i)]
  [∀ i,Fintype (K i)] [∀ i,DecidableEq (K i)]
  (support : Sigma F → Finset P)
  (primitive : ∀ i : Sigma F,
    Instrument (Basis (Selected (support i))) (Basis (Selected (support i))) (Ω i) (K i))

/-- The actual zero-prepared temporal chronology, followed by its quantum
end selector rather than the classical-record trace of the whole pool. -/
def temporal (S : LegalSchedule order) (w : List (Action order a F))
    (out : Finset (P ⊕ Fin a)) (rho : Density (R × Basis P)) :=
  run ((Instrument.ofChannel (prepare (P:=P) a)).comp
    (TemporalSource.program Ω K support primitive S w)) out rho

theorem temporal_reference (S : LegalSchedule order) (w : List (Action order a F))
    (out : Finset (P ⊕ Fin a)) (rho : Density (R × Basis P)) :
    temporal Ω K support primitive S w out rho =
      ((outputFamily out).withReference R).apply
        (((TemporalSource.program Ω K support primitive S w).forget.withReference R).apply
          (((prepare a).withReference R).apply rho)) := by
  rw [temporal,run_reference,Instrument.quantum_comp_reference,
    Instrument.ofChannel_quantum_reference]

/-- Every individual completed branch retains all Ref/E_F entries before
the selected-output trace. Null branches require no cancellation. -/
theorem temporal_branch (S : LegalSchedule order) (w : List (Action order a F))
    (out : Finset (P ⊕ Fin a)) (h : VisibleHistory Ω w) (X : CMatrix (R × Basis P) _) :
    ((finish ((Instrument.ofChannel (prepare (P:=P) a)).comp
      (TemporalSource.program Ω K support primitive S w)) out).withReference R).branch (((),h),()) X =
      ((Instrument.ofChannel (outputFamily out)).withReference R).branch ()
        (branchFold (fun i => (instruction Ω K support primitive S i).withReference R) w h
          (((Instrument.ofChannel (prepare (P:=P) a)).withReference R).branch () X)) := by
  rw [finish,reference_comp_branch,reference_comp_branch,TemporalSource.program_reference_branch]

private theorem quantum_matrix {I O Ψ L : Type} [Fintype I] [DecidableEq I]
    [Fintype O] [DecidableEq O] [Fintype Ψ] [DecidableEq Ψ] [Fintype L]
    (M : Instrument I O Ψ L) (rho : Density (R × I)) :
    ((M.forget.withReference R).apply rho).matrix =
      ∑ h : Ψ,(M.withReference R).branch h rho.matrix := by
  exact (Instrument.branch_sum (M.withReference R) rho.matrix).symm

/-- The accepted branch-level chronology return earns its unconditional
quantum return by summing the ACTUAL complete visible histories. -/
theorem native_word_quantum (S : LegalSchedule order) (t : Fin (n+1))
    (w : List (MultiInstruction (Radiation order t.val ⊕ Fin a)))
    (rho : Density (R × Physical P a)) :
    (((TemporalSource.program Ω K support primitive S (liftWord t w)).forget.withReference R).apply rho).reindex
      (referenceChart R t) =
      ((multiProgram w).forget.withReference (R × Basis (Hole order t.val))).apply
        (rho.reindex (referenceChart R t)) := by
  apply density_ext
  change relocate (referenceChart R t) _ = _
  rw [quantum_matrix,relocate_sum,quantum_matrix]
  simp_rw [native_word_reference_branch Ω K support primitive S]
  exact Fintype.sum_equiv (TemporalNativeReturn.historyEquiv Ω t w) _ _ (fun _ => rfl)

/-- Full original source/cut chart, before adjoining fresh wires. -/
def currentChart (t : Fin (n+1)) :
    (R × Basis P) ≃ ((R × Basis (Hole order t.val)) × Basis (Radiation order t.val)) :=
  (Equiv.prodCongr (Equiv.refl R)
    ((cutBasisEquiv (physicalCut order t.val)).trans (Equiv.prodComm _ _))).trans
      (Equiv.prodAssoc _ _ _).symm

/-- This is the genuine physical zero preparation at the original cut,
transported to the literal new native alphabet. -/
theorem prepared_at_cut (t : Fin (n+1)) (rho : Density (R × Basis P)) :
    ((((prepare (P:=P) a).withReference R).apply rho).reindex (referenceChart R t)) =
      (((ancillaPrepare (W:=Radiation order t.val) a).withReference
        (R × Basis (Hole order t.val))).apply (rho.reindex (currentChart t))).reindex
          (Equiv.prodCongr (Equiv.refl _) (wireBasisEquiv (NativeRelabel.oldWireEquiv _ a))) := by
  let e := NativeRelabel.oldWireEquiv (Radiation order t.val) a
  have hp (Q : Type) [Fintype Q] [DecidableEq Q]
      (sigma : Density (Q × Basis (Radiation order t.val))) :
      ((appendBasisFamily (sumBasisEquiv (Radiation order t.val) (Fin a))
        (zeroWord (Fin a))).withReference Q).apply sigma =
        (((ancillaPrepare (W:=Radiation order t.val) a).withReference Q).apply sigma).reindex
          (Equiv.prodCongr (Equiv.refl Q) (wireBasisEquiv e)) := by
    apply NativeOutput.kraus_output_reindex_reference
    intro k b x
    cases k
    have h := NativeOutput.native_prepare_operator_aux (W:=Radiation order t.val)
      a (Equiv.refl (Fin a)) ((wireBasisEquiv e).symm b) x
    simpa [e,NativeRelabel.oldWireEquiv,wireBasisEquiv,Function.comp_def] using h.symm
  rw [← hp]
  apply density_reindex_injective
    (referenceTraceChart (R × Basis (Hole order t.val))
      (sumBasisEquiv (Radiation order t.val) (Fin a)))
  rw [appendBasisFamily_reference,density_reindex_trans]
  have hd : (referenceChart (order:=order) (a:=a) R t).trans
      (referenceTraceChart (R × Basis (Hole order t.val))
        (sumBasisEquiv (Radiation order t.val) (Fin a))) =
      (referenceTraceChart R (sumBasisEquiv P (Fin a))).trans
        (Equiv.prodCongr (currentChart (R:=R) t) (Equiv.refl (Basis (Fin a)))) := by
    apply Equiv.ext
    rintro ⟨r,b⟩
    rfl
  rw [hd,← density_reindex_trans,prepare_reference]
  apply density_ext
  rfl

/-- The actual end chart retains Hole as a reference factor and the selected
old native physical/fresh wires. The sole traced factor is their complement. -/
def endChart (t : Fin (n+1)) (out : Finset (AncillaWires (Radiation order t.val) a)) :
    Physical P a ≃
      ((Basis (Hole order t.val) × Basis (Selected out)) × Basis (Unselected out)) :=
  ((nativeChart order a t.val).trans
    (Equiv.prodCongr (Equiv.refl _)
      (wireBasisEquiv (NativeRelabel.oldWireEquiv (Radiation order t.val) a)).symm)).trans
      ((Equiv.prodCongr (Equiv.refl _) (outputChart out)).trans (Equiv.prodAssoc _ _ _).symm)

def endSelector (t : Fin (n+1)) (out : Finset (AncillaWires (Radiation order t.val) a)) :=
  traceFamily (endChart (order:=order) t out)

theorem end_selector_reference (t : Fin (n+1))
    (out : Finset (AncillaWires (Radiation order t.val) a)) (rho : Density (R × Physical P a)) :
    (((endSelector t out).withReference R).apply rho).reindex (Equiv.prodAssoc _ _ _).symm =
      ((outputFamily out).withReference (R × Basis (Hole order t.val))).apply
        ((rho.reindex (referenceChart R t)).reindex
          (Equiv.prodCongr (Equiv.refl _)
            (wireBasisEquiv (NativeRelabel.oldWireEquiv _ a)).symm)) := by
  rw [endSelector,traceFamily_reference,output_reference]
  rw [← density_marginal_reindex_prod _ (Equiv.prodAssoc _ _ _).symm
    (Equiv.refl (Basis (Unselected out)))]
  simp only [density_reindex_trans]
  rfl

/-- An actual completed instrument with quantum end selection, not the old
all-ancilla discard. Input preparation, word, and output are independently
specified by the original code and the actual source clock. -/
def atCut (S : LegalSchedule order) (t : Fin (n+1))
    (w : List (MultiInstruction (AncillaWires (Radiation order t.val) a)))
    (out : Finset (AncillaWires (Radiation order t.val) a))
    (rho : Density (R × Basis P)) :=
  (((((Instrument.ofChannel (prepare (P:=P) a)).comp
    (TemporalSource.program Ω K support primitive S
      (liftWord t (NativeRelabel.relabelWord (NativeRelabel.oldWireEquiv _ a) w)))).comp
        (Instrument.ofChannel (endSelector t out))).forget.withReference R).apply rho).reindex
          (Equiv.prodAssoc _ _ _).symm

private theorem relabel_quantum {W V Q : Type} [Fintype W] [DecidableEq W]
    [Fintype V] [DecidableEq V] [Fintype Q] [DecidableEq Q]
    (e : W ≃ V) (w : List (MultiInstruction W)) (rho : Density (Q × Basis W)) :
    ((multiProgram (NativeRelabel.relabelWord e w)).forget.withReference Q).apply
      (rho.reindex (Equiv.prodCongr (Equiv.refl Q) (wireBasisEquiv e))) =
      (((multiProgram w).forget.withReference Q).apply rho).reindex
        (Equiv.prodCongr (Equiv.refl Q) (wireBasisEquiv e)) := by
  let E := Equiv.prodCongr (Equiv.refl Q) (wireBasisEquiv e)
  apply density_ext
  change _ = relocate E _
  rw [quantum_matrix,quantum_matrix,relocate_sum]
  symm
  apply Fintype.sum_equiv (NativeRelabel.historyEquiv e w)
  intro h
  simp only [Instrument.branch,krausMap,Fintype.sum_unique]
  rw [NativeRelabel.word_reference_operator]
  change relocate E _ = relocate E _ * relocate E _ * (relocate E _)ᴴ
  rw [← relocate_adjoint,← relocate_mul,← relocate_mul]

/-- The actual original-P preparation/chronology/end-selector composition
equals the OLD code's real quantum output at the SAME source cut. This is
uniform in ancillary count, in particular the literal zero branch. -/
theorem at_cut_return (S : LegalSchedule order) (t : Fin (n+1))
    (w : List (MultiInstruction (AncillaWires (Radiation order t.val) a)))
    (out : Finset (AncillaWires (Radiation order t.val) a))
    (rho : Density (R × Basis P)) :
    atCut Ω K support primitive S t w out rho =
      realizedQuantum a w out (rho.reindex (currentChart t)) := by
  unfold atCut
  rw [Instrument.quantum_comp_reference,Instrument.ofChannel_quantum_reference,
    end_selector_reference,Instrument.quantum_comp_reference,
    Instrument.ofChannel_quantum_reference,native_word_quantum Ω K support primitive S,
    prepared_at_cut,relabel_quantum]
  have inverse_chart :
      (Equiv.prodCongr (Equiv.refl (R × Basis (Hole order t.val)))
        (wireBasisEquiv (NativeRelabel.oldWireEquiv (Radiation order t.val) a))).symm =
      Equiv.prodCongr (Equiv.refl (R × Basis (Hole order t.val)))
        (wireBasisEquiv (NativeRelabel.oldWireEquiv (Radiation order t.val) a)).symm := rfl
  rw [← inverse_chart,density_reindex_symm]
  exact (realized_quantum_return _ _ _ _).symm

variable {D : Type} [Fintype D] [DecidableEq D]

/-- This code's actual word and selected physical/fresh output, with only
its declared WIRE chart applied. Hole remains an untouched quantum factor. -/
def codeAtCut {cap depth : ℕ} (S : LegalSchedule order) (t : Fin (n+1))
    (c : QuantumCode (Radiation order t.val) D cap depth) (rho : Density (R × Basis P)) :=
  (atCut Ω K support primitive S t c.1.2.1.val c.1.2.2.1 rho).reindex
    (Equiv.prodCongr (Equiv.refl _) (wireBasisEquiv c.2))

theorem code_reference_return {cap depth : ℕ} (S : LegalSchedule order) (t : Fin (n+1))
    (c : QuantumCode (Radiation order t.val) D cap depth) (rho : Density (R × Basis P)) :
    codeAtCut Ω K support primitive S t c rho =
      ((quantumCodeFamily c).withReference (R × Basis (Hole order t.val))).apply
        (rho.reindex (currentChart t)) := by
  have h := at_cut_return Ω K support primitive S t c.1.2.1.val c.1.2.2.1 rho
  exact (congrArg
    (fun sigma : Density ((R × Basis (Hole order t.val)) × Basis (Selected c.1.2.2.1)) =>
      sigma.reindex (Equiv.prodCongr (Equiv.refl _) (wireBasisEquiv c.2))) h).trans
    (NativeOutput.quantumCodeFamily_reference (R:=R × Basis (Hole order t.val))
      c (rho.reindex (currentChart t))).symm

private def middleChart {Q B I : Type} : ((Q × B) × I) ≃ ((Q × I) × B) where
  toFun x := ((x.1.1,x.2),x.1.2)
  invFun x := ((x.1.1,x.2),x.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Trace only the Hole spectator when comparing with the operational
reference/radiation code. This preserves the entire original R factor. -/
def dropHole {Q B I : Type} [Fintype Q] [DecidableEq Q] [Fintype B] [DecidableEq B]
    [Fintype I] [DecidableEq I] (rho : Density ((Q × B) × I)) : Density (Q × I) :=
  (rho.reindex middleChart).marginalRight

private theorem drop_channel {Q B I O L : Type}
    [Fintype Q] [DecidableEq Q] [Fintype B] [DecidableEq B]
    [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O] [Fintype L]
    (C : KrausFamily I O L) (rho : Density ((Q × B) × I)) :
    dropHole ((C.withReference (Q × B)).apply rho) =
      (C.withReference Q).apply (dropHole rho) := by
  apply density_ext
  ext ⟨r,o⟩ ⟨s,p⟩
  change (∑ h : B,((C.withReference (Q × B)).apply rho).matrix ((r,h),o) ((s,h),p)) = _
  simp_rw [KrausFamily.withReference_entry]
  change (∑ h : B,∑ k,∑ i,∑ j,C.op k o i*rho.matrix ((r,h),i) ((s,h),j)*star (C.op k p j)) =
    ∑ k,∑ i,∑ j,C.op k o i*(∑ h : B,rho.matrix ((r,h),i) ((s,h),j))*star (C.op k p j)
  simp_rw [Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  exact Finset.sum_comm

/-- Arbitrary correlated original state: the operational quantum output is
the same old code run on its actual reference/current-radiation input. -/
theorem code_operational_return {cap depth : ℕ} (S : LegalSchedule order) (t : Fin (n+1))
    (c : QuantumCode (Radiation order t.val) D cap depth)
    (rho : Density (Basis D × Basis P)) :
    dropHole (codeAtCut Ω K support primitive S t c rho) =
      quantumCodeRun c (dropHole (rho.reindex (currentChart t))) := by
  rw [code_reference_return,drop_channel,quantumCodeFamily_run]

/-- The fidelity predicates belong to THAT SAME selected-output code. This
transfers exact and bounded-tolerance success; it does not assert success. -/
theorem code_fidelity_return {cap depth : ℕ} (S : LegalSchedule order) (t : Fin (n+1))
    (c : QuantumCode (Radiation order t.val) D cap depth)
    (rho : Density (Basis D × Basis P)) (epsilon : ℝ) :
    (dropHole (codeAtCut Ω K support primitive S t c rho)=bellDensity (Basis D) ↔
      QuantumExactSuccess (dropHole (rho.reindex (currentChart t))) c) ∧
    ((0≤epsilon ∧ epsilon≤1 ∧ 1-epsilon≤
      quantumBellFidelity (dropHole (codeAtCut Ω K support primitive S t c rho))) ↔
      QuantumApproxSuccess (dropHole (rho.reindex (currentChart t))) c epsilon) := by
  rw [code_operational_return]
  exact ⟨Iff.rfl,Iff.rfl⟩

/-- Gate-only coherent codes retain their identical output and fidelity
predicates as a subclass of the full native measurement language. -/
theorem coherent_output_return {cap depth : ℕ} (S : LegalSchedule order) (t : Fin (n+1))
    (c : CoherentCircuit.Code (Radiation order t.val) D cap depth)
    (rho : Density (Basis D × Basis P)) :
    dropHole (codeAtCut Ω K support primitive S t c.val rho) =
      CoherentCircuit.run c (dropHole (rho.reindex (currentChart t))) := by
  rw [code_operational_return,CoherentCircuit.run_same_quantum_output]

/-- The EXACT native word's original charges survive both wire transport
and temporal clock tagging. Selection is the original output interface,
not an additional gate or measurement instruction. -/
theorem code_bill_return {cap depth : ℕ} (t : Fin (n+1))
    (c : QuantumCode (Radiation order t.val) D cap depth) :
    let w := c.1.2.1.val
    let v := NativeRelabel.relabelWord (NativeRelabel.oldWireEquiv _ c.1.1.val) w
    (liftWord (F:=F) t v).length=w.length ∧
    wordCost (nativeWordCost (fun _ _ => 1)) (liftWord (F:=F) t v)=w.length ∧
    wordCost (nativeWordCost (fun _ i => if i.isGate then 1 else 0)) (liftWord (F:=F) t v)=multiGateDepth w ∧
    wordCost (nativeWordCost (fun _ i => i.gateCount)) (liftWord (F:=F) t v)=multiGateCount w ∧
    wordCost (nativeWordCost (fun _ i => if i.isGate then 0 else 1)) (liftWord (F:=F) t v)=multiMeasurementRounds w ∧
    wordCost (nativeWordCost (fun _ i => i.tCount)) (liftWord (F:=F) t v)=multiTCount w ∧
    wordCost infallerCost (liftWord (F:=F) t v)=0 := by
  dsimp only
  have hb := NativeRelabel.word_bill (NativeRelabel.oldWireEquiv _ c.1.1.val) c.1.2.1.val
  have hr := liftWord_resources (F:=F) t
    (NativeRelabel.relabelWord (NativeRelabel.oldWireEquiv _ c.1.1.val) c.1.2.1.val)
  simpa only [hb.1,hb.2.2.1,hb.2.2.2.1,hb.2.2.2.2.1,hb.2.2.2.2.2.1] using hr

end SixBirdsBH.Closure.Translation.QuantumOutput

namespace SixBirdsBH.Closure.Translation.QuantumOutput

open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
open SixBirdsBH.Instruments SixBirdsBH.Decoding SixBirdsBH.Limits.NativeWordSource
open SixBirdsBH.Closure.TemporalProgram SixBirdsBH.Closure.TemporalSource
open SixBirdsBH.Closure.TemporalNativeReturn

variable {P R D : Type} {m : ℕ} [Fintype P] [DecidableEq P]
  [Fintype R] [DecidableEq R] [Fintype D] [DecidableEq D]
  {order : P ≃ Fin (m+1)} {a : ℕ} {F : Fin (m+2) → Type} [∀ t,Fintype (F t)]
  (Ω K : Sigma F → Type) [∀ i,Fintype (Ω i)] [∀ i,DecidableEq (Ω i)]
  [∀ i,Fintype (K i)] [∀ i,DecidableEq (K i)]
  (support : Sigma F → Finset P)
  (primitive : ∀ i : Sigma F,
    Instrument (Basis (Selected (support i))) (Basis (Selected (support i))) (Ω i) (K i))

/-- The same end selector also composes with the actual non-Clifford source
program, including words containing its evolution/infaller instructions. -/
def nativeTemporal (S : NativeSchedule order) (w : List (Action order a F))
    (out : Finset (P ⊕ Fin a)) (rho : Density (R × Basis P)) :=
  run ((Instrument.ofChannel (prepare (P:=P) a)).comp
    (NativeEvolution.program Ω K support primitive S w)) out rho

private theorem native_only_program (S : NativeSchedule order) (t : Fin (m+2))
    (w : List (MultiInstruction (Radiation order t.val ⊕ Fin a))) :
    NativeEvolution.program Ω K support primitive S (liftWord t w) =
      TemporalSource.program Ω K support primitive (⟨fun _ => []⟩ : LegalSchedule order)
        (liftWord t w) := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    change (nativeInstrument order a t.val i).comp
      (NativeEvolution.program Ω K support primitive S (liftWord t w)) =
      (nativeInstrument order a t.val i).comp
        (TemporalSource.program Ω K support primitive (⟨fun _ => []⟩ : LegalSchedule order)
          (liftWord t w))
    rw [ih]

/-- Original native source interpretation at ANY declared cut, with the
actual old code's selected fresh/physical outputs and no source replacement. -/
def nativeAtCut (S : NativeSchedule order) (t : Fin (m+2))
    (w : List (MultiInstruction (AncillaWires (Radiation order t.val) a)))
    (out : Finset (AncillaWires (Radiation order t.val) a)) (rho : Density (R × Basis P)) :=
  (((((Instrument.ofChannel (prepare (P:=P) a)).comp
    (NativeEvolution.program Ω K support primitive S
      (liftWord t (NativeRelabel.relabelWord (NativeRelabel.oldWireEquiv _ a) w)))).comp
        (Instrument.ofChannel (endSelector t out))).forget.withReference R).apply rho).reindex
          (Equiv.prodAssoc _ _ _).symm

/-- Native and old legal interpretations have identical actual native
instruction arms. This structural equality consumes the earlier return;
it does not replace the actual non-Clifford source density at this cut. -/
theorem native_at_cut_return (S : NativeSchedule order) (t : Fin (m+2))
    (w : List (MultiInstruction (AncillaWires (Radiation order t.val) a)))
    (out : Finset (AncillaWires (Radiation order t.val) a)) (rho : Density (R × Basis P)) :
    nativeAtCut Ω K support primitive S t w out rho =
      realizedQuantum a w out (rho.reindex (currentChart t)) := by
  unfold nativeAtCut
  rw [native_only_program Ω K support primitive S]
  exact at_cut_return Ω K support primitive (⟨fun _ => []⟩ : LegalSchedule order) t w out rho

def nativeCodeAtCut {cap depth : ℕ} (S : NativeSchedule order) (t : Fin (m+2))
    (c : QuantumCode (Radiation order t.val) D cap depth) (rho : Density (R × Basis P)) :=
  (nativeAtCut Ω K support primitive S t c.1.2.1.val c.1.2.2.1 rho).reindex
    (Equiv.prodCongr (Equiv.refl _) (wireBasisEquiv c.2))

/-- SAME native code/output and exact or threshold predicate. The density
argument is arbitrary, so actual NativeEvolution source cuts instantiate it
without a new source assumption or a terminal-only restriction. -/
theorem native_code_fidelity_return {cap depth : ℕ} (S : NativeSchedule order) (t : Fin (m+2))
    (c : QuantumCode (Radiation order t.val) D cap depth)
    (rho : Density (Basis D × Basis P)) (epsilon : ℝ) :
    dropHole (nativeCodeAtCut Ω K support primitive S t c rho) =
      quantumCodeRun c (dropHole (rho.reindex (currentChart t))) ∧
    (dropHole (nativeCodeAtCut Ω K support primitive S t c rho)=bellDensity (Basis D) ↔
      QuantumExactSuccess (dropHole (rho.reindex (currentChart t))) c) ∧
    ((0≤epsilon ∧ epsilon≤1 ∧ 1-epsilon≤
      quantumBellFidelity (dropHole (nativeCodeAtCut Ω K support primitive S t c rho))) ↔
      QuantumApproxSuccess (dropHole (rho.reindex (currentChart t))) c epsilon) := by
  have hf : nativeCodeAtCut Ω K support primitive S t c rho =
      ((quantumCodeFamily c).withReference (Basis D × Basis (Hole order t.val))).apply
        (rho.reindex (currentChart t)) := by
    have h := native_at_cut_return Ω K support primitive S t c.1.2.1.val c.1.2.2.1 rho
    exact (congrArg
      (fun sigma : Density ((Basis D × Basis (Hole order t.val)) × Basis (Selected c.1.2.2.1)) =>
        sigma.reindex (Equiv.prodCongr (Equiv.refl _) (wireBasisEquiv c.2))) h).trans
      (NativeOutput.quantumCodeFamily_reference (R:=Basis D × Basis (Hole order t.val))
        c (rho.reindex (currentChart t))).symm
  have ho : dropHole (nativeCodeAtCut Ω K support primitive S t c rho) =
      quantumCodeRun c (dropHole (rho.reindex (currentChart t))) := by
    rw [hf,drop_channel,quantumCodeFamily_run]
  refine ⟨ho,?_,?_⟩ <;> rw [ho] <;> exact Iff.rfl

#print axioms finish
#print axioms run
#print axioms run_reference
#print axioms run_trace
#print axioms temporal
#print axioms temporal_reference
#print axioms temporal_branch
#print axioms native_word_quantum
#print axioms currentChart
#print axioms prepared_at_cut
#print axioms endChart
#print axioms endSelector
#print axioms end_selector_reference
#print axioms atCut
#print axioms at_cut_return
#print axioms codeAtCut
#print axioms code_reference_return
#print axioms dropHole
#print axioms code_operational_return
#print axioms code_fidelity_return
#print axioms coherent_output_return
#print axioms code_bill_return
#print axioms nativeTemporal
#print axioms nativeAtCut
#print axioms native_at_cut_return
#print axioms nativeCodeAtCut
#print axioms native_code_fidelity_return

end SixBirdsBH.Closure.Translation.QuantumOutput

