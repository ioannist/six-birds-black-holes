import SixBirdsBH.Decoding.NativeClassicalOutput.Code

/-!
The classical implementation interface in C.5: a fixed gate-layer circuit,
fresh zero ancillas, computational readout and an unrestricted classical map.
The native code charges measurement rounds separately from gate layers.
The full measured register includes the declared fresh ancillas, as in the
P25/P33 execution contracts. The quantum output selector is a different field.

This file does not identify an arbitrary infalling instrument with a Bell
measurement, assume a common history for incompatible experiments, or infer
coherent recovery from a classical record.
-/
noncomputable section
open scoped BigOperators Matrix Kronecker
namespace SixBirdsBH.Access.BoundedImplementation
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
  SixBirdsBH.Instruments SixBirdsBH.Decoding
open SixBirdsBH.Decoding.NativeClassicalOutput

variable {W B : Type*} [Fintype W] [DecidableEq W]
  [Fintype B] [DecidableEq B]

local instance nonemptyDecidable (V : Type*) : Decidable (Nonempty V) :=
  Classical.propDecidable _

/-- Syntax is fixed independently of the input state or the desired target.
All measured bits are available to `handle`; `output` controls only the
remaining quantum output and is not a classical-processing budget. -/
structure CircuitCode (W B : Type*) [Fintype W] [DecidableEq W]
    (cap D : ℕ) where
  ancillas : Fin (cap+1)
  layers : List (GateLayer (AncillaWires W ancillas.val))
  depth_le : layers.length≤D
  output : Finset (AncillaWires W ancillas.val)
  handle : Basis (AncillaWires W ancillas.val) → B

def circuitLaw {cap D : ℕ} (c : CircuitCode W B cap D)
    (ρ : Density (Basis W)) : FiniteLaw B :=
  (diagonalLaw (((ancillaPrepare c.ancillas.val).apply ρ).encode
    (layerWordMatrix c.layers) (layer_word_isometry c.layers))).push c.handle

theorem push_constant {I O : Type*} [Fintype I] [Fintype O] [DecidableEq O]
    (μ : FiniteLaw I) (b : O) : μ.push (fun _ => b)=FiniteLaw.point b := by
  apply FiniteLaw.ext
  intro z
  by_cases h : b=z
  · subst z
    simp [FiniteLaw.push,FiniteLaw.point,μ.total]
  · simp [FiniteLaw.push,FiniteLaw.point,h,Ne.symm h]

theorem layer_instruction_bill {V : Type*} [Fintype V] [DecidableEq V]
    (w : List (GateLayer V)) :
    multiGateDepth (layerInstructions w)=w.length ∧
      multiMeasurementRounds (layerInstructions w)=0 ∧
      multiDepth (layerInstructions w)=w.length := by
  induction w with
  | nil => simp [layerInstructions,multiGateDepth,multiMeasurementRounds,multiDepth]
  | cons g w ih =>
    simpa [layerInstructions,multiGateDepth,multiMeasurementRounds,multiDepth,
      MultiInstruction.isGate] using ih

/-- The empty-register branch has one possible bit string and needs no
measurement. No unknown state is inspected to select either branch. -/
def compile {cap D : ℕ} (c : CircuitCode W B cap D) : MultiCode W B cap (D+1) :=
  ⟨c.ancillas,
    if h : Nonempty (AncillaWires W c.ancillas.val) then
      ⟨⟨terminalZProgram (Classical.choice h) c.layers,
        (mem_multiBoundedWords _ _).mpr (by
          rw [(terminal_z_cost _ _).2.2]
          exact Nat.add_le_add_right c.depth_le 1)⟩,
        c.output,c.handle ∘ terminalZOutcome (Classical.choice h) c.layers⟩
    else
      ⟨⟨layerInstructions c.layers,(mem_multiBoundedWords _ _).mpr (by
          rw [(layer_instruction_bill c.layers).2.2]
          exact c.depth_le.trans (Nat.le_succ D))⟩,
        c.output,fun _ => c.handle (zeroWord _)⟩⟩

theorem compile_ancillas {cap D : ℕ} (c : CircuitCode W B cap D) :
    (compile c).1=c.ancillas := rfl

theorem compile_bill {cap D : ℕ} (c : CircuitCode W B cap D) :
    multiGateDepth (compile c).2.1.val=c.layers.length ∧
    multiMeasurementRounds (compile c).2.1.val=
      (if Nonempty (AncillaWires W c.ancillas.val) then 1 else 0) ∧
    multiDepth (compile c).2.1.val=c.layers.length+
      (if Nonempty (AncillaWires W c.ancillas.val) then 1 else 0) := by
  by_cases h : Nonempty (AncillaWires W c.ancillas.val)
  · simp only [compile,dif_pos h,if_pos h]
    exact terminal_z_cost (Classical.choice h) c.layers
  · simp only [compile,dif_neg h,if_neg h,Nat.add_zero]
    exact layer_instruction_bill c.layers

theorem compile_law {cap D : ℕ} (c : CircuitCode W B cap D)
    (ρ : Density (Basis W)) : codeReadout (compile c) ρ=circuitLaw c ρ := by
  unfold compile
  split_ifs with h
  · change realizedReadout c.ancillas.val
      (terminalZProgram (Classical.choice h) c.layers) c.output
      (c.handle ∘ terminalZOutcome (Classical.choice h) c.layers) ρ=_
    rw [realized_readout_return]
    exact terminal_z_diagonal_law _ _ _ _
  · change realizedReadout c.ancillas.val (layerInstructions c.layers) c.output
      (fun _ => c.handle (zeroWord _)) ρ=_
    rw [realized_readout_return]
    change ((multiProgram (layerInstructions c.layers)).outcomeLaw
      ((ancillaPrepare c.ancillas.val).apply ρ)).push
      (fun _ => c.handle (zeroWord _))=_
    rw [push_constant]
    unfold circuitLaw
    have hc : c.handle=(fun _ => c.handle (zeroWord _)) := by
      funext x
      have hx : x=zeroWord (AncillaWires W c.ancillas.val) := by
        funext q
        exact (h ⟨q⟩).elim
      rw [hx]
    rw [hc,push_constant]

/-- An arbitrary function of the complete native history is exactly a
function of the complete terminal bit string: gate outcomes are forced.
This earns the reverse direction, rather than restricting the handler. -/
theorem whole_history_handler {V : Type*} [Fintype V] [DecidableEq V]
    (q : V) (w : List (GateLayer V))
    (f : MultiHistory (terminalZProgram q w) → B) :
    ∃ g : Basis V → B,∀ h,g (terminalZOutcome q w h)=f h := by
  exact ⟨f ∘ (terminalZOutcome q w).symm,fun h => by simp⟩

theorem whole_history_readout {V : Type*} [Fintype V] [DecidableEq V]
    (q : V) (w : List (GateLayer V))
    (f : MultiHistory (terminalZProgram q w) → B) (ρ : Density (Basis V)) :
    multiReadout (terminalZProgram q w) f ρ=
      terminalZReadout q w (f ∘ (terminalZOutcome q w).symm) ρ := by
  have hf : f=(f ∘ (terminalZOutcome q w).symm) ∘ terminalZOutcome q w := by
    funext h
    simp
  conv_lhs => rw [hf]
  rfl

theorem terminal_native_has_circuit {cap D a : ℕ} (ha : a≤cap)
    (q : AncillaWires W a) (w : List (GateLayer (AncillaWires W a)))
    (hw : w.length≤D) (out : Finset (AncillaWires W a))
    (f : MultiHistory (terminalZProgram q w) → B) :
    ∃ c : CircuitCode W B cap D,c.ancillas.val=a ∧
      HEq c.layers w ∧ HEq c.output out ∧ ∀ ρ,
      circuitLaw c ρ=realizedReadout a (terminalZProgram q w) out f ρ := by
  let c : CircuitCode W B cap D :=
    ⟨⟨a,by omega⟩,w,hw,out,f ∘ (terminalZOutcome q w).symm⟩
  refine ⟨c,rfl,HEq.rfl,HEq.rfl,fun ρ => ?_⟩
  rw [realized_readout_return,whole_history_readout,terminal_z_diagonal_law]
  rfl

/-- The same classical record may include an infalling coordinate. The
coordinate is retained intact, and the inverse changes only forced history
coordinates. This statement alone supplies no physical infaller recognition. -/
theorem whole_joint_record_factorization {H I T V : Type*}
    [Fintype V] [DecidableEq V]
    (q : V) (w : List (GateLayer V))
    (inside : H → I) (history : H → MultiHistory (terminalZProgram q w))
    (target : H → T) :
    (∃ f : I × MultiHistory (terminalZProgram q w) → T,
      ∀ h,f (inside h,history h)=target h) ↔
    (∃ g : I × Basis V → T,
      ∀ h,g (inside h,terminalZOutcome q w (history h))=target h) := by
  constructor
  · rintro ⟨f,hf⟩
    refine ⟨fun p => f (p.1,(terminalZOutcome q w).symm p.2),fun h => ?_⟩
    simpa only [Equiv.symm_apply_apply] using hf h
  · rintro ⟨g,hg⟩
    exact ⟨fun p => g (p.1,terminalZOutcome q w p.2),hg⟩

/-- Only the circuit syntax and register size occur in this recognizer.
It excludes intermediate measurements and adaptive quantum control. -/
def CircuitWord {V : Type*} [Fintype V] [DecidableEq V]
    (D : ℕ) (p : List (MultiInstruction V)) : Prop :=
  (∃ q : V,∃ w : List (GateLayer V),w.length≤D ∧ p=terminalZProgram q w) ∨
  (¬Nonempty V ∧ ∃ w : List (GateLayer V),w.length≤D ∧ p=layerInstructions w)

theorem compile_word {cap D : ℕ} (c : CircuitCode W B cap D) :
    CircuitWord D (compile c).2.1.val := by
  by_cases h : Nonempty (AncillaWires W c.ancillas.val)
  · simp only [compile,dif_pos h]
    exact Or.inl ⟨Classical.choice h,c.layers,c.depth_le,rfl⟩
  · simp only [compile,dif_neg h]
    exact Or.inr ⟨h,c.layers,c.depth_le,rfl⟩

def gateHistoryDefault {V : Type*} [Fintype V] [DecidableEq V] :
    (w : List (GateLayer V)) → MultiHistory (layerInstructions w)
  | [] => PUnit.unit
  | _::w => (PUnit.unit,gateHistoryDefault w)

theorem gate_history_subsingleton {V : Type*} [Fintype V] [DecidableEq V]
    (w : List (GateLayer V)) : Subsingleton (MultiHistory (layerInstructions w)) := by
  induction w with
  | nil => exact inferInstanceAs (Subsingleton PUnit)
  | cons g w ih =>
    letI := ih
    exact inferInstanceAs (Subsingleton (PUnit × MultiHistory (layerInstructions w)))

theorem gate_only_native_has_circuit {cap D a : ℕ} (ha : a≤cap)
    (w : List (GateLayer (AncillaWires W a))) (hw : w.length≤D)
    (out : Finset (AncillaWires W a))
    (f : MultiHistory (layerInstructions w) → B) :
    ∃ c : CircuitCode W B cap D,c.ancillas.val=a ∧
      HEq c.layers w ∧ HEq c.output out ∧ ∀ ρ,
      circuitLaw c ρ=realizedReadout a (layerInstructions w) out f ρ := by
  let c : CircuitCode W B cap D :=
    ⟨⟨a,by omega⟩,w,hw,out,fun _ => f (gateHistoryDefault w)⟩
  refine ⟨c,rfl,HEq.rfl,HEq.rfl,fun ρ => ?_⟩
  rw [realized_readout_return]
  have hf : f=(fun _ => f (gateHistoryDefault w)) := by
    letI := gate_history_subsingleton w
    funext h
    exact congrArg f (Subsingleton.elim h (gateHistoryDefault w))
  rw [hf]
  change (diagonalLaw _).push (fun _ => f (gateHistoryDefault w))=
    ((multiProgram (layerInstructions w)).outcomeLaw _).push
      (fun _ => f (gateHistoryDefault w))
  rw [push_constant,push_constant]

/-- Converse coverage for exactly the original terminal-circuit syntax,
including its empty-register branch and every native whole-history handler. -/
theorem native_circuit_has_circuit {cap D : ℕ}
    (c : MultiCode W B cap (D+1)) (hc : CircuitWord D c.2.1.val) :
    ∃ k : CircuitCode W B cap D,∀ ρ,circuitLaw k ρ=codeReadout c ρ := by
  rcases c with ⟨a,⟨p,hp⟩,out,f⟩
  change CircuitWord D p at hc
  rcases hc with ⟨q,w,hw,he⟩ | ⟨_,w,hw,he⟩
  · subst p
    obtain ⟨k,_,_,_,hk⟩ := terminal_native_has_circuit
      (W:=W) (B:=B) (D:=D) (Nat.le_of_lt_succ a.isLt) q w hw out f
    exact ⟨k,hk⟩
  · subst p
    obtain ⟨k,_,_,_,hk⟩ := gate_only_native_has_circuit
      (W:=W) (B:=B) (D:=D) (Nat.le_of_lt_succ a.isLt) w hw out f
    exact ⟨k,hk⟩

/-- The same code is uniform over the source family. No source label is an
argument of its classical handler. This is classical success only. -/
theorem bounded_classical_implementation_iff {S : Type*} (cap D : ℕ)
    (source : S → Density (Basis W)) (target : S → B) :
    (∃ c : CircuitCode W B cap D,∀ s,circuitLaw c (source s)=FiniteLaw.point (target s)) ↔
    (∃ c : MultiCode W B cap (D+1),CircuitWord D c.2.1.val ∧
      ∀ s,codeReadout c (source s)=FiniteLaw.point (target s)) := by
  constructor
  · rintro ⟨c,hc⟩
    exact ⟨compile c,compile_word c,fun s => (compile_law c (source s)).trans (hc s)⟩
  · rintro ⟨c,hw,hc⟩
    obtain ⟨k,hk⟩ := native_circuit_has_circuit c hw
    exact ⟨k,fun s => (hk (source s)).trans (hc s)⟩

theorem output_trace_preserves_record {cap D : ℕ}
    (c : CircuitCode W B cap D) (out : Finset (AncillaWires W c.ancillas.val))
    (ρ : Density (Basis W)) :
    codeReadout (compile {c with output := out}) ρ=codeReadout (compile c) ρ := by
  rw [compile_law,compile_law]
  rfl

/-- Relabel the actual terminal native instrument by its measured bit string.
Completeness follows from the actual history bijection, not from a requested
probability table. -/
def terminalBits {V : Type*} [Fintype V] [DecidableEq V]
    (q : V) (w : List (GateLayer V)) :
    Instrument (Basis V) (Basis V) (Basis V) Unit where
  op z k := (multiProgram (terminalZProgram q w)).op ((terminalZOutcome q w).symm z) k
  complete := by
    exact ((terminalZOutcome q w).symm.sum_comp (fun h =>
      ∑ k : Unit,((multiProgram (terminalZProgram q w)).op h k)ᴴ*
        (multiProgram (terminalZProgram q w)).op h k)).trans
      (multiProgram (terminalZProgram q w)).complete

theorem terminal_bits_operator {V : Type*} [Fintype V] [DecidableEq V]
    (q : V) (w : List (GateLayer V)) (z : Basis V) :
    (terminalBits q w).op z ()=(basisState z).matrix*layerWordMatrix w := by
  change programWord MultiInstruction.instrument (terminalZProgram q w)
    ((terminalZOutcome q w).symm z)=_
  unfold terminalZProgram
  rw [layer_final_word,allZ_operator]
  change (basisState (I:=Basis V)
    (terminalZOutcome q w ((terminalZOutcome q w).symm z))).matrix*
    layerWordMatrix w=_
  rw [Equiv.apply_symm_apply]

/-- All complex reference blocks are retained, including unnormalized
conditional blocks. No product-state hypothesis or division occurs. -/
theorem terminal_reference_branch {R V : Type*} [Fintype R] [DecidableEq R]
    [Fintype V] [DecidableEq V] (q : V) (w : List (GateLayer V))
    (h : MultiHistory (terminalZProgram q w))
    (P : CMatrix (R × Basis V) (R × Basis V)) :
    ((multiProgram (terminalZProgram q w)).withReference R).branch h P=
      ((terminalBits q w).withReference R).branch (terminalZOutcome q w h) P := by
  have hop : ((terminalBits q w).withReference R).op (terminalZOutcome q w h)=
      ((multiProgram (terminalZProgram q w)).withReference R).op h := by
    funext k
    change ((1 : CMatrix R R) ⊗ₖ (multiProgram (terminalZProgram q w)).op
      ((terminalZOutcome q w).symm (terminalZOutcome q w h)) k)=_
    rw [Equiv.symm_apply_apply]
    rfl
  simp only [Instrument.branch,hop]

/-- An actual preceding instrument may retain an infalling outcome and leave
arbitrary correlations with the exterior. Its coordinate and quantum action
are unchanged. This does not declare that instrument admissible in C.5. -/
theorem terminal_joint_probability {I R V Ω K : Type*}
    [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]
    [Fintype V] [DecidableEq V] [Fintype Ω] [DecidableEq Ω] [Fintype K]
    (q : V) (w : List (GateLayer V))
    (M : Instrument I (R × Basis V) Ω K) (ρ : Density I)
    (ω : Ω) (h : MultiHistory (terminalZProgram q w)) :
    (M.comp ((multiProgram (terminalZProgram q w)).withReference R)).probability (ω,h) ρ=
      (M.comp ((terminalBits q w).withReference R)).probability
        (ω,terminalZOutcome q w h) ρ := by
  unfold Instrument.probability
  rw [Instrument.comp_branch,Instrument.comp_branch,terminal_reference_branch]

theorem terminal_whole_joint_law {I R V Ω K : Type*}
    [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]
    [Fintype V] [DecidableEq V] [Fintype Ω] [DecidableEq Ω] [Fintype K]
    (q : V) (w : List (GateLayer V))
    (M : Instrument I (R × Basis V) Ω K) (ρ : Density I)
    (f : Ω × MultiHistory (terminalZProgram q w) → B) :
    ((M.comp ((multiProgram (terminalZProgram q w)).withReference R)).outcomeLaw ρ).push f=
      ((M.comp ((terminalBits q w).withReference R)).outcomeLaw ρ).push
        (fun p => f (p.1,(terminalZOutcome q w).symm p.2)) := by
  apply FiniteLaw.ext
  intro b
  change (∑ p,if f p=b then
    (M.comp ((multiProgram (terminalZProgram q w)).withReference R)).probability p ρ else 0)=
      ∑ p,if f (p.1,(terminalZOutcome q w).symm p.2)=b then
        (M.comp ((terminalBits q w).withReference R)).probability p ρ else 0
  simp only [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro ω _
  calc
    _=∑ h : MultiHistory (terminalZProgram q w),if f (ω,h)=b then
        (M.comp ((terminalBits q w).withReference R)).probability
          (ω,terminalZOutcome q w h) ρ else 0 := by
      apply Finset.sum_congr rfl
      intro h _
      rw [terminal_joint_probability]
    _=_ := by
      simpa only [Equiv.symm_apply_apply] using
        (terminalZOutcome q w).sum_comp (fun z : Basis V =>
          if f (ω,(terminalZOutcome q w).symm z)=b then
            (M.comp ((terminalBits q w).withReference R)).probability (ω,z) ρ else 0)

/-- Target-first zero-error recovery is unchanged by the actual history/bit
bijection. The target is an earlier measured outcome, not an input label. -/
theorem terminal_zeroerror_iff {I R V T J K : Type*}
    [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]
    [Fintype V] [DecidableEq V] [Fintype T] [DecidableEq T]
    [Fintype J] [DecidableEq J] [Fintype K]
    (q : V) (w : List (GateLayer V))
    (M : Instrument I (R × Basis V) (T × J) K)
    (ρ : Density I) (g : J × Basis V → T) :
    (∀ t j h,t≠g (j,terminalZOutcome q w h) →
      (M.comp ((multiProgram (terminalZProgram q w)).withReference R)).probability
        ((t,j),h) ρ=0) ↔
    (∀ t j z,t≠g (j,z) →
      (M.comp ((terminalBits q w).withReference R)).probability ((t,j),z) ρ=0) := by
  constructor
  · intro hn t j z hne
    have hz := hn t j ((terminalZOutcome q w).symm z) (by simpa using hne)
    rw [terminal_joint_probability] at hz
    simpa only [Equiv.apply_symm_apply] using hz
  · intro hb t j h hne
    rw [terminal_joint_probability]
    exact hb t j (terminalZOutcome q w h) hne

theorem gate_only_joint_probability {I R V Ω K : Type*}
    [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]
    [Fintype V] [DecidableEq V] [Fintype Ω] [DecidableEq Ω] [Fintype K]
    (w : List (GateLayer V)) (M : Instrument I (R × Basis V) Ω K)
    (ρ : Density I) (ω : Ω) (h : MultiHistory (layerInstructions w)) :
    (M.comp ((multiProgram (layerInstructions w)).withReference R)).probability (ω,h) ρ=
      M.probability ω ρ := by
  letI := gate_history_subsingleton w
  letI : Unique (MultiHistory (layerInstructions w)) :=
    { default := h,uniq := fun j => Subsingleton.elim j h }
  simpa only [Fintype.sum_unique] using
    Instrument.comp_probability_first M
      ((multiProgram (layerInstructions w)).withReference R) ρ ω

#print axioms compile_law
#print axioms compile_bill
#print axioms whole_history_readout
#print axioms whole_joint_record_factorization
#print axioms native_circuit_has_circuit
#print axioms bounded_classical_implementation_iff
#print axioms output_trace_preserves_record
#print axioms terminal_bits_operator
#print axioms terminal_reference_branch
#print axioms terminal_joint_probability
#print axioms terminal_whole_joint_law
#print axioms terminal_zeroerror_iff
#print axioms gate_only_joint_probability

end SixBirdsBH.Access.BoundedImplementation
