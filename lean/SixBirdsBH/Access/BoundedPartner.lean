import SixBirdsBH.Access.BoundedImplementation
import SixBirdsBH.Access.Partner.PhysicalF37
import SixBirdsBH.Access.Partner.NamedXX

/-! The SAME all-cap code and whole handler receive an actual circuit return.
The partner is measured FIRST, before fresh preparation or Bell/readout.
The exclusion remains the original cut2, sharp Bell/full-Z, G-prefix-zero class.
No broader infaller recognition, universal stochastic history, all-time result
or coherent recovery is asserted. The separate XX upper is already cheap. -/
noncomputable section
open scoped BigOperators Matrix Kronecker
namespace SixBirdsBH.Access.BoundedReturn
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
  SixBirdsBH.Instruments SixBirdsBH.Decoding SixBirdsBH.Access
open SixBirdsBH.Access.BoundedImplementation
open SixBirdsBH.Decoding.NativeClassicalOutput
open SixBirdsBH.Exploration.PartnerHistory SixBirdsBH.P74AllCapZero
open SixBirdsBH.P74AllCapTargetFirst SixBirdsBH.P74AllCapPhysicalF37
open SixBirdsBH.P74AllCapF37Return
open SixBirdsMetaMath.FoundationsIV.SelfReferenceLimits.Complementarity

variable {K : Type} {cap : ℕ}

/-- The actual Bell-left instrument followed by the circuit's terminal bits.
The exterior layers are fixed before the Bell outcome; only the handler uses it. -/
def bellThenBits (c : AllCapJointCode K cap) :=
  (luders (leftPOVM (J:=Basis (AncillaWires Bool c.a.val)) bellPOVM)
    (leftPOVM_projective bellPOVM bell_povm_projective)).comp
      ((terminalBits (oldWire c.a.val) c.gatePrefix).withReference BellOutcome)

def circuitContext (c : AllCapJointCode K cap) :=
  (Instrument.ofChannel ((physicalAppend c.a.val).withReference BellOutcome)).comp
    (bellThenBits c)

/-- The original physical target, before all added preparation/measurement. -/
def circuitTarget (c : AllCapJointCode K cap) :=
  (partnerLuders.withReference BellOutcome).comp (circuitContext c)

theorem bell_bits_operator (c : AllCapJointCode K cap) (b : BellOutcome)
    (z : Basis (AncillaWires Bool c.a.val)) :
    (bellThenBits c).op (b,z) ((),())=
      bellPOVM.effect b ⊗ₖ ((basisState z).matrix*layerWordMatrix c.gatePrefix) := by
  change ((1 : CMatrix BellOutcome BellOutcome) ⊗ₖ
    (terminalBits (oldWire c.a.val) c.gatePrefix).op z ())*
      (bellPOVM.effect b ⊗ₖ (1 : CMatrix (Basis (AncillaWires Bool c.a.val)) _))=_
  rw [terminal_bits_operator,←Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]

/-- Equality of actual operators, not equality of selected source marginals. -/
theorem bell_bits_zero_ops (c : AllCapJointCode K cap) (hc : c.gateDepth≤0) :
    (bellThenBits c).op=
      (pairedZ bellPOVM bell_povm_projective (Basis (AncillaWires Bool c.a.val))).op := by
  funext r k
  rcases r with ⟨b,z⟩
  rcases k with ⟨u,v⟩
  cases u
  cases v
  rw [bell_bits_operator,zero_prefix c hc,layerWordMatrix,Matrix.mul_one]
  change _=((1 : CMatrix BellOutcome BellOutcome) ⊗ₖ (basisState z).matrix)*
    (bellPOVM.effect b ⊗ₖ (1 : CMatrix (Basis (AncillaWires Bool c.a.val)) _))
  rw [←Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]

theorem context_zero_ops (c : AllCapJointCode K cap) (hc : c.gateDepth≤0) :
    (circuitContext c).op=(nativeContext c.a.val).op := by
  funext r k
  change (bellThenBits c).op r.2 k.2*
    (Instrument.ofChannel ((physicalAppend c.a.val).withReference BellOutcome)).op r.1 k.1=
      (pairedZ bellPOVM bell_povm_projective (Basis (AncillaWires Bool c.a.val))).op r.2 k.2*
        (Instrument.ofChannel ((physicalAppend c.a.val).withReference BellOutcome)).op r.1 k.1
  rw [bell_bits_zero_ops c hc]

theorem target_zero_ops (c : AllCapJointCode K cap) (hc : c.gateDepth≤0) :
    (circuitTarget c).op=(targetNative c.a.val).op := by
  funext r k
  change (circuitContext c).op r.2 k.2*(partnerLuders.withReference BellOutcome).op r.1 k.1=
    (nativeContext c.a.val).op r.2 k.2*(partnerLuders.withReference BellOutcome).op r.1 k.1
  rw [context_zero_ops c hc]

theorem context_zero_branch (c : AllCapJointCode K cap) (hc : c.gateDepth≤0)
    (r : Unit × (BellOutcome × Basis (AncillaWires Bool c.a.val)))
    (P : CMatrix Quad Quad) :
    (circuitContext c).branch r P=(nativeContext c.a.val).branch r P := by
  change krausMap ((circuitContext c).op r) P=krausMap ((nativeContext c.a.val).op r) P
  rw [context_zero_ops c hc]

theorem target_zero_branch (c : AllCapJointCode K cap) (hc : c.gateDepth≤0)
    (r : Qubit × (Unit × (BellOutcome × Basis (AncillaWires Bool c.a.val))))
    (P : CMatrix Quad Quad) :
    (circuitTarget c).branch r P=(targetNative c.a.val).branch r P := by
  change krausMap ((circuitTarget c).op r) P=krausMap ((targetNative c.a.val).op r) P
  rw [target_zero_ops c hc]

theorem context_zero_probability (c : AllCapJointCode K cap) (hc : c.gateDepth≤0)
    (r : Unit × (BellOutcome × Basis (AncillaWires Bool c.a.val))) (ρ : Density Quad) :
    (circuitContext c).probability r ρ=(nativeContext c.a.val).probability r ρ := by
  unfold Instrument.probability
  rw [context_zero_branch c hc]

theorem target_zero_probability (c : AllCapJointCode K cap) (hc : c.gateDepth≤0)
    (r : Qubit × (Unit × (BellOutcome × Basis (AncillaWires Bool c.a.val))))
    (ρ : Density Quad) :
    (circuitTarget c).probability r ρ=(targetNative c.a.val).probability r ρ := by
  unfold Instrument.probability
  rw [target_zero_branch c hc]

/-- Every whole handler is retained on the actual paired physical record. -/
theorem zero_context_code_law [Fintype K] [DecidableEq K]
    (c : AllCapJointCode K cap) (hc : c.gateDepth≤0) (d : Bool) :
    ((circuitContext c).outcomeLaw (preparedPhysical d)).push
      (fun r => c.handler r.2)=allCapZeroLaw c hc d := by
  have he : (circuitContext c).outcomeLaw (preparedPhysical d)=
      (nativeContext c.a.val).outcomeLaw (preparedPhysical d) := by
    apply FiniteLaw.ext
    intro r
    exact context_zero_probability c hc r (preparedPhysical d)
  rw [he,native_context_code_return c hc d]

/-- SAME code, handler and decoder for both original inputs; the target is
the actual earlier outcome, not a point-valued diary-success substitute. -/
theorem uniform_circuit_zeroerror_iff_factor
    (c : AllCapJointCode K cap) (hc : c.gateDepth≤0) (decode : K → Qubit) :
    (∀ (d : Bool) (t : Qubit)
      (r : Unit × (BellOutcome × Basis (AncillaWires Bool c.a.val))),
      t≠decode (c.handler r.2) →
        (circuitTarget c).probability (t,r) (preparedPhysical d)=0) ↔
      ∀ (d : Bool) (h : SupportedHistory d),
        decode (allCapHistoryRecord c hc d h)=qB d h := by
  simpa only [target_zero_probability c hc] using
    uniform_physical_zeroerror_iff_factor c hc decode

/-- Consume the existing actual class and F37, without adding a success filter
to admission or changing the code/whole handler. -/
theorem zero_joint_success_excluded (c : AllCapJointCode K cap) (hc : c.gateDepth≤0)
    (readBell : K → BellOutcome) (decode : K → Qubit) (d : Bool) :
    ¬((∀ h : SupportedHistory d,readBell (allCapHistoryRecord c hc d h)=qA d h) ∧
      ∀ (t : Qubit) (r : Unit × (BellOutcome × Basis (AncillaWires Bool c.a.val))),
        t≠decode (c.handler r.2) →
          (circuitTarget c).probability (t,r) (preparedPhysical d)=0) := by
  rintro ⟨hA,hp⟩
  apply actual_all_cap_D0_noJointAccess (K:=K) cap d
  apply (actual_joint_iff_native_zeroerror cap d).mpr
  refine ⟨c,hc,readBell,decode,hA,?_⟩
  intro t r hne
  rw [←target_zero_probability c hc]
  exact hp t r hne

/-- Currying the Bell coordinate changes only the free classical handler,
never the ancilla count, physical layers, or selected quantum outputs. -/
def exteriorCircuit [Fintype K] [DecidableEq K] {D : ℕ}
    (c : AllCapJointCode K cap) (hc : c.gateDepth≤D) (b : BellOutcome)
    (out : Finset (AncillaWires Bool c.a.val)) : CircuitCode Bool K cap D :=
  ⟨c.a,c.gatePrefix,hc,out,fun z => c.handler (b,z)⟩

theorem compiled_exterior_readout [Fintype K] [DecidableEq K] {D : ℕ}
    (c : AllCapJointCode K cap) (hc : c.gateDepth≤D) (b : BellOutcome)
    (out : Finset (AncillaWires Bool c.a.val)) (ρ : Density (Basis Bool)) :
    codeReadout (compile (exteriorCircuit c hc b out)) ρ=
      terminalZReadout (oldWire c.a.val) c.gatePrefix (fun z => c.handler (b,z))
        ((ancillaPrepare c.a.val).apply ρ) := by
  rw [compile_law,terminal_z_diagonal_law]
  rfl

theorem compiled_zero_bill [Fintype K] [DecidableEq K]
    (c : AllCapJointCode K cap) (hc : c.gateDepth≤0) (b : BellOutcome)
    (out : Finset (AncillaWires Bool c.a.val)) :
    c.a.val≤cap ∧ (compile (exteriorCircuit c hc b out)).1.val=c.a.val ∧
      multiGateDepth (compile (exteriorCircuit c hc b out)).2.1.val=0 ∧
      multiMeasurementRounds (compile (exteriorCircuit c hc b out)).2.1.val=1 ∧
      multiDepth (compile (exteriorCircuit c hc b out)).2.1.val=1 := by
  have hlen : c.gatePrefix.length=0 := Nat.eq_zero_of_le_zero hc
  have hn : Nonempty (AncillaWires Bool c.a.val) := ⟨oldWire c.a.val⟩
  have ha := congrArg (fun a : Fin (cap+1) => a.val)
    (compile_ancillas (exteriorCircuit c hc b out))
  refine ⟨Nat.le_of_lt_succ c.a.isLt,ha,?_⟩
  simpa only [exteriorCircuit,hlen,if_pos hn,Nat.zero_add] using
    compile_bill (exteriorCircuit c hc b out)

/-- Reuse the already named cheap SAME-partner upper; no minimum beyond the
proved zero-prefix class and no coherent/Luders-poststate equality is inferred. -/
theorem cheap_partner_upper (cap : ℕ) :
    ∃ c : MultiCode Bool Qubit cap 2,c.1.val=0 ∧
      multiGateDepth c.2.1.val=1 ∧ multiMeasurementRounds c.2.1.val=1 ∧
      multiDepth c.2.1.val=2 ∧ ∀ (ρ : Density (Qubit × Qubit)) (t : Qubit),
        (codeReadout c (ρ.reindex twoBasisEquiv.symm)).mass t=
          outcomeProbability partnerPOVM t ρ := by
  exact ⟨NamedXX.code cap,(NamedXX.exact_exterior_bill cap).1,
    (NamedXX.exact_exterior_bill cap).2.1,(NamedXX.exact_exterior_bill cap).2.2.1,
    (NamedXX.exact_exterior_bill cap).2.2.2,NamedXX.actual_target_readout cap⟩

end SixBirdsBH.Access.BoundedReturn
