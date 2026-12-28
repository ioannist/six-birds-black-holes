import SixBirdsBH.Access.BoundedImplementation
import SixBirdsBH.Access.Partner.AllCapCode
import SixBirdsBH.Access.Partner.PhysicalF37
import SixBirdsBH.Access.Partner.UniversalNativeF37

/-! Canonical original gate-prefix/full-Z history adapter.
Source author /root/named_native_review; proof elaboration repairs by Root.
Literal original CircuitCode constructors, all cap-bounded fresh-zero counts,
output selectors and unrestricted whole-record processing. The actual cut2
G0 exterior no-decoder theorem is derived, not assumed. The shared history
is the actual earlier-tagged diagnostic; a universal uninserted raw-law return
for arbitrary infaller refinements is not asserted. Original history
applicability for any claimed instance remains an explicit obligation. -/
noncomputable section
open scoped BigOperators ENNReal Matrix Kronecker ComplexOrder
namespace SixBirdsBH.P3OriginalPrefixHistoryReturn
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
  SixBirdsBH.Instruments SixBirdsBH.Decoding SixBirdsBH.Access
open SixBirdsBH.Access.BoundedImplementation
open SixBirdsBH.Exploration.PartnerHistory SixBirdsBH.P74AllCapZero
open SixBirdsBH.P3InfallerDecoderReduction SixBirdsBH.P74AllCapTargetFirst

variable {cap D : ℕ}

/-- The original CD register is nonempty at EVERY fresh-ancilla count. -/
def readWire (c : CircuitCode Bool Unit cap D) : AncillaWires Bool c.ancillas.val :=
  Classical.choice (show Nonempty (AncillaWires Bool c.ancillas.val) from
    ⟨oldWire c.ancillas.val⟩)

theorem compiled_word (c : CircuitCode Bool Unit cap D) :
    (compile c).2.1.val=terminalZProgram (readWire c) c.layers := by
  have hn : Nonempty (AncillaWires Bool c.ancillas.val) := ⟨oldWire c.ancillas.val⟩
  simp only [compile,dif_pos hn,readWire]

/-- Exact bill, including the mandatory terminal round; actual gate length
need not equal its upper budget D. Output selection never hides readout bits. -/
theorem compiled_bill (c : CircuitCode Bool Unit cap D) :
    c.ancillas.val≤cap ∧ (compile c).1=c.ancillas ∧
      multiGateDepth (compile c).2.1.val=c.layers.length ∧
      multiMeasurementRounds (compile c).2.1.val=1 ∧
      multiDepth (compile c).2.1.val=c.layers.length+1 ∧
      multiDepth (compile c).2.1.val≤D+1 := by
  have hn : Nonempty (AncillaWires Bool c.ancillas.val) := ⟨oldWire c.ancillas.val⟩
  have hb := compile_bill c
  simp only [if_pos hn] at hb
  exact ⟨Nat.le_of_lt_succ c.ancillas.isLt,compile_ancillas c,
    hb.1,hb.2.1,hb.2.2,by rw [hb.2.2]; exact Nat.add_le_add_right c.depth_le 1⟩

theorem zero_prefix (c : CircuitCode Bool Unit cap 0) : c.layers=[] :=
  List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero c.depth_le)

theorem compiled_G0_bill (c : CircuitCode Bool Unit cap 0) :
    c.ancillas.val≤cap ∧ multiGateDepth (compile c).2.1.val=0 ∧
      multiMeasurementRounds (compile c).2.1.val=1 ∧
      multiDepth (compile c).2.1.val=1 := by
  have hb := compiled_bill c
  have hl : c.layers.length=0 := Nat.eq_zero_of_le_zero c.depth_le
  exact ⟨hb.1,by simpa only [hl] using hb.2.2.1,hb.2.2.2.1,
    by simpa only [hl,Nat.zero_add] using hb.2.2.2.2.1⟩

/-- EVERY original exterior constructor is represented; its classical Unit
handler is irrelevant because whole processing is retained separately below. -/
def circuitOf (a : ℕ) (ha : a≤cap)
    (w : List (GateLayer (AncillaWires Bool a))) (hw : w.length≤D)
    (out : Finset (AncillaWires Bool a)) : CircuitCode Bool Unit cap D :=
  ⟨⟨a,by omega⟩,w,hw,out,fun _ => ()⟩

theorem circuit_constructor_coverage (a : ℕ) (ha : a≤cap)
    (w : List (GateLayer (AncillaWires Bool a))) (hw : w.length≤D)
    (out : Finset (AncillaWires Bool a)) :
    ∃ c : CircuitCode Bool Unit cap D,c.ancillas.val=a ∧
      HEq c.layers w ∧ HEq c.output out :=
  ⟨circuitOf a ha w hw out,rfl,HEq.rfl,HEq.rfl⟩

private def rawWordChart {V : Type*} [Fintype V] [DecidableEq V]
    (w : List (MultiInstruction V)) :
    (Unit × ((Unit × MultiHistory w) × Unit)) ≃ MultiHistory w where
  toFun y := y.2.1.2
  invFun h := ((),(((),h),()))
  left_inv := by rintro ⟨⟨⟩,⟨⟨⟨⟩,h⟩,⟨⟩⟩⟩; rfl
  right_inv := fun _ => rfl

/-- The actual native raw outcome has only forced channel/gate coordinates
beyond the FULL measured bit string; this is a BIJECTION, not coarsening. -/
def rawChart (c : CircuitCode Bool Unit cap D) :
    NativeOutcome (compile c) ≃ Basis (AncillaWires Bool c.ancillas.val) :=
  (rawWordChart (compile c).2.1.val).trans
    ((Equiv.cast (congrArg (fun w => MultiHistory w) (compiled_word c))).trans
      (terminalZOutcome (readWire c) c.layers))

/-- Lossless WHOLE-record handler coverage, including every infaller outcome. -/
theorem every_whole_handler {Ω J : Type} (c : CircuitCode Bool Unit cap D)
    (f : Ω × NativeOutcome (compile c) → J) :
    ∃ g : Ω × Basis (AncillaWires Bool c.ancillas.val) → J,
      ∀ a y,g (a,rawChart c y)=f (a,y) := by
  refine ⟨fun p => f (p.1,(rawChart c).symm p.2),?_⟩
  intro a y
  simp

/-- The existing all-complex/actual-preceding-instrument terminal compiler
is reused, rather than inferring raw-history equality from diagonal laws. -/
theorem terminal_joint_stage_return {I R Ω K : Type*}
    [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]
    [Fintype Ω] [DecidableEq Ω] [Fintype K]
    (c : CircuitCode Bool Unit cap D)
    (M : Instrument I (R × Basis (AncillaWires Bool c.ancillas.val)) Ω K)
    (ρ : Density I) (a : Ω)
    (h : MultiHistory (terminalZProgram (readWire c) c.layers)) :
    (M.comp ((multiProgram (terminalZProgram (readWire c) c.layers)).withReference R)).probability
      (a,h) ρ=(M.comp ((terminalBits (readWire c) c.layers).withReference R)).probability
        (a,terminalZOutcome (readWire c) c.layers h) ρ :=
  terminal_joint_probability (readWire c) c.layers M ρ a h

private theorem reference_comp_branch {I J O Ω Ψ K L : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype O] [DecidableEq O] [Fintype Ω] [DecidableEq Ω]
    [Fintype Ψ] [DecidableEq Ψ] [Fintype K] [Fintype L]
    (M : Instrument I J Ω K) (N : Instrument J O Ψ L) (a : Ω) (b : Ψ)
    (P : CMatrix (BellOutcome × I) (BellOutcome × I)) :
    ((M.comp N).withReference BellOutcome).branch (a,b) P=
      (N.withReference BellOutcome).branch b ((M.withReference BellOutcome).branch a P) := by
  have hop : ((M.comp N).withReference BellOutcome).op=
      ((M.withReference BellOutcome).comp (N.withReference BellOutcome)).op := by
    funext r k
    change (1 : CMatrix BellOutcome BellOutcome) ⊗ₖ (N.op r.2 k.2*M.op r.1 k.1)=
      ((1 : CMatrix BellOutcome BellOutcome) ⊗ₖ N.op r.2 k.2)*
        ((1 : CMatrix BellOutcome BellOutcome) ⊗ₖ M.op r.1 k.1)
    rw [← Matrix.mul_kronecker_mul,Matrix.one_mul]
  change krausMap (((M.comp N).withReference BellOutcome).op (a,b)) P=_
  rw [hop]
  exact Instrument.comp_branch (M.withReference BellOutcome) (N.withReference BellOutcome) a b P

private theorem channel_reference_comp {I J O K L : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype O] [DecidableEq O] [Fintype K] [Fintype L]
    (M : KrausFamily I J K) (N : KrausFamily J O L)
    (P : CMatrix (BellOutcome × I) (BellOutcome × I)) :
    krausMap ((M.comp N).withReference BellOutcome).op P=
      krausMap (N.withReference BellOutcome).op
        (krausMap (M.withReference BellOutcome).op P) := by
  have hop : ((M.comp N).withReference BellOutcome).op=
      ((M.withReference BellOutcome).comp (N.withReference BellOutcome)).op := by
    funext k
    change (1 : CMatrix BellOutcome BellOutcome) ⊗ₖ (N.op k.2*M.op k.1)=
      ((1 : CMatrix BellOutcome BellOutcome) ⊗ₖ N.op k.2)*
        ((1 : CMatrix BellOutcome BellOutcome) ⊗ₖ M.op k.1)
    rw [← Matrix.mul_kronecker_mul,Matrix.one_mul]
  rw [hop]
  exact Instrument.comp_branch (Instrument.ofChannel (M.withReference BellOutcome))
    (Instrument.ofChannel (N.withReference BellOutcome)) () () P

private theorem trace_reference_channel {I J K : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype K]
    (C : KrausFamily I J K) (P : CMatrix (BellOutcome × I) (BellOutcome × I)) :
    Matrix.trace (((Instrument.ofChannel C).withReference BellOutcome).branch () P)=
      Matrix.trace P := by
  change Matrix.trace (krausMap (C.withReference BellOutcome).op P)=Matrix.trace P
  exact trace_krausMap _ (C.withReference BellOutcome).complete P

private theorem native_raw_reference_trace {B : Type*} [Fintype B] {aCap budget : ℕ}
    (c : MultiCode Bool B aCap budget) (y : NativeOutcome c) (P : CMatrix Quad Quad) :
    Matrix.trace (((nativeExterior c).withReference BellOutcome).branch y P)=
      Matrix.trace (((multiProgram c.2.1.val).withReference BellOutcome).branch
        y.2.1.2 (krausMap ((physicalAppend c.1.val).withReference BellOutcome).op P)) := by
  rcases c with ⟨a,⟨⟨w,hw⟩,out,handle⟩⟩
  rcases y with ⟨⟨⟩,⟨⟨⟨⟩,h⟩,⟨⟩⟩⟩
  change Matrix.trace ((((Instrument.ofChannel (reindexFamily twoBasisEquiv.symm)).comp
    (realizedProgram a.val w out)).withReference BellOutcome).branch
      ((),(((),h),())) P)=_
  rw [reference_comp_branch]
  rw [realizedProgram,reference_comp_branch,trace_reference_channel,reference_comp_branch]
  have hprep := channel_reference_comp (reindexFamily twoBasisEquiv.symm)
    (ancillaPrepare (W:=Bool) a.val) P
  change krausMap ((physicalAppend a.val).withReference BellOutcome).op P=_ at hprep
  rw [hprep]
  rfl

/-- Actual output discard is removed ONLY under the trace; no quantum-output
identity is asserted for different selectors. Works on unnormalized matrices. -/
private theorem compiled_raw_reference_trace (c : CircuitCode Bool Unit cap D)
    (y : NativeOutcome (compile c)) (P : CMatrix Quad Quad) :
    Matrix.trace (((nativeExterior (compile c)).withReference BellOutcome).branch y P)=
      Matrix.trace (((multiProgram (compile c).2.1.val).withReference BellOutcome).branch
        y.2.1.2 (krausMap ((physicalAppend c.ancillas.val).withReference BellOutcome).op P)) := by
  exact native_raw_reference_trace (compile c) y P

private theorem empty_terminal_reference {V : Type*} [Fintype V] [DecidableEq V]
    (q : V) (h : MultiHistory (terminalZProgram q []))
    (P : CMatrix (BellOutcome × Basis V) (BellOutcome × Basis V)) :
    ((multiProgram (terminalZProgram q [])).withReference BellOutcome).branch h P=
      ((luders (basisPOVM (Basis V)) basis_povm_projective).withReference BellOutcome).branch
        (terminalZOutcome q [] h) P := by
  rw [terminal_reference_branch]
  have hop : ((terminalBits q []).withReference BellOutcome).op=
      ((luders (basisPOVM (Basis V)) basis_povm_projective).withReference BellOutcome).op := by
    funext z k
    cases k
    change (1 : CMatrix BellOutcome BellOutcome) ⊗ₖ (terminalBits q []).op z ()=_
    rw [terminal_bits_operator]
    simp only [layerWordMatrix,Matrix.mul_one]
    rfl
  change krausMap (((terminalBits q []).withReference BellOutcome).op _) P=_
  rw [hop]
  rfl

private theorem transported_empty_reference {V : Type*} [Fintype V] [DecidableEq V]
    (q : V) (w : List (MultiInstruction V)) (hw : w=terminalZProgram q [])
    (h : MultiHistory w)
    (P : CMatrix (BellOutcome × Basis V) (BellOutcome × Basis V)) :
    ((multiProgram w).withReference BellOutcome).branch h P=
      ((luders (basisPOVM (Basis V)) basis_povm_projective).withReference BellOutcome).branch
        (terminalZOutcome q [] ((Equiv.cast (congrArg (fun v => MultiHistory v) hw)) h)) P := by
  subst w
  exact empty_terminal_reference q h P

private theorem terminal_outcome_transport {V : Type*} [Fintype V] [DecidableEq V]
    (q : V) (w : List (MultiInstruction V))
    (v₀ v₁ : List (GateLayer V)) (hv : v₀=v₁)
    (h₀ : w=terminalZProgram q v₀) (h₁ : w=terminalZProgram q v₁)
    (h : MultiHistory w) :
    terminalZOutcome q v₀ ((Equiv.cast (congrArg (fun v => MultiHistory v) h₀)) h)=
      terminalZOutcome q v₁ ((Equiv.cast (congrArg (fun v => MultiHistory v) h₁)) h) := by
  subst v₁
  rfl

private theorem zero_program_reference (c : CircuitCode Bool Unit cap 0)
    (y : NativeOutcome (compile c))
    (P : CMatrix (BellOutcome × Basis (AncillaWires Bool c.ancillas.val))
      (BellOutcome × Basis (AncillaWires Bool c.ancillas.val))) :
    ((multiProgram (compile c).2.1.val).withReference BellOutcome).branch y.2.1.2 P=
      ((luders (basisPOVM (Basis (AncillaWires Bool c.ancillas.val)))
        basis_povm_projective).withReference BellOutcome).branch (rawChart c y) P := by
  have hw : (compile c).2.1.val=terminalZProgram (readWire c) [] := by
    rw [compiled_word c,zero_prefix c]
  have he := transported_empty_reference (readWire c) (compile c).2.1.val hw y.2.1.2 P
  have hchart : rawChart c y=terminalZOutcome (readWire c) []
      ((Equiv.cast (congrArg (fun w => MultiHistory w) hw)) y.2.1.2) := by
    change terminalZOutcome (readWire c) c.layers
      ((Equiv.cast (congrArg (fun w => MultiHistory w) (compiled_word c))) y.2.1.2)=_
    exact terminal_outcome_transport (readWire c) _ c.layers [] (zero_prefix c)
      (compiled_word c) hw _
  rw [hchart]
  exact he

/-- G0 terminal trace for any unnormalized complex source, retaining the
literal selector/ancilla program and its full raw bit-string chart. -/
theorem G0_reference_trace (c : CircuitCode Bool Unit cap 0)
    (y : NativeOutcome (compile c)) (P : CMatrix Quad Quad) :
    Matrix.trace (((nativeExterior (compile c)).withReference BellOutcome).branch y P)=
      Matrix.trace (((luders (basisPOVM (Basis (AncillaWires Bool c.ancillas.val)))
        basis_povm_projective).withReference BellOutcome).branch (rawChart c y)
          (krausMap ((physicalAppend c.ancillas.val).withReference BellOutcome).op P)) := by
  rw [compiled_raw_reference_trace,zero_program_reference]

/-- Bell measurement is complete on AB. Summing its record preserves the
exterior trace even for arbitrary UNNORMALIZED conditional source matrices. -/
private theorem paired_trace_sum {V : Type*} [Fintype V] [DecidableEq V]
    (z : V) (P : CMatrix (BellOutcome × V) (BellOutcome × V)) :
    (∑ b : BellOutcome,Matrix.trace
      ((pairedZ bellPOVM bell_povm_projective V).branch (b,z) P))=
      Matrix.trace (((luders (basisPOVM V) basis_povm_projective).withReference BellOutcome).branch z P) := by
  have hb (b : BellOutcome) : Matrix.trace
      ((pairedZ bellPOVM bell_povm_projective V).branch (b,z) P)=
        Matrix.trace ((bellPOVM.effect b ⊗ₖ (basisState z).matrix)*P) := by
    rw [pairedZ,disjointRecorded,
      disjoint_joint_branch bellPOVM (basisPOVM V) bell_povm_projective
        basis_povm_projective b z P,Matrix.trace_mul_cycle,
      ← Matrix.mul_kronecker_mul,bell_povm_projective,basis_povm_projective]
    rfl
  have hs : (∑ b : BellOutcome,bellPOVM.effect b ⊗ₖ (basisState z).matrix)=
      (1 : CMatrix BellOutcome BellOutcome) ⊗ₖ (basisState z).matrix := by
    ext ⟨a,c⟩ ⟨b,d⟩
    simp only [Matrix.sum_apply,Matrix.kronecker_apply]
    rw [← Finset.sum_mul]
    have h := congrArg (fun M : CMatrix BellOutcome BellOutcome => M a b) bellPOVM.complete
    simp only [Matrix.sum_apply] at h
    rw [h]
  have hr : Matrix.trace (((luders (basisPOVM V) basis_povm_projective).withReference BellOutcome).branch z P)=
      Matrix.trace (((1 : CMatrix BellOutcome BellOutcome) ⊗ₖ (basisState z).matrix)*P) := by
    simp only [Instrument.branch,krausMap,Instrument.withReference,luders,
      Fintype.sum_unique,basisPOVM,Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one,(basisState z).positive.isHermitian.eq]
    rw [Matrix.trace_mul_cycle,← Matrix.mul_kronecker_mul,Matrix.one_mul,
      (basisState_hasPureKet z).idempotent]
  simp_rw [hb]
  rw [← Matrix.trace_sum,← Matrix.sum_mul,hs,← hr]

/-- Literal probability bridge: all selectors/ancillas and actual target FIRST.
The full Bell record is summed out; the exterior probability is not guessed. -/
theorem G0_exterior_probability (c : CircuitCode Bool Unit cap 0)
    (d : Bool) (t : Qubit) (y : NativeOutcome (compile c)) :
    (exteriorTarget (nativeExterior (compile c))).probability (t,y) (preparedPhysical d)=
      ∑ b : BellOutcome,(targetNative c.ancillas.val).probability
        (t,((),(b,rawChart c y))) (preparedPhysical d) := by
  unfold Instrument.probability
  rw [exteriorTarget,Instrument.comp_branch]
  change (Matrix.trace (((nativeExterior (compile c)).withReference BellOutcome).branch
    y (targetInput d t))).re=_
  rw [compiled_raw_reference_trace,zero_program_reference]
  rw [← paired_trace_sum,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [targetNative,nativeContext,Instrument.comp_branch,Instrument.comp_branch]
  rfl

/-- ONE actual raw exterior record has positive probability for BOTH targets,
for every cap/count/selector. No enumeration or no-decoder field is used. -/
theorem G0_shared_record_probability (c : CircuitCode Bool Unit cap 0)
    (d : Bool) (t : Qubit) :
    (exteriorTarget (nativeExterior (compile c))).probability
      (t,(rawChart c).symm (appendZero c.ancillas.val (twoBasisEquiv.symm (0,0))))
        (preparedPhysical d)=1/4 := by
  rw [G0_exterior_probability]
  simp only [Equiv.apply_symm_apply]
  have hp (b : BellOutcome) : (targetNative c.ancillas.val).probability
      (t,((),(b,appendZero c.ancillas.val (twoBasisEquiv.symm (0,0)))))
        (preparedPhysical d)=1/16 := by
    rw [original_target_first_pointwise]
    simp [appendZero,oldBits,freshBits,actual_history_mass]
  simp_rw [hp]
  norm_num [BellOutcome,Qubit,Fintype.sum_prod_type,Fin.sum_univ_succ]

theorem G0_no_exterior_decoder (c : CircuitCode Bool Unit cap 0) :
    ¬∃ g : NativeOutcome (compile c) → Qubit,
      ∀ (d : Bool) (t : Qubit) (y : NativeOutcome (compile c)),t≠g y →
        (exteriorTarget (nativeExterior (compile c))).probability (t,y) (preparedPhysical d)=0 := by
  rintro ⟨g,hg⟩
  let y := (rawChart c).symm (appendZero c.ancillas.val (twoBasisEquiv.symm (0,0)))
  let t : Qubit := if g y=0 then 1 else 0
  have ht : t≠g y := by
    dsimp only [t]
    split_ifs with h
    · rw [h]
      decide
    · exact Ne.symm h
  have hz := hg false t y ht
  have hp := G0_shared_record_probability c false t
  change (exteriorTarget (nativeExterior (compile c))).probability (t,y) (preparedPhysical false)=1/4 at hp
  rw [hz] at hp
  norm_num at hp

variable {C : Type} {O Ω K : C → Type}
  [∀ c,Fintype (O c)] [∀ c,DecidableEq (O c)]
  [∀ c,Fintype (Ω c)] [∀ c,DecidableEq (Ω c)] [∀ c,Fintype (K c)]

variable (N : ∀ c,Instrument BellOutcome (O c) (Ω c) (K c))
  (circuits : C → CircuitCode Bool Unit cap D)

/-- Compilation of the ACTUAL original circuits; native grade is D+1. -/
def nativeFamily (c : C) : MultiCode Bool Unit cap (D+1) := compile (circuits c)

local instance nativePairDecidable :
    ∀ c,DecidableEq (Ω c × NativeOutcome (nativeFamily circuits c)) :=
  fun _ => Classical.decEq _

def prefixRecord (c : C) (h : SixBirdsBH.P3UniversalNativeF37.History) :
    Ω c × Basis (AncillaWires Bool (circuits c).ancillas.val) :=
  let r := SixBirdsBH.P3UniversalNativeF37.rawRecord N (nativeFamily circuits) c h
  (r.1,rawChart (circuits c) r.2)

/-- ONLY original prefix/native constructors and free full-record processing;
no calibration, success, no-decoder or desired split occurs in admission. -/
def PrefixAdmitted {J : Type} (j : SixBirdsBH.P3UniversalNativeF37.History → J) : Prop :=
  ∃ c : C,∃ f : (Ω c × Basis (AncillaWires Bool (circuits c).ancillas.val)) → J,
    j=f ∘ prefixRecord N circuits c

/-- EXACT equality of the original bit-record class with the compiled native
class, using the raw-history BIJECTION and every unrestricted processor. -/
theorem prefix_admitted_iff_native {J : Type}
    (j : SixBirdsBH.P3UniversalNativeF37.History → J) :
    PrefixAdmitted N circuits j ↔
      SixBirdsBH.P3UniversalNativeF37.Admitted N (nativeFamily circuits) j := by
  constructor
  · rintro ⟨c,f,rfl⟩
    exact ⟨c,fun r => f (r.1,rawChart (circuits c) r.2),rfl⟩
  · rintro ⟨c,f,rfl⟩
    refine ⟨c,fun r => f (r.1,(rawChart (circuits c)).symm r.2),?_⟩
    funext h
    simp [Function.comp_def,prefixRecord]

/-- Literal original cut2/source return for EVERY supplied original constructor,
all finite local records, all allowed ancillas/selectors and both inputs. -/
theorem original_cut2_cylinder_probability (c : C) (d : Bool)
    (q : Bool × Qubit) (r : Ω c × NativeOutcome (compile (circuits c))) :
    SixBirdsBH.P3UniversalBornHistory.historyMeasure
      (SixBirdsBH.P3UniversalBornHistory.cylinder
        (SixBirdsBH.P3UniversalNativeF37.nativeInstrument N (nativeFamily circuits)) c q r)=
      ENNReal.ofReal ((SixBirdsBH.P3EarlierBinaryJointAccess.earlier
        (N c) (nativeExterior (compile (circuits c)))).probability
          (q,r) (((originalFull d 2).marginalRight).reindex physicalChart)) :=
  SixBirdsBH.P3UniversalNativeF37.original_cut2_cylinder_probability
    N (nativeFamily circuits) c d q r

/-- All original exterior constructors, not a selected subfamily, can be
paired with every member of the independently given local-instrument family. -/
abbrev FullContext := C × CircuitCode Bool Unit cap D

def allCircuits (x : FullContext (C:=C) (cap:=cap) (D:=D)) := x.2

def allInside (x : FullContext (C:=C) (cap:=cap) (D:=D)) := N x.1

/-- For this local-instrument family, literally EVERY original circuit is
in the context product. No selection/enumeration leaves out a constructor. -/
def FullPrefixAdmitted {J : Type}
    (j : SixBirdsBH.P3UniversalNativeF37.History → J) : Prop :=
  PrefixAdmitted (allInside (cap:=cap) (D:=D) N)
    (allCircuits (C:=C) (cap:=cap) (D:=D)) j

/-- Original G0 class: the exterior premise is now the actual theorem above,
not a field of admission and not a supplied failed-decoding assumption. -/
theorem every_original_G0_processed_record_split
    (circuits : C → CircuitCode Bool Unit cap 0) {J : Type}
    (j : SixBirdsBH.P3UniversalNativeF37.History → J)
    (hj : PrefixAdmitted N circuits j) :
    ∃ h h',j h=j h' ∧
      (SixBirdsBH.P3UniversalNativeF37.qA h≠SixBirdsBH.P3UniversalNativeF37.qA h' ∨
       SixBirdsBH.P3UniversalNativeF37.qB h≠SixBirdsBH.P3UniversalNativeF37.qB h') := by
  apply SixBirdsBH.P3UniversalNativeF37.every_admitted_processed_record_split
    N (nativeFamily circuits) (fun c => G0_no_exterior_decoder (circuits c)) j
  exact (prefix_admitted_iff_native N circuits j).mp hj

/-- Full original G0 exterior class at every cap, paired with every given
local context; all output selectors and all free whole handlers are included. -/
theorem every_full_original_G0_record_split {J : Type}
    (j : SixBirdsBH.P3UniversalNativeF37.History → J)
    (hj : FullPrefixAdmitted (cap:=cap) (D:=0) N j) :
    ∃ h h',j h=j h' ∧
      (SixBirdsBH.P3UniversalNativeF37.qA h≠SixBirdsBH.P3UniversalNativeF37.qA h' ∨
       SixBirdsBH.P3UniversalNativeF37.qB h≠SixBirdsBH.P3UniversalNativeF37.qB h') :=
  every_original_G0_processed_record_split
    (allInside (cap:=cap) (D:=0) N)
    (allCircuits (C:=C) (cap:=cap) (D:=0)) j hj

end SixBirdsBH.P3OriginalPrefixHistoryReturn
