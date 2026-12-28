import SixBirdsBH.Decoding.Counting.Core
import SixBirdsBH.Decoding.QuantumCompiler
import SixBirdsBH.Decoding.QuantumEmptyOutput
import SixBirdsBH.Access.IslandGrowth

/-! Native zero-budget classification: all actual QuantumCode values with no
ancillas and zero instructions merely retain one physical wire. Basis targets
are extracted from the actual compiled complete channel, not a denotation field.
The two-wire catalog is one fixed reached basis carrier. -/
noncomputable section
set_option maxHeartbeats 2000000
open scoped BigOperators Matrix
namespace SixBirdsBH.Decoding.Counting.NativeZero
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Decoding
open SixBirdsBH.Instruments SixBirdsBH.Decoding.Counting.Core


section Generic
variable {I O K T W : Type*} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
  [Fintype K] [Fintype T] [DecidableEq T] [Fintype W] [DecidableEq W]

theorem actual_trace_basis (e : I ≃ O × T) (x : I) :
    (traceFamily e).apply (basisState x)=basisState (e x).1 := by
  apply density_ext
  ext a b
  have h (t : T) : ((traceFamily e).op t*(basisState x).matrix*
      ((traceFamily e).op t)ᴴ) a b =
      (traceFamily e).op t a x*star ((traceFamily e).op t b x) := by
    simp [basisState,Density.pure,Matrix.vecMulVec,Matrix.mul_apply,
      Matrix.conjTranspose_apply,mul_ite,ite_mul]
  change (∑ t,((traceFamily e).op t*(basisState x).matrix*
      ((traceFamily e).op t)ᴴ)) a b=_
  simp only [Matrix.sum_apply]
  simp_rw [h]
  by_cases ha : a=(e x).1 <;> by_cases hb : b=(e x).1 <;>
    simp [traceFamily,basisState,Density.pure,Matrix.vecMulVec,
      Prod.ext_iff,ha,hb,eq_comm,ite_mul,mul_ite,apply_ite]

theorem actual_ofChannel_forget (C : KrausFamily I O K) (ρ : Density I) :
    (Instrument.ofChannel C).forget.apply ρ=C.apply ρ := by
  apply density_ext
  change (∑ p : Unit × K,C.op p.2*ρ.matrix*(C.op p.2)ᴴ)=_
  simp only [Fintype.sum_prod_type,Fintype.sum_unique]
  rfl

theorem actual_empty_forget (ρ : Density (Basis W)) :
    (multiProgram []).forget.apply ρ=ρ := by
  apply density_ext
  simp [multiProgram,program,programWord,Instrument.forget,KrausFamily.apply,krausMap,MultiHistory,ProgramHistory]

theorem actual_realized_empty_basis (out : Finset W) (x : Basis W) :
    (realizedProgram 0 [] out).forget.apply (basisState x)=
      basisState (fun p : Selected out => x p.val) := by
  rw [realizedProgram,Instrument.comp_forget,Instrument.comp_forget,
    actual_ofChannel_forget,actual_ofChannel_forget,zero_ancilla_prepare,actual_empty_forget]
  exact actual_trace_basis (outputChart out) x

theorem product_basis_marginal {A B : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] (a : A) (b : B) :
    (basisState (a,b)).marginalRight=basisState a := by
  rw [←basisState_tensor,density_tensor_marginal]

/-- Includes every syntactic code, output subset and allowable wire chart.
The reference is a fixed external basis spectator; the decoder cannot read it. -/
theorem every_zero_quantum_code_is_wire (c : QuantumCode W Unit 0 0) :
    ∃ q : W, ∀ (r : Basis Unit) (x : Basis W),
      quantumCodeRun c (basisState (r,x))=basisState (r,fun _ : Unit => x q) := by
  rcases c with ⟨⟨a,⟨w,hw⟩,out,decode⟩,e⟩
  have hz : w=[] := List.length_eq_zero_iff.mp (Nat.le_zero.mp
    ((mem_multiBoundedWords (W:=AncillaWires W a.val) w 0).mp hw))
  subst w
  obtain ⟨q,hq⟩ := unit_output_singleton out e
  subst out
  rw [singleton_wire_chart_unique q e]
  fin_cases a
  refine ⟨q,?_⟩
  intro r x
  change (realizedQuantum 0 [] {q} (basisState (r,x))).reindex
    (Equiv.prodCongr (Equiv.refl _) (wireBasisEquiv (singletonWireEquiv q)))=_
  trace "NZ-native-run-normalized"
  rw [realized_quantum_empty,zero_ancilla_reference,output_reference,
    basisState_reindex,product_basis_marginal,basisState_reindex]
  rfl

end Generic

def catalogWord (x : Fin 4) : Basis Bool :=
  flagWord (fun w => if w then bit1 x else bit0 x)

theorem actual_catalog_bijective : Function.Bijective catalogWord := by decide +kernel

def bitOfWire (q : Bool) : Fin 2 := if q then 1 else 0

theorem catalog_wire_bit (q : Bool) (x : Fin 4) :
    catalogWord x q=if wireDenote (bitOfWire q) x then (1 : Qubit) else 0 := by
  cases q <;> rfl

/-- Every actual native zero-budget decoder returns one of the TWO counted
wire functions on the entire common catalog. No classical postprocessing is
artificially excluded from its separate language. -/
theorem actual_native_zero_basis_return (c : QuantumCode Bool Unit 0 0) :
    ∃ i : Fin 2, ∀ x : Fin 4,
      quantumCodeRun c (basisState (zeroWord Unit,catalogWord x))=
        basisState (zeroWord Unit,flagWord (fun _ : Unit => wireDenote i x)) := by
  obtain ⟨q,hq⟩ := every_zero_quantum_code_is_wire c
  refine ⟨bitOfWire q,?_⟩
  intro x
  rw [hq]
  apply congrArg basisState
  refine Prod.ext rfl ?_
  funext u
  exact catalog_wire_bit q x

/-- The actual parity target has NO successful native zero-budget code;
the generic image bound is supplemented by a specified excluded target. -/
theorem actual_native_parity_zero_failure (c : QuantumCode Bool Unit 0 0) :
    ¬∀ x : Fin 4, quantumCodeRun c (basisState (zeroWord Unit,catalogWord x))=
      basisState (zeroWord Unit,flagWord (fun _ : Unit => parity x)) := by
  intro hs
  obtain ⟨i,hi⟩ := actual_native_zero_basis_return c
  apply parity_not_wire i
  funext x
  have h := basisState_injective ((hi x).symm.trans (hs x))
  have hh := congrFun (congrArg Prod.snd h) ()
  cases hw : wireDenote i x <;> cases hp : parity x <;>
    simp [flagWord,hw,hp] at hh ⊢

#print axioms actual_trace_basis
#print axioms actual_realized_empty_basis
#print axioms every_zero_quantum_code_is_wire
#print axioms actual_catalog_bijective
#print axioms actual_native_zero_basis_return
#print axioms actual_native_parity_zero_failure
end SixBirdsBH.Decoding.Counting.NativeZero
