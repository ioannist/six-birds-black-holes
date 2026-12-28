import SixBirdsBH.Decoding.Counting.Readout
import SixBirdsBH.Decoding.Counting.Reduction

/-! An ordinary charged Boolean postprocessor, paired with the existing
unbounded quantum gate-prefix language. At ancilla cap zero and joint
gate-prefix/postprocessor budget zero the ENTIRE declared classical code
class consists of two input projections. Constants and Boolean operations
are charged. Its actual complete native implementation includes one final
parallel Z round, so its instruction count is one, not zero.

This is distinct from the unrestricted free-handler MultiCode control.
No claim about a compiler for all permutations or positive budgets follows.
-/
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2000000
namespace SixBirdsBH.Decoding.Counting.Classical
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Decoding
open SixBirdsBH.Decoding.Counting.Core SixBirdsBH.Decoding.Counting.NativeZero
open SixBirdsBH.Decoding.Counting.Source SixBirdsBH.Decoding.Counting.NativeCount
open SixBirdsBH.Decoding.Counting.Readout SixBirdsBH.Decoding.Counting.Reduction

inductive Post where
  | input (q : Bool)
  | literal (b : Bool)
  | neg (e : Post)
  | conj (e f : Post)
  | disj (e f : Post)
  deriving DecidableEq

def Post.cost : Post → Nat
  | .input _ => 0
  | .literal _ => 1
  | .neg e => 1+e.cost
  | .conj e f => 1+e.cost+f.cost
  | .disj e f => 1+e.cost+f.cost

def Post.eval : Post → (Bool → Bool) → Bool
  | .input q, b => b q
  | .literal v, _ => v
  | .neg e, b => !(e.eval b)
  | .conj e f, b => e.eval b && f.eval b
  | .disj e f, b => e.eval b || f.eval b

theorem zero_post_iff (e : Post) : e.cost=0 ↔ ∃ q, e=.input q := by
  cases e <;> simp [Post.cost] <;> omega

/-- The full grammar computes every two-bit Boolean function at finite
charged cost. The zero-budget result is not an unextendible whitelist. -/
def Post.table (f : Bool → Bool → Bool) : Post :=
  .disj
    (.conj (.input false)
      (.disj (.conj (.input true) (.literal (f true true)))
        (.conj (.neg (.input true)) (.literal (f true false)))))
    (.conj (.neg (.input false))
      (.disj (.conj (.input true) (.literal (f false true)))
        (.conj (.neg (.input true)) (.literal (f false false)))))

theorem postprocessor_full_expressiveness (f : Bool → Bool → Bool) (b : Bool → Bool) :
    (Post.table f).eval b=f (b false) (b true) := by
  cases h0 : b false <;> cases h1 : b true <;> simp [Post.table,Post.eval,h0,h1]

theorem truth_table_charged_cost (f : Bool → Bool → Bool) : (Post.table f).cost=16 := by
  rfl

structure Raw where
  gateWord : List (GateLayer Bool)
  post : Post

def Raw.cost (c : Raw) : Nat := c.gateWord.length+c.post.cost
def recordBits (b : Basis Bool) : Bool → Bool := fun q => decide (b q=1)
def Raw.run (c : Raw) (rho : Density (Basis Bool)) : FiniteLaw Bool :=
  terminalZReadout false c.gateWord (fun b => c.post.eval (recordBits b)) rho

abbrev ZeroCode := {c : Raw // c.cost=0}
def projection (q : Bool) : ZeroCode := ⟨⟨[],.input q⟩,rfl⟩

theorem zero_code_normal_form (c : ZeroCode) : ∃ q, c=projection q := by
  rcases c with ⟨⟨w,e⟩,hc⟩
  change w.length+e.cost=0 at hc
  have hw : w=[] := List.length_eq_zero_iff.mp (by omega)
  have he : e.cost=0 := by omega
  obtain ⟨q,rfl⟩ := (zero_post_iff e).mp he
  subst w
  exact ⟨q,rfl⟩

theorem projection_injective : Function.Injective projection := by
  intro q r h
  have he := congrArg (fun c : ZeroCode => c.val.post) h
  exact Post.input.inj he

def zeroCodeEquiv : Bool ≃ ZeroCode := Equiv.ofBijective projection
  ⟨projection_injective,fun c => by obtain ⟨q,rfl⟩ := zero_code_normal_form c; exact ⟨q,rfl⟩⟩

instance : Fintype ZeroCode := Fintype.ofEquiv Bool zeroCodeEquiv

theorem actual_classical_syntax_count : Fintype.card ZeroCode=2 := by
  rw [←Fintype.card_congr zeroCodeEquiv]
  decide

theorem raw_native_implementation (c : Raw) :
    ∃ k : MultiCode Bool Bool 0 (c.gateWord.length+1),
      ∀ rho, codeReadout k rho=c.run rho := by
  exact terminal_z_code_coverage false c.gateWord c.gateWord.length 0 (by rfl)
    (fun b => c.post.eval (recordBits b))

theorem projected_native_bill (q : Bool) :
    (projection q).val.cost=0 ∧
    multiGateCount (terminalZProgram false (projection q).val.gateWord)=0 ∧
    multiMeasurementRounds (terminalZProgram false (projection q).val.gateWord)=1 ∧
    multiDepth (terminalZProgram false (projection q).val.gateWord)=1 := by
  exact ⟨rfl,actual_parallel_z_resource_bill.1,
    actual_parallel_z_resource_bill.2.2.1,actual_parallel_z_resource_bill.2.2.2⟩

def denote (c : ZeroCode) (x : Fin 4) : Bool := c.val.post.eval (recordBits (catalogWord x))

theorem projection_denote (q : Bool) : denote (projection q)=wireDenote (bitOfWire q) := by
  funext x
  change decide (catalogWord x q=1)=_
  rw [catalog_wire_bit]
  cases wireDenote (bitOfWire q) x <;> decide

def classicalDenotations : Finset (Fin 4 → Bool) := (Finset.univ : Finset ZeroCode).image denote

theorem actual_classical_denotations : classicalDenotations=decoded Finset.univ wireDenote := by
  ext f
  constructor
  · intro h
    obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨q,rfl⟩ := zero_code_normal_form c
    exact Finset.mem_image.mpr ⟨bitOfWire q,Finset.mem_univ _,(projection_denote q).symm⟩
  · intro h
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    fin_cases i
    · exact Finset.mem_image.mpr ⟨projection false,Finset.mem_univ _,projection_denote false⟩
    · exact Finset.mem_image.mpr ⟨projection true,Finset.mem_univ _,projection_denote true⟩

theorem actual_classical_denotation_count : classicalDenotations.card=2 := by
  rw [actual_classical_denotations,wire_distinct_denotations]

theorem actual_zero_source_readout (c : ZeroCode) (x : Fin 4) :
    c.val.run (radiation x)=FiniteLaw.point (denote c x) := by
  obtain ⟨q,rfl⟩ := zero_code_normal_form c
  change terminalZReadout false [] _ (radiation x)=_
  rw [original_source_basis_return,actual_parallel_z_free_function]
  rfl

theorem actual_encoded_readout (c : ZeroCode) (p : Label) (z : Fin 4) :
    c.val.run (encodedRadiation p z)=FiniteLaw.point (denote c (p.symm z)) := by
  rw [actual_encoded_source_return]
  obtain ⟨q,rfl⟩ := zero_code_normal_form c
  exact actual_parallel_z_free_function false _ _

theorem point_injective {b d : Bool} (h : FiniteLaw.point b=FiniteLaw.point d) : b=d := by
  by_contra hn
  have he := congrArg (fun mu : FiniteLaw Bool => mu.mass b) h
  simp [FiniteLaw.point,hn,Ne.symm hn] at he

def Correct (p : Label) (c : ZeroCode) : Prop :=
  ∀ z : Fin 4, c.val.run (encodedRadiation p z)=FiniteLaw.point (bit0 z)

theorem correct_iff (p : Label) (c : ZeroCode) : Correct p c ↔ denote c=permTarget p := by
  constructor
  · intro h
    funext x
    have he := h (p x)
    rw [actual_encoded_readout,p.symm_apply_apply] at he
    exact point_injective he
  · intro h z
    rw [actual_encoded_readout,h,actual_original_diary_target]

theorem classical_hit_iff (p : Label) :
    (∃ c : ZeroCode, Correct p c) ↔ permTarget p ∈ decoded Finset.univ wireDenote := by
  constructor
  · rintro ⟨c,hc⟩
    obtain ⟨q,rfl⟩ := zero_code_normal_form c
    exact Finset.mem_image.mpr ⟨bitOfWire q,Finset.mem_univ _,
      (projection_denote q).symm.trans ((correct_iff p (projection q)).mp hc)⟩
  · intro hp
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hp
    fin_cases i
    · exact ⟨projection false,(correct_iff p _).mpr ((projection_denote false).trans hi)⟩
    · exact ⟨projection true,(correct_iff p _).mpr ((projection_denote true).trans hi)⟩

def successfulClassicalLabels : Finset Label := allLabels.filter (fun p => ∃ c : ZeroCode, Correct p c)
def successfulClassicalTargets := successfulClassicalLabels.image permTarget

theorem same_classical_basis_labels : successfulClassicalLabels=successfulNativeLabels := by
  ext p
  simp only [successfulClassicalLabels,successfulNativeLabels,Finset.mem_filter,
    classical_hit_iff,native_zero_hit_iff]

theorem actual_classical_counts : successfulClassicalTargets.card=2 ∧
    successfulClassicalLabels.card=8 := by
  constructor
  · change (successfulClassicalLabels.image permTarget).card=2
    rw [same_classical_basis_labels]
    exact actual_native_distinct_count
  · rw [same_classical_basis_labels]
    exact actual_native_label_count

theorem actual_classical_fractions :
    (successfulClassicalTargets.card : ℚ)/allTargets.card=1/3 ∧
    (successfulClassicalLabels.card : ℚ)/allLabels.card=1/3 := by
  rw [actual_classical_counts.1,actual_classical_counts.2,
    actual_distinct_targets_count,reversible_labels_count]
  norm_num

/-- ONE actual projection selected from the SAME native quantum code,
uniformly for every catalog input. The physical classical implementation
adds the charged final Z round; the quantum gate bill remains zero. -/
theorem same_quantum_code_readout (k : QuantumCode Bool Unit 0 0) :
    ∃ c : ZeroCode, ∀ x : Fin 4,
      quantumCodeRun k (basisState (zeroWord Unit,catalogWord x))=
        basisState (zeroWord Unit,flagWord (fun _ : Unit => denote c x)) := by
  obtain ⟨q,hq⟩ := every_zero_quantum_code_is_wire k
  refine ⟨projection q,?_⟩
  intro x
  rw [hq]
  apply congrArg basisState
  refine Prod.ext rfl ?_
  funext u
  rw [projection_denote]
  exact catalog_wire_bit q x

theorem original_unit_fidelity_classical_return (p : Label) (k : QuantumCode Bool Unit 0 0)
    (hf : quantumBellFidelity (quantumCodeRun k (averageReference p))=1) :
    ∃ c : ZeroCode, Correct p c := by
  have hk := (original_source_correct_iff p k).mp
    (actual_average_unit_fidelity_basis_correct p k hf)
  obtain ⟨c,hc⟩ := same_quantum_code_readout k
  refine ⟨c,(correct_iff p c).mpr ?_⟩
  funext x
  have he := basisState_injective ((hc x).symm.trans (hk x))
  have hb := congrFun (congrArg Prod.snd he) ()
  cases h1 : denote c x <;> cases h2 : permTarget p x <;>
    simp [flagWord,h1,h2] at hb ⊢

theorem parity_classical_zero_failure : ¬∃ c : ZeroCode, Correct parityLabel c := by
  intro h
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp ((classical_hit_iff parityLabel).mp h)
  exact parity_not_wire i (hi.trans parity_label_target)

#print axioms zero_post_iff
#print axioms postprocessor_full_expressiveness
#print axioms truth_table_charged_cost
#print axioms zero_code_normal_form
#print axioms actual_classical_syntax_count
#print axioms raw_native_implementation
#print axioms projected_native_bill
#print axioms projection_denote
#print axioms actual_classical_denotations
#print axioms actual_classical_denotation_count
#print axioms actual_zero_source_readout
#print axioms actual_encoded_readout
#print axioms correct_iff
#print axioms classical_hit_iff
#print axioms same_classical_basis_labels
#print axioms actual_classical_counts
#print axioms actual_classical_fractions
#print axioms same_quantum_code_readout
#print axioms original_unit_fidelity_classical_return
#print axioms parity_classical_zero_failure
end SixBirdsBH.Decoding.Counting.Classical
