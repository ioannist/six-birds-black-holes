import SixBirdsBH.Decoding.Counting.Source

/-! Exact image count of the ACTUAL unrestricted native zero-budget quantum
code class, evaluated on basis preparations. Both wire denotations are earned
by literal codes. This counts basis-correct targets; exact coherent success
is a subset, not an equivalence, because phase information can leak. -/
noncomputable section
set_option maxHeartbeats 2000000
attribute [local instance] Classical.propDecidable
open scoped BigOperators Matrix
namespace SixBirdsBH.Decoding.Counting.NativeCount
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Decoding
open SixBirdsBH.Decoding.Counting.Core SixBirdsBH.Decoding.Counting.NativeZero
open SixBirdsBH.Decoding.Counting.Source

/-- Fixed native source, inverse encoder, original diary and SAME actual code. -/
def BasisCorrect {a d : Nat} (p : Label) (c : QuantumCode Bool Unit a d) : Prop :=
  ∀ z : Fin 4, quantumCodeRun c ((basisState (zeroWord Unit)).tensor (encodedRadiation p z))=
    basisState (zeroWord Unit,flagWord (fun _ : Unit => bit0 z))

theorem original_source_correct_iff {a d : Nat} (p : Label) (c : QuantumCode Bool Unit a d) :
    BasisCorrect p c ↔ ∀ x : Fin 4,
      quantumCodeRun c (basisState (zeroWord Unit,catalogWord x))=
        basisState (zeroWord Unit,flagWord (fun _ : Unit => permTarget p x)) := by
  constructor
  · intro h x
    have hh := h (p x)
    rw [actual_encoded_source_return,p.symm_apply_apply,basisState_tensor] at hh
    exact hh
  · intro h z
    rw [actual_encoded_source_return,basisState_tensor,h,actual_original_diary_target]

def wireCode (q : Bool) : QuantumCode Bool Unit 0 0 :=
  ⟨⟨⟨0,by decide⟩,⟨[],(mem_multiBoundedWords _ _).mpr (by rfl)⟩,
    {q},fun _ => ()⟩,singletonWireEquiv q⟩

theorem literal_wire_code_return (q : Bool) (x : Fin 4) :
    quantumCodeRun (wireCode q) (basisState (zeroWord Unit,catalogWord x))=
      basisState (zeroWord Unit,flagWord (fun _ : Unit => wireDenote (bitOfWire q) x)) := by
  change (realizedQuantum 0 [] {q} (basisState (zeroWord Unit,catalogWord x))).reindex
    (Equiv.prodCongr (Equiv.refl _) (wireBasisEquiv (singletonWireEquiv q)))=_
  rw [realized_quantum_empty,zero_ancilla_reference,output_reference,
    basisState_reindex,product_basis_marginal,basisState_reindex]
  apply congrArg basisState
  refine Prod.ext rfl ?_
  funext u
  exact catalog_wire_bit q x

theorem both_native_wires_realized (i : Fin 2) :
    ∃ c : QuantumCode Bool Unit 0 0, ∀ x : Fin 4,
      quantumCodeRun c (basisState (zeroWord Unit,catalogWord x))=
        basisState (zeroWord Unit,flagWord (fun _ : Unit => wireDenote i x)) := by
  fin_cases i
  · exact ⟨wireCode false,literal_wire_code_return false⟩
  · exact ⟨wireCode true,literal_wire_code_return true⟩

theorem native_zero_hit_iff (p : Label) :
    (∃ c : QuantumCode Bool Unit 0 0, BasisCorrect p c) ↔
      permTarget p ∈ decoded Finset.univ wireDenote := by
  constructor
  · rintro ⟨c,hc⟩
    obtain ⟨i,hi⟩ := actual_native_zero_basis_return c
    refine Finset.mem_image.mpr ⟨i,Finset.mem_univ _,?_⟩
    funext x
    have h := basisState_injective ((hi x).symm.trans ((original_source_correct_iff p c).mp hc x))
    have hh := congrFun (congrArg Prod.snd h) ()
    cases hw : wireDenote i x <;> cases hp : permTarget p x <;>
      simp [flagWord,hw,hp] at hh ⊢
  · intro hp
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hp
    obtain ⟨c,hc⟩ := both_native_wires_realized i
    refine ⟨c,(original_source_correct_iff p c).mpr ?_⟩
    intro x
    rw [hc,hi]

def successfulNativeLabels : Finset Label :=
  allLabels.filter (fun p => ∃ c : QuantumCode Bool Unit 0 0, BasisCorrect p c)

def successfulNativeTargets : Finset (Fin 4 → Bool) := successfulNativeLabels.image permTarget

theorem actual_native_label_set : successfulNativeLabels=
    successfulLabels allLabels permTarget Finset.univ wireDenote := by
  ext p
  simp only [successfulNativeLabels,successfulLabels,Finset.mem_filter,native_zero_hit_iff]

theorem actual_native_target_set : successfulNativeTargets=
    hits allLabels permTarget Finset.univ wireDenote := by
  ext t
  simp only [successfulNativeTargets,actual_native_label_set,successfulLabels,
    hits,targets,Finset.mem_image,Finset.mem_filter,Finset.mem_inter]
  constructor
  · rintro ⟨p,⟨hp,hpd⟩,rfl⟩
    exact ⟨⟨p,hp,rfl⟩,hpd⟩
  · rintro ⟨⟨p,hp,rfl⟩,hpd⟩
    exact ⟨p,⟨hp,hpd⟩,rfl⟩

theorem actual_native_distinct_count : successfulNativeTargets.card=2 := by
  rw [actual_native_target_set,wire_target_hits]

theorem actual_native_label_count : successfulNativeLabels.card=8 := by
  rw [actual_native_label_set,wire_label_hits]

/-- Actual native BASIS success fraction. Coherent success receives only the
necessary-condition upper bound after its fidelity/formation/source return. -/
theorem actual_native_basis_fractions :
    (successfulNativeTargets.card : ℚ)/allTargets.card=1/3 ∧
    (successfulNativeLabels.card : ℚ)/allLabels.card=1/3 := by
  rw [actual_native_distinct_count,actual_distinct_targets_count,
    actual_native_label_count,reversible_labels_count]
  norm_num

#print axioms original_source_correct_iff
#print axioms literal_wire_code_return
#print axioms both_native_wires_realized
#print axioms native_zero_hit_iff
#print axioms actual_native_label_set
#print axioms actual_native_target_set
#print axioms actual_native_distinct_count
#print axioms actual_native_label_count
#print axioms actual_native_basis_fractions
end SixBirdsBH.Decoding.Counting.NativeCount
