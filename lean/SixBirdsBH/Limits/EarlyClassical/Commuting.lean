import SixBirdsBH.Limits.UniformPurity.Transitive
import SixBirdsBH.Evaporation.FrameSynthesis.Relabel
import Mathlib.Logic.Equiv.Option

/-! DRAFT until focused receipt. One actual same-wire signed commuting-pair
normalizer, with independence required on BINARY rows, not signed Pauli tags. -/
noncomputable section
open scoped BigOperators Matrix CharTwo
namespace SixBirdsBH.Limits.EarlyClassical
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
open SixBirdsBH.Decoding.PartialCut SixBirdsBH.Evaporation.GeneratorFaithfulness
open SixBirdsBH.Evaporation.NormalizerFrames SixBirdsBH.Evaporation.FrameSynthesis
open SixBirdsBH.Limits.UniformPurity
variable {A : Type*} [Fintype A] [DecidableEq A]

theorem trim_lift_gate (g : CliffordGate A) (p : Pauli (Option A)) :
    trim ((g.map someEmbedding).updatePauli p)=g.updatePauli (trim p) := by
  rw [CliffordGate.updatePauli_eq_updateBits,CliffordGate.updatePauli_eq_updateBits]
  cases g with
  | single g c =>
    apply Pauli.ext_labels
    · rfl
    all_goals intro w; simp [trim,CliffordGate.map,someEmbedding,CliffordGate.updateBits]
  | cx c t hct =>
    apply Pauli.ext_labels
    · rfl
    all_goals intro w; simp [trim,CliffordGate.map,someEmbedding,CliffordGate.updateBits]

theorem lift_gate_head_bits (g : CliffordGate A) (p : Pauli (Option A)) :
    ((g.map someEmbedding).updatePauli p).x none=p.x none ∧
      ((g.map someEmbedding).updatePauli p).z none=p.z none := by
  rw [CliffordGate.updatePauli_eq_updateBits]
  cases g with
  | single g c => simp [CliffordGate.map,someEmbedding,CliffordGate.updateBits]
  | cx c t hct => simp [CliffordGate.map,someEmbedding,CliffordGate.updateBits]

theorem trim_lift_word (word : List (CliffordGate A)) (p : Pauli (Option A)) :
    trim (pauliAfter (liftRest word) p)=pauliAfter word (trim p) := by
  induction word generalizing p with
  | nil => rfl
  | cons g gs ih =>
    change trim (pauliAfter (liftRest gs) ((g.map someEmbedding).updatePauli p))=_
    rw [ih,trim_lift_gate]
    rfl

theorem lift_word_head_bits (word : List (CliffordGate A)) (p : Pauli (Option A)) :
    (pauliAfter (liftRest word) p).x none=p.x none ∧
      (pauliAfter (liftRest word) p).z none=p.z none := by
  induction word generalizing p with
  | nil => exact ⟨rfl,rfl⟩
  | cons g gs ih =>
    change (pauliAfter (liftRest gs) ((g.map someEmbedding).updatePauli p)).x none=p.x none ∧
      (pauliAfter (liftRest gs) ((g.map someEmbedding).updatePauli p)).z none=p.z none
    have ht := ih ((g.map someEmbedding).updatePauli p)
    have hg := lift_gate_head_bits g p
    exact ⟨ht.1.trans hg.1,ht.2.trans hg.2⟩

theorem nontrivial_commuting_rest (p : Pauli (Option A)) (hx:p.x none=false)
    (hn:p.binary≠0) (hz:p.binary≠(inputZ none).binary) : (trim p).binary≠0 := by
  intro ht
  have hxs (w : A) : p.x (some w)=false := by
    apply (bitValue_zero _).mp
    exact congrArg (fun v : BinaryLabel A=>v.1 w) ht
  have hzs (w : A) : p.z (some w)=false := by
    apply (bitValue_zero _).mp
    exact congrArg (fun v : BinaryLabel A=>v.2 w) ht
  cases hh:p.z none with
  | false =>
    apply hn
    apply Prod.ext <;> funext o <;> cases o <;>
      simp [Pauli.binary,hx,hh,hxs,hzs,bitValue]
  | true =>
    apply hz
    apply Prod.ext <;> funext o <;> cases o <;>
      simp [Pauli.binary,inputZ,hx,hh,hxs,hzs,bitValue]

/-- Clear a residual Z-head factor by the CORRECT CX direction, preserving
that head and retaining the exact signed phase established on the rest. -/
theorem clear_second_z (c : A) (p : Pauli (Option A)) (hp:p.phaseIndex=0)
    (hx:∀o,p.x o=false) (hz:∀w,p.z (some w)=if w=c then true else false) :
    ∃ word : List (CliffordGate (Option A)),
      pauliAfter word (inputZ none)=inputZ none ∧ pauliAfter word p=inputZ (some c) := by
  cases hh:p.z none with
  | false =>
    refine ⟨[],rfl,?_⟩
    apply Pauli.ext_labels hp
    · intro o; simp [pauliAfter,inputZ,hx]
    · intro o; cases o with
      | none => simp [pauliAfter,inputZ,hh]
      | some w => simp [pauliAfter,inputZ,hz]
  | true =>
    let g : CliffordGate (Option A) := .cx none (some c) (by simp)
    refine ⟨[g],?_,?_⟩
    · change g.updatePauli (inputZ none)=inputZ none
      rw [CliffordGate.updatePauli_eq_updateBits]
      apply Pauli.ext_labels
      · rfl
      all_goals intro o; cases o <;> simp [g,CliffordGate.updateBits,inputZ]
    · change g.updatePauli p=inputZ (some c)
      rw [CliffordGate.updatePauli_eq_updateBits]
      apply Pauli.ext_labels
      · exact hp
      · intro o; cases o <;> simp [g,CliffordGate.updateBits,inputZ,hx]
      · intro o; cases o with
        | none => simp [g,CliffordGate.updateBits,inputZ,hh,hz]
        | some w => simp [g,CliffordGate.updateBits,inputZ,hz]

/-- FIRST actual pair endpoint. One literal chronological word normalizes two
signed Hermitian, independent COMMUTING rows on the SAME Option A wires. -/
theorem commuting_pair_option_to_zz (c : A) (p q : Pauli (Option A))
    (hp:p.matrixᴴ=p.matrix) (hq:q.matrixᴴ=q.matrix)
    (hnp:p.binary≠0) (hnq:q.binary≠0) (hne:p.binary≠q.binary)
    (hcomm:labelPairing p.binary q.binary=0) :
    ∃ word : List (CliffordGate (Option A)),
      pauliAfter word p=inputZ none ∧ pauliAfter word q=inputZ (some c) := by
  obtain ⟨a,ha⟩ := signed_noncentral_to_z none p hp hnp
  let q1 := pauliAfter a q
  have hpa : wordBinary a p.binary=(inputZ none).binary := by rw [wordBinary_actual,ha]
  have hqa : wordBinary a q.binary=q1.binary := wordBinary_actual a q
  have hnq1 : q1.binary≠0 := by
    intro he
    apply hnq
    apply (wordBinary a).injective
    rw [hqa,he,map_zero]
  have hneq1 : q1.binary≠(inputZ none).binary := by
    intro he
    apply hne
    apply (wordBinary a).injective
    rw [hpa,hqa,he]
  have hpair : labelPairing (inputZ none).binary q1.binary=0 := by
    rw [← hpa,← hqa]
    exact (wordBinary_pairing a p.binary q.binary).trans hcomm
  have hx1 : q1.x none=false := by
    have hZ : (inputZ (none : Option A)).binary=zLabel none := by
      simpa [inputAxis] using (inputAxis_binary (true,(none : Option A)))
    rw [hZ,pairing_symm,pairing_z_right] at hpair
    exact (bitValue_zero _).mp hpair
  have ht : (trim q1).binary≠0 := nontrivial_commuting_rest q1 hx1 hnq1 hneq1
  have htH : (trim q1).matrixᴴ=(trim q1).matrix := by
    apply phase_parity_hermitian
    have h := hermitian_phase_parity q1 (pauliAfter_hermitian a q hq)
    rw [overlap_trim q1 hx1] at h
    exact h
  obtain ⟨b,hb⟩ := signed_noncentral_to_z c (trim q1) htH ht
  let q2 := pauliAfter (liftRest b) q1
  have htrim : trim q2=inputZ c := (trim_lift_word b q1).trans hb
  have hhead := lift_word_head_bits b q1
  have hp2 : q2.phaseIndex=0 := congrArg Pauli.phaseIndex htrim
  have hx2 : ∀o,q2.x o=false := by
    intro o
    cases o with
    | none => exact hhead.1.trans hx1
    | some w => simpa [trim,inputZ] using congrArg (fun t : Pauli A=>t.x w) htrim
  have hz2 : ∀w,q2.z (some w)=if w=c then true else false := by
    intro w
    simpa [trim,inputZ] using congrArg (fun t : Pauli A=>t.z w) htrim
  obtain ⟨d,hdp,hdq⟩ := clear_second_z c q2 hp2 hx2 hz2
  refine ⟨a++liftRest b++d,?_,?_⟩
  · rw [pauliAfter_append,pauliAfter_append,ha]
    have hbhead : pauliAfter (liftRest b) (inputZ (none : Option A))=inputZ none := by
      simpa [inputAxis] using liftRest_fixes_head b true
    rw [hbhead,hdp]
  · rw [pauliAfter_append,pauliAfter_append]
    exact hdq

#print axioms trim_lift_gate
#print axioms lift_gate_head_bits
#print axioms trim_lift_word
#print axioms lift_word_head_bits
#print axioms nontrivial_commuting_rest
#print axioms clear_second_z
#print axioms commuting_pair_option_to_zz
end SixBirdsBH.Limits.EarlyClassical
