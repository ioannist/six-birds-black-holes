import SixBirdsBH.Limits.EarlyClassical.Commuting

/-! UNCHECKED until a focused receipt: arbitrary SAME-W paired normalizer and
actual matrix-pair transitivity. No signed distinctness shortcut. -/
noncomputable section
open scoped BigOperators Matrix CharTwo
namespace SixBirdsBH.Limits.EarlyClassical
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
open SixBirdsBH.Decoding.PartialCut SixBirdsBH.Evaporation.GeneratorFaithfulness
open SixBirdsBH.Evaporation.NormalizerFrames SixBirdsBH.Evaporation.FrameSynthesis
variable {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]

theorem relabel_binary_eq_iff (e : W ≃ V) (p q : Pauli W) :
    (p.relabel e).binary=(q.relabel e).binary ↔ p.binary=q.binary := by
  constructor
  · intro h
    apply Prod.ext <;> funext w
    · have hh := congrArg (fun v : BinaryLabel V=>v.1 (e w)) h
      simpa [Pauli.binary,Pauli.relabel] using hh
    · have hh := congrArg (fun v : BinaryLabel V=>v.2 (e w)) h
      simpa [Pauli.binary,Pauli.relabel] using hh
  · intro h
    apply Prod.ext <;> funext v
    · exact congrArg (fun t : BinaryLabel W=>t.1 (e.symm v)) h
    · exact congrArg (fun t : BinaryLabel W=>t.2 (e.symm v)) h

theorem relabel_binary_nonzero (e : W ≃ V) (p : Pauli W) (hn:p.binary≠0) :
    (p.relabel e).binary≠0 := by
  intro h
  apply hn
  apply Prod.ext <;> funext w
  · have hh := congrArg (fun v : BinaryLabel V=>v.1 (e w)) h
    simpa [Pauli.binary,Pauli.relabel] using hh
  · have hh := congrArg (fun v : BinaryLabel V=>v.2 (e w)) h
    simpa [Pauli.binary,Pauli.relabel] using hh

theorem relabel_hermitian (e : W ≃ V) (p : Pauli W) (hp:p.matrixᴴ=p.matrix) :
    (p.relabel e).matrixᴴ=(p.relabel e).matrix := by
  rw [Pauli.relabel_matrix,←relocate_adjoint,hp]

theorem relabel_symm_return (e : W ≃ V) (p : Pauli W) :
    (p.relabel e).relabel e.symm=p := by
  apply Pauli.ext_labels
  · rfl
  all_goals intro w; simp [Pauli.relabel]

/-- A literal SAME-W Clifford word sends an arbitrary signed Hermitian pair
of binary-independent commuting noncentral rows to two fixed positive Z axes. -/
theorem commuting_pair_to_zz (c d : W) (hcd:c≠d) (p q : Pauli W)
    (hp:p.matrixᴴ=p.matrix) (hq:q.matrixᴴ=q.matrix)
    (hnp:p.binary≠0) (hnq:q.binary≠0) (hne:p.binary≠q.binary)
    (hcomm:labelPairing p.binary q.binary=0) :
    ∃ word : List (CliffordGate W),
      pauliAfter word p=inputZ c ∧ pauliAfter word q=inputZ d := by
  let e : Option {w : W // w≠c} ≃ W := Equiv.optionSubtypeNe c
  let dr : {w : W // w≠c} := ⟨d,Ne.symm hcd⟩
  obtain ⟨word,hp',hq'⟩ := commuting_pair_option_to_zz dr
    (p.relabel e.symm) (q.relabel e.symm)
    (relabel_hermitian e.symm p hp) (relabel_hermitian e.symm q hq)
    (relabel_binary_nonzero e.symm p hnp) (relabel_binary_nonzero e.symm q hnq)
    (fun h=>hne ((relabel_binary_eq_iff e.symm p q).mp h))
    (by rw [pairing_relabel]; exact hcomm)
  refine ⟨word.map (CliffordGate.map e.toEmbedding),?_,?_⟩
  · have h := word_relabel e word (p.relabel e.symm)
    have hr : (p.relabel e.symm).relabel e=p := by
      simpa only [Equiv.symm_symm] using relabel_symm_return e.symm p
    rw [hr,hp'] at h
    have hh : (inputZ (none : Option {w : W // w≠c})).relabel e=inputZ c := by
      simpa [inputAxis,e] using relabel_inputAxis e (true,none)
    exact h.trans hh
  · have h := word_relabel e word (q.relabel e.symm)
    have hr : (q.relabel e.symm).relabel e=q := by
      simpa only [Equiv.symm_symm] using relabel_symm_return e.symm q
    rw [hr,hq'] at h
    have hh : (inputZ (some dr)).relabel e=inputZ d := by
      simpa [inputAxis,e,dr] using relabel_inputAxis e (true,some dr)
    exact h.trans hh

theorem signed_commuting_pair_transitive (c d : W) (hcd:c≠d)
    (p q a b : Pauli W)
    (hp:p.matrixᴴ=p.matrix) (hq:q.matrixᴴ=q.matrix)
    (ha:a.matrixᴴ=a.matrix) (hb:b.matrixᴴ=b.matrix)
    (hnp:p.binary≠0) (hnq:q.binary≠0) (hne:p.binary≠q.binary)
    (hna:a.binary≠0) (hnb:b.binary≠0) (hnab:a.binary≠b.binary)
    (hpq:labelPairing p.binary q.binary=0) (hab:labelPairing a.binary b.binary=0) :
    ∃ word : List (CliffordGate W),pauliAfter word p=a ∧ pauliAfter word q=b := by
  obtain ⟨u,hup,huq⟩ := commuting_pair_to_zz c d hcd p q hp hq hnp hnq hne hpq
  obtain ⟨v,hva,hvb⟩ := commuting_pair_to_zz c d hcd a b ha hb hna hnb hnab hab
  refine ⟨u++inverseWord v,?_,?_⟩
  · rw [pauliAfter_append,hup,←hva]
    exact inverseWord_return v a
  · rw [pauliAfter_append,huq,←hvb]
    exact inverseWord_return v b

/-- Actual physical conjugation of BOTH rows by ONE unitary. Full signed
matrix equality, including Hermitian phases; no orbit field is supplied. -/
theorem actual_commuting_pair_transitive (c d : W) (hcd:c≠d)
    (p q a b : Pauli W)
    (hp:p.matrixᴴ=p.matrix) (hq:q.matrixᴴ=q.matrix)
    (ha:a.matrixᴴ=a.matrix) (hb:b.matrixᴴ=b.matrix)
    (hnp:p.binary≠0) (hnq:q.binary≠0) (hne:p.binary≠q.binary)
    (hna:a.binary≠0) (hnb:b.binary≠0) (hnab:a.binary≠b.binary)
    (hpq:labelPairing p.binary q.binary=0) (hab:labelPairing a.binary b.binary=0) :
    ∃ word : List (CliffordGate W),
      conjugate (cliffordCircuitMatrix word) p.matrix=a.matrix ∧
      conjugate (cliffordCircuitMatrix word) q.matrix=b.matrix := by
  obtain ⟨word,hp',hq'⟩ := signed_commuting_pair_transitive c d hcd p q a b
    hp hq ha hb hnp hnq hne hna hnb hnab hpq hab
  refine ⟨word,?_,?_⟩
  · rw [conjugate,pauliAfter_matrix,hp']
  · rw [conjugate,pauliAfter_matrix,hq']

#print axioms relabel_binary_eq_iff
#print axioms relabel_binary_nonzero
#print axioms relabel_hermitian
#print axioms relabel_symm_return
#print axioms commuting_pair_to_zz
#print axioms signed_commuting_pair_transitive
#print axioms actual_commuting_pair_transitive
end SixBirdsBH.Limits.EarlyClassical
