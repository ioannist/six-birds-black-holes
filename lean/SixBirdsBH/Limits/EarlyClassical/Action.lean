import SixBirdsBH.Limits.EarlyClassical.Pair
import SixBirdsBH.Limits.UniformPurity.Observable
import SixBirdsBH.Evaporation.FinalChannelSource.Channels

/-! UNCHECKED until focused receipt: actual channel action on binary rows and
independent commuting pairs, with uniform incidence earned by translation. -/
noncomputable section
open scoped BigOperators Matrix CharTwo
namespace SixBirdsBH.Limits.EarlyClassical
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
open SixBirdsBH.Decoding.PartialCut SixBirdsBH.Evaporation.GeneratorFaithfulness
open SixBirdsBH.Evaporation.NormalizerFrames SixBirdsBH.Evaporation.FrameSynthesis
open SixBirdsBH.Evaporation.UniformNormalizerChannels
open SixBirdsBH.Limits.UniformPurity SixBirdsBH.Evaporation.FinalChannelSource
variable {W : Type*} [Fintype W] [DecidableEq W]

def hermitianLabel (v : BinaryLabel W) : Pauli W := tensorPauli (pauliCoordinates (labelPauli v))
theorem hermitianLabel_binary (v : BinaryLabel W) : (hermitianLabel v).binary=v := by
  rw [hermitianLabel,pauliCoordinates_binary,labelPauli_binary]
theorem hermitianLabel_hermitian (v : BinaryLabel W) :
    (hermitianLabel v).matrixᴴ=(hermitianLabel v).matrix := tensorPauli_hermitian _

def labelImage (C : PhysicalNormalizerChannel W) : BinaryLabel W ≃ₗ[ZMod 2] BinaryLabel W :=
  wordBinary (channelWord C)

theorem channel_word_pauli (C : PhysicalNormalizerChannel W) (p : Pauli W) :
    C.val p.matrix=(pauliAfter (channelWord C) p).matrix := by
  have h := congrArg (fun D : PhysicalNormalizerChannel W=>D.val p.matrix) (channelWord_channel C)
  change conjugate (cliffordCircuitMatrix (channelWord C)) p.matrix=C.val p.matrix at h
  rw [conjugate,pauliAfter_matrix] at h
  exact h.symm

theorem labelImage_word (word : List (CliffordGate W)) (v : BinaryLabel W) :
    labelImage (normalizerChannel (cliffordCircuitMatrix word) (cliffordCircuit_isClifford _)) v=
      wordBinary word v := by
  let C := normalizerChannel (cliffordCircuitMatrix word) (cliffordCircuit_isClifford word)
  have h : (pauliAfter (channelWord C) (labelPauli v)).matrix=
      (pauliAfter word (labelPauli v)).matrix := by
    rw [←channel_word_pauli]
    change conjugate (cliffordCircuitMatrix word) (labelPauli v).matrix=_
    rw [conjugate,pauliAfter_matrix]
  have hb := congrArg Pauli.binary (pauli_matrix_injective h)
  simpa only [←wordBinary_actual,labelPauli_binary] using hb

theorem labelImage_mul (A B : PhysicalNormalizerChannel W) (v : BinaryLabel W) :
    labelImage (channelMul A B) v=labelImage A (labelImage B v) := by
  have h : (pauliAfter (channelWord (channelMul A B)) (labelPauli v)).matrix=
      (pauliAfter (channelWord A) (pauliAfter (channelWord B) (labelPauli v))).matrix := by
    rw [←channel_word_pauli,channelMul_apply,←channel_word_pauli,←channel_word_pauli]
  have hb := congrArg Pauli.binary (pauli_matrix_injective h)
  simpa only [←wordBinary_actual,labelPauli_binary] using hb

def CommutingPair (W : Type*) [Fintype W] :=
  {pq : BinaryLabel W × BinaryLabel W // pq.1≠0 ∧ pq.2≠0 ∧ pq.1≠pq.2 ∧ labelPairing pq.1 pq.2=0}
instance : Fintype (CommutingPair W) := by
  classical
  unfold CommutingPair
  infer_instance
instance : DecidableEq (CommutingPair W) := Classical.decEq _

def pairAction (C : PhysicalNormalizerChannel W) (p : CommutingPair W) : CommutingPair W :=
  ⟨(labelImage C p.val.1,labelImage C p.val.2),by
    refine ⟨?_,?_,?_,?_⟩
    · intro h; exact p.property.1 ((labelImage C).injective (by simpa using h))
    · intro h; exact p.property.2.1 ((labelImage C).injective (by simpa using h))
    · intro h; exact p.property.2.2.1 ((labelImage C).injective h)
    · exact (wordBinary_pairing (channelWord C) _ _).trans p.property.2.2.2⟩

theorem pairAction_mul (A B : PhysicalNormalizerChannel W) (p : CommutingPair W) :
    pairAction (channelMul A B) p=pairAction A (pairAction B p) := by
  apply Subtype.ext
  exact Prod.ext (labelImage_mul A B p.val.1) (labelImage_mul A B p.val.2)

theorem pairAction_injective (A : PhysicalNormalizerChannel W) : Function.Injective (pairAction A) := by
  intro p q h
  apply Subtype.ext
  have hh := congrArg Subtype.val h
  exact Prod.ext ((labelImage A).injective (congrArg Prod.fst hh))
    ((labelImage A).injective (congrArg Prod.snd hh))

theorem actual_pair_action_transitive (c d : W) (hcd:c≠d) (p q : CommutingPair W) :
    ∃ A : PhysicalNormalizerChannel W,pairAction A p=q := by
  obtain ⟨word,hp,hq⟩ := signed_commuting_pair_transitive c d hcd
    (hermitianLabel p.val.1) (hermitianLabel p.val.2)
    (hermitianLabel q.val.1) (hermitianLabel q.val.2)
    (hermitianLabel_hermitian _) (hermitianLabel_hermitian _)
    (hermitianLabel_hermitian _) (hermitianLabel_hermitian _)
    (by rw [hermitianLabel_binary]; exact p.property.1)
    (by rw [hermitianLabel_binary]; exact p.property.2.1)
    (by rw [hermitianLabel_binary,hermitianLabel_binary]; exact p.property.2.2.1)
    (by rw [hermitianLabel_binary]; exact q.property.1)
    (by rw [hermitianLabel_binary]; exact q.property.2.1)
    (by rw [hermitianLabel_binary,hermitianLabel_binary]; exact q.property.2.2.1)
    (by simpa only [hermitianLabel_binary] using p.property.2.2.2)
    (by simpa only [hermitianLabel_binary] using q.property.2.2.2)
  refine ⟨normalizerChannel (cliffordCircuitMatrix word) (cliffordCircuit_isClifford _),?_⟩
  apply Subtype.ext
  apply Prod.ext
  · change labelImage _ p.val.1=q.val.1
    rw [labelImage_word,←hermitianLabel_binary p.val.1,wordBinary_actual,hp,hermitianLabel_binary]
  · change labelImage _ p.val.2=q.val.2
    rw [labelImage_word,←hermitianLabel_binary p.val.2,wordBinary_actual,hq,hermitianLabel_binary]

def pairLaw (p : CommutingPair W) : FiniteLaw (CommutingPair W) :=
  uniformChannelLaw.push (fun C=>pairAction C p)

/-- Uniformity is DERIVED for the actual complete-channel image of the pair.
It is not a uniform-word law, a frame census or an orbit-uniformity premise. -/
theorem pairLaw_mass_equal (c d : W) (hcd:c≠d) (p q r : CommutingPair W) :
    (pairLaw p).mass q=(pairLaw p).mass r := by
  obtain ⟨A,hA⟩ := actual_pair_action_transitive c d hcd q r
  have hc (C : PhysicalNormalizerChannel W) :
      pairAction (channelMul A C) p=r ↔ pairAction C p=q := by
    rw [pairAction_mul,←hA]
    exact (pairAction_injective A).eq_iff
  change (∑ C : PhysicalNormalizerChannel W,if pairAction C p=q then _ else 0)=
    ∑ C : PhysicalNormalizerChannel W,if pairAction C p=r then _ else 0
  simp_rw [uniformChannel_mass]
  calc
    _=(∑ C : PhysicalNormalizerChannel W,if pairAction (channelMul A C) p=r then
        (Fintype.card (PhysicalNormalizerChannel W) : ℝ)⁻¹ else 0) := by simp_rw [hc]
    _=_ := (Equiv.sum_comp (channelLeftEquiv A) (fun C : PhysicalNormalizerChannel W=>
      if pairAction C p=r then (Fintype.card (PhysicalNormalizerChannel W) : ℝ)⁻¹ else 0))

theorem pairLaw_mass (c d : W) (hcd:c≠d) (p q : CommutingPair W) :
    (pairLaw p).mass q=(Fintype.card (CommutingPair W) : ℝ)⁻¹ := by
  letI : Nonempty (CommutingPair W) := ⟨p⟩
  have h := (pairLaw p).total
  have he (r : CommutingPair W) : (pairLaw p).mass r=(pairLaw p).mass q :=
    pairLaw_mass_equal c d hcd p r q
  simp_rw [he] at h
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at h
  have hn : (Fintype.card (CommutingPair W) : ℝ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  rw [←one_div]
  apply (eq_div_iff hn).2
  simpa only [mul_comm] using h

#print axioms hermitianLabel_binary
#print axioms channel_word_pauli
#print axioms labelImage_word
#print axioms labelImage_mul
#print axioms pairAction_mul
#print axioms pairAction_injective
#print axioms actual_pair_action_transitive
#print axioms pairLaw_mass_equal
#print axioms pairLaw_mass
end SixBirdsBH.Limits.EarlyClassical
