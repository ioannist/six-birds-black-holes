import SixBirdsBH.Limits.OptimizedBudget.DecoratedAntiPair

/-! Four-row decorated anticommuting orbit on the ACTUAL physical channels.
The radical rows are nonzero, distinct and commuting. Pair synthesis is
performed only on the complementary physical wires and lifted literally,
fixing BOTH head axes. All orbit probabilities are earned by translation. -/
noncomputable section
open scoped BigOperators Matrix CharTwo
namespace SixBirdsBH.Limits.OptimizedBudget
attribute [local instance] Classical.propDecidable
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Decoding.PartialCut
open SixBirdsBH.Evaporation.NormalizerFrames SixBirdsBH.Evaporation.FrameSynthesis
open SixBirdsBH.Evaporation.GeneratorFaithfulness
open SixBirdsBH.Evaporation.UniformNormalizerChannels SixBirdsBH.Evaporation.FinalChannelSource
open SixBirdsBH.Limits.EarlyClassical SixBirdsBH.Limits.RecoveryFailure
variable {W : Type*} [Fintype W] [DecidableEq W]

private theorem tail_nonzero {A : Type*} [Fintype A] [DecidableEq A]
    (p : Pauli (Option A)) (hx : p.x none=false) (hz : p.z none=false) (hn : p.binary≠0) :
    (trim p).binary≠0 := by
  intro ht
  apply hn
  apply Prod.ext
  · funext o
    cases o with
    | none => simp [Pauli.binary,hx,bitValue]
    | some w => simpa only [Pauli.binary,trim] using congrArg (fun v : BinaryLabel A=>v.1 w) ht
  · funext o
    cases o with
    | none => simp [Pauli.binary,hz,bitValue]
    | some w => simpa only [Pauli.binary,trim] using congrArg (fun v : BinaryLabel A=>v.2 w) ht

private theorem tail_distinct {A : Type*} [Fintype A] [DecidableEq A]
    (p q : Pauli (Option A)) (hpx : p.x none=false) (hpz : p.z none=false)
    (hqx : q.x none=false) (hqz : q.z none=false) (hne : p.binary≠q.binary) :
    (trim p).binary≠(trim q).binary := by
  intro h
  apply hne
  apply Prod.ext
  · funext o
    cases o with
    | none => simp [Pauli.binary,hpx,hqx]
    | some w => simpa only [Pauli.binary,trim] using congrArg (fun v : BinaryLabel A=>v.1 w) h
  · funext o
    cases o with
    | none => simp [Pauli.binary,hpz,hqz]
    | some w => simpa only [Pauli.binary,trim] using congrArg (fun v : BinaryLabel A=>v.2 w) h

private theorem tail_hermitian {A : Type*} [Fintype A] [DecidableEq A]
    (p : Pauli (Option A)) (hx : p.x none=false) (hp : p.matrixᴴ=p.matrix) :
    (trim p).matrixᴴ=(trim p).matrix := by
  apply phase_parity_hermitian
  have h := hermitian_phase_parity p hp
  rw [overlap_trim p hx] at h
  exact h

/-- TWO actual independent commuting rows are synthesized on Rest. The
lifted word fixes the full signed Z/X pair on the deleted wire. -/
theorem signed_complement_pair_to_zz (c d e : W) (hcd : c≠d) (hce : c≠e) (hde : d≠e)
    (p q : Pauli W) (hp : p.matrixᴴ=p.matrix) (hq : q.matrixᴴ=q.matrix)
    (hnp : p.binary≠0) (hnq : q.binary≠0) (hne : p.binary≠q.binary)
    (hcomm : labelPairing p.binary q.binary=0)
    (hpx : p.x c=false) (hpz : p.z c=false) (hqx : q.x c=false) (hqz : q.z c=false) :
    ∃ word : List (CliffordGate W), pauliAfter word (inputZ c)=inputZ c ∧
      pauliAfter word (inputX c)=inputX c ∧ pauliAfter word p=inputZ d ∧
        pauliAfter word q=inputZ e := by
  let A := {w : W // w≠c}
  let chart : Option A ≃ W := Equiv.optionSubtypeNe c
  let dr : A := ⟨d,Ne.symm hcd⟩
  let er : A := ⟨e,Ne.symm hce⟩
  let p' := p.relabel chart.symm
  let q' := q.relabel chart.symm
  have px : p'.x none=false := by simpa [p',Pauli.relabel,chart] using hpx
  have pz : p'.z none=false := by simpa [p',Pauli.relabel,chart] using hpz
  have qx : q'.x none=false := by simpa [q',Pauli.relabel,chart] using hqx
  have qz : q'.z none=false := by simpa [q',Pauli.relabel,chart] using hqz
  have pn := tail_nonzero p' px pz (relabel_binary_nonzero chart.symm p hnp)
  have qn := tail_nonzero q' qx qz (relabel_binary_nonzero chart.symm q hnq)
  have pne := tail_distinct p' q' px pz qx qz
    (fun h=>hne ((relabel_binary_eq_iff chart.symm p q).mp h))
  have pcomm : labelPairing (trim p').binary (trim q').binary=0 := by
    rw [pairing_trim p' q' px pz]
    exact (pairing_relabel chart.symm p q).trans hcomm
  have hdre : dr≠er := by intro h; exact hde (congrArg Subtype.val h)
  obtain ⟨v,hvp,hvq⟩ := commuting_pair_to_zz dr er hdre (trim p') (trim q')
    (tail_hermitian p' px (relabel_hermitian chart.symm p hp))
    (tail_hermitian q' qx (relabel_hermitian chart.symm q hq)) pn qn pne pcomm
  let word := (liftRest v).map (CliffordGate.map chart.toEmbedding)
  have hhead (b : Bool) : pauliAfter word (inputAxis (b,c))=inputAxis (b,c) := by
    have h := word_relabel chart (liftRest v) (inputAxis (b,none))
    rw [liftRest_fixes_head] at h
    have he : (inputAxis (b,(none : Option A))).relabel chart=inputAxis (b,c) := by
      simpa [chart] using relabel_inputAxis chart (b,none)
    simpa only [word,he] using h
  have hpm : pauliAfter (liftRest v) p'=inputZ (some dr) := by
    rw [←extend_trim p' px pz,liftRest_extend,hvp]
    simpa [inputAxis] using extend_inputAxis (true,dr)
  have hqm : pauliAfter (liftRest v) q'=inputZ (some er) := by
    rw [←extend_trim q' qx qz,liftRest_extend,hvq]
    simpa [inputAxis] using extend_inputAxis (true,er)
  refine ⟨word,?_,?_,?_,?_⟩
  · simpa [inputAxis] using hhead true
  · simpa [inputAxis] using hhead false
  · have h := word_relabel chart (liftRest v) p'
    rw [hpm] at h
    have hpr : p'.relabel chart=p := by
      simpa only [p',Equiv.symm_symm] using relabel_symm_return chart.symm p
    have hzr : (inputZ (some dr)).relabel chart=inputZ d := by
      simpa [inputAxis,chart,dr] using relabel_inputAxis chart (true,some dr)
    simpa only [word,hpr,hzr] using h
  · have h := word_relabel chart (liftRest v) q'
    rw [hqm] at h
    have hqr : q'.relabel chart=q := by
      simpa only [q',Equiv.symm_symm] using relabel_symm_return chart.symm q
    have hzr : (inputZ (some er)).relabel chart=inputZ e := by
      simpa [inputAxis,chart,er] using relabel_inputAxis chart (true,some er)
    simpa only [word,hqr,hzr] using h

def RadicalPairProperty (p : AntiPair W) (uv : BinaryLabel W × BinaryLabel W) : Prop :=
  uv.1≠0 ∧ uv.2≠0 ∧ uv.1≠uv.2 ∧ labelPairing uv.1 uv.2=0 ∧
    (labelPairing p.val.1 uv.1=0 ∧ labelPairing p.val.2 uv.1=0) ∧
    (labelPairing p.val.1 uv.2=0 ∧ labelPairing p.val.2 uv.2=0)

def PairRadicalTwo (p : AntiPair W) := {uv : BinaryLabel W × BinaryLabel W // RadicalPairProperty p uv}
instance (p : AntiPair W) : Fintype (PairRadicalTwo p) := by unfold PairRadicalTwo; infer_instance

def DecoratedAntiPairTwo (W : Type*) [Fintype W] :=
  {p : AntiPair W × (BinaryLabel W × BinaryLabel W) // RadicalPairProperty p.1 p.2}
instance : Fintype (DecoratedAntiPairTwo W) := by unfold DecoratedAntiPairTwo; infer_instance
instance : DecidableEq (DecoratedAntiPairTwo W) := Classical.decEq _

/-- Every hypothesis is exact finite Gram/support data of the input rows. -/
theorem signed_decorated_two_to_zxzz (c d e : W) (hcd : c≠d) (hce : c≠e) (hde : d≠e)
    (p q u v : Pauli W) (hp : p.matrixᴴ=p.matrix) (hq : q.matrixᴴ=q.matrix)
    (hu : u.matrixᴴ=u.matrix) (hv : v.matrixᴴ=v.matrix)
    (hpq : labelPairing p.binary q.binary=1) (hnu : u.binary≠0) (hnv : v.binary≠0)
    (hne : u.binary≠v.binary) (huv : labelPairing u.binary v.binary=0)
    (hpu : labelPairing p.binary u.binary=0) (hqu : labelPairing q.binary u.binary=0)
    (hpv : labelPairing p.binary v.binary=0) (hqv : labelPairing q.binary v.binary=0) :
    ∃ word : List (CliffordGate W), pauliAfter word p=inputZ c ∧
      pauliAfter word q=inputX c ∧ pauliAfter word u=inputZ d ∧ pauliAfter word v=inputZ e := by
  obtain ⟨a,hap,haq,hau⟩ := signed_decorated_to_zxz c d hcd p q u hp hq hu hpq hnu hpu hqu
  let v' := pauliAfter a v
  have hpn : wordBinary a p.binary=(inputZ c).binary := by rw [wordBinary_actual,hap]
  have hqn : wordBinary a q.binary=(inputX c).binary := by rw [wordBinary_actual,haq]
  have hun : wordBinary a u.binary=(inputZ d).binary := by rw [wordBinary_actual,hau]
  have hvn : v'.binary≠0 := by
    intro he
    apply hnv
    apply (wordBinary a).injective
    rw [map_zero,wordBinary_actual]
    exact he
  have hune : (inputZ d).binary≠v'.binary := by
    intro he
    apply hne
    apply (wordBinary a).injective
    rw [hun,wordBinary_actual]
    exact he
  have huv' : labelPairing (inputZ d).binary v'.binary=0 := by
    have h := (wordBinary_pairing a u.binary v.binary).trans huv
    rwa [hun,wordBinary_actual] at h
  have hx : v'.x c=false := by
    have h := (wordBinary_pairing a p.binary v.binary).trans hpv
    rw [hpn,wordBinary_actual] at h
    have hc : (inputZ c).binary=zLabel c := by simpa [inputAxis] using inputAxis_binary (true,c)
    rw [hc,pairing_symm,pairing_z_right] at h
    exact (bitValue_zero _).mp h
  have hz : v'.z c=false := by
    have h := (wordBinary_pairing a q.binary v.binary).trans hqv
    rw [hqn,wordBinary_actual] at h
    have hc : (inputX c).binary=xLabel c := by simpa [inputAxis] using inputAxis_binary (false,c)
    rw [hc,pairing_symm,pairing_x_right] at h
    exact (bitValue_zero _).mp h
  have hdz : (inputZ d).binary≠0 := by
    intro h
    have he := congrArg (fun x : BinaryLabel W=>x.2 d) h
    simpa [inputZ,Pauli.binary,bitValue] using he
  obtain ⟨b,hbz,hbx,hbu,hbv⟩ := signed_complement_pair_to_zz c d e hcd hce hde (inputZ d) v'
    (by simpa [inputAxis] using inputAxis_hermitian (true,d)) (pauliAfter_hermitian a v hv)
    hdz hvn hune huv' (by simp [inputZ]) (by simp [inputZ,hcd]) hx hz
  exact ⟨a++b,by rw [pauliAfter_append,hap,hbz],by rw [pauliAfter_append,haq,hbx],
    by rw [pauliAfter_append,hau,hbu],by rw [pauliAfter_append]; exact hbv⟩

private theorem image_pairing (C : PhysicalNormalizerChannel W) (u v : BinaryLabel W) :
    labelPairing (labelImage C u) (labelImage C v)=labelPairing u v :=
  wordBinary_pairing (channelWord C) u v

private theorem image_nonzero (C : PhysicalNormalizerChannel W) (u : BinaryLabel W) :
    labelImage C u≠0 ↔ u≠0 := by
  constructor
  · intro h hz; exact h (by rw [hz,map_zero])
  · intro h hz; exact h ((labelImage C).injective (by simpa only [map_zero] using hz))

private theorem image_distinct (C : PhysicalNormalizerChannel W) (u v : BinaryLabel W) :
    labelImage C u≠labelImage C v ↔ u≠v := not_congr (labelImage C).injective.eq_iff

private theorem radical_pair_image (C : PhysicalNormalizerChannel W) (p : AntiPair W)
    (uv : BinaryLabel W × BinaryLabel W) :
    RadicalPairProperty p uv ↔ RadicalPairProperty (antiAction C p)
      (labelImage C uv.1,labelImage C uv.2) := by
  simp only [RadicalPairProperty,antiAction,image_nonzero,image_distinct,image_pairing]

def radicalTwoTransport (C : PhysicalNormalizerChannel W) (p : AntiPair W) :
    PairRadicalTwo p ≃ PairRadicalTwo (antiAction C p) :=
  (Equiv.prodCongr (labelImage C).toEquiv (labelImage C).toEquiv).subtypeEquiv
    (radical_pair_image C p)

/-- The actual canonical restriction preserves the symplectic form. The
deleted head contributes zero to BOTH finite sums, rather than a new form. -/
theorem radical_rest_pairing (c : W) (u v : PairRadical (canonicalAntiPair c)) :
    labelPairing ((radicalRestEquiv c) u).val ((radicalRestEquiv c) v).val =
      labelPairing u.val v.val := by
  have hx : u.val.1 c=0 := by
    have h := u.property.2.1
    change labelPairing (zLabel c) u.val=0 at h
    rwa [pairing_symm,pairing_z_right] at h
  have hz : u.val.2 c=0 := by
    have h := u.property.2.2
    change labelPairing (xLabel c) u.val=0 at h
    rwa [pairing_symm,pairing_x_right] at h
  have hs (f : W→ZMod 2) : (∑ w : W,f w)=f c+∑ w : {w : W // w≠c},f w.val := by
    have h := Equiv.sum_comp (Equiv.optionSubtypeNe c) f
    rw [Fintype.sum_option] at h
    simpa using h.symm
  change labelPairing (fun w : {w : W // w≠c}=>u.val.1 w.val,fun w=>u.val.2 w.val)
    (fun w=>v.val.1 w.val,fun w=>v.val.2 w.val)=labelPairing u.val v.val
  simp only [labelPairing_apply,dotProduct]
  rw [hs,hs]
  simp only [hx,hz,zero_mul,zero_add]

private def radicalTwoAsPairs (p : AntiPair W) : PairRadicalTwo p ≃
    {uv : PairRadical p × PairRadical p // uv.1≠uv.2 ∧ labelPairing uv.1.val uv.2.val=0} where
  toFun uv := ⟨(⟨uv.val.1,uv.property.1,uv.property.2.2.2.2.1⟩,
    ⟨uv.val.2,uv.property.2.1,uv.property.2.2.2.2.2⟩),
    (fun h=>uv.property.2.2.1 (congrArg Subtype.val h)),uv.property.2.2.2.1⟩
  invFun uv := ⟨(uv.val.1.val,uv.val.2.val),
    uv.val.1.property.1,uv.val.2.property.1,
    (fun h=>uv.property.1 (Subtype.ext h)),uv.property.2,
    uv.val.1.property.2,uv.val.2.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def nonzeroPairsEquiv {A : Type*} [Fintype A] [DecidableEq A] :
    {uv : NonzeroLabel A × NonzeroLabel A // uv.1≠uv.2 ∧ labelPairing uv.1.val uv.2.val=0} ≃
      CommutingPair A where
  toFun uv := ⟨(uv.val.1.val,uv.val.2.val),uv.val.1.property,uv.val.2.property,
    (fun h=>uv.property.1 (Subtype.ext h)),uv.property.2⟩
  invFun uv := ⟨(⟨uv.val.1,uv.property.1⟩,⟨uv.val.2,uv.property.2.1⟩),
    (fun h=>uv.property.2.2.1 (congrArg Subtype.val h)),uv.property.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

def radicalTwoRestEquiv (c : W) :
    PairRadicalTwo (canonicalAntiPair c) ≃ CommutingPair {w : W // w≠c} := by
  let E := radicalRestEquiv c
  have hp (uv : PairRadical (canonicalAntiPair c) × PairRadical (canonicalAntiPair c)) :
      (uv.1≠uv.2 ∧ labelPairing uv.1.val uv.2.val=0) ↔
        (E uv.1≠E uv.2 ∧ labelPairing (E uv.1).val (E uv.2).val=0) := by
    rw [radical_rest_pairing]
    exact and_congr (not_congr E.injective.eq_iff).symm Iff.rfl
  exact (radicalTwoAsPairs _).trans
    (((Equiv.prodCongr E E).subtypeEquiv hp).trans nonzeroPairsEquiv)

theorem pair_radical_two_card (c : W) (p : AntiPair W) :
    Fintype.card (PairRadicalTwo p)=(4^Fintype.card W/4-1)*(4^Fintype.card W/8-2) := by
  obtain ⟨A,hA⟩ := actual_anti_action_transitive c p (canonicalAntiPair c)
  have he := Fintype.card_congr ((radicalTwoTransport A p).trans
    (Equiv.cast (congrArg (fun q : AntiPair W=>PairRadicalTwo q) hA)))
  rw [he,Fintype.card_congr (radicalTwoRestEquiv c),commuting_pair_card]
  have hn : Fintype.card W=Fintype.card {w : W // w≠c}+1 := by
    have h := Fintype.card_congr (Equiv.optionSubtypeNe c)
    simpa only [Fintype.card_option] using h.symm
  have hpow : 4^Fintype.card W/4=4^Fintype.card {w : W // w≠c} := by
    rw [hn,pow_succ,Nat.mul_div_cancel] <;> norm_num
  rw [←hpow,Nat.div_div_eq_div_mul] <;> norm_num

private def decoratedTwoSigmaEquiv : DecoratedAntiPairTwo W ≃ Σ p : AntiPair W,PairRadicalTwo p where
  toFun p := ⟨p.val.1,⟨p.val.2,p.property⟩⟩
  invFun p := ⟨(p.1,p.2.val),p.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The formula also returns zero when the complement cannot contain two
independent commuting rows. No law on such an empty carrier is introduced. -/
theorem decorated_anti_two_card (c : W) : Fintype.card (DecoratedAntiPairTwo W)=
    ((4^Fintype.card W-1)*(4^Fintype.card W/2))*
      ((4^Fintype.card W/4-1)*(4^Fintype.card W/8-2)) := by
  rw [Fintype.card_congr decoratedTwoSigmaEquiv,Fintype.card_sigma]
  simp_rw [pair_radical_two_card c]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,anti_pair_card] <;> norm_cast

def decoratedAntiTwoAction (C : PhysicalNormalizerChannel W) (p : DecoratedAntiPairTwo W) :
    DecoratedAntiPairTwo W :=
  ⟨(antiAction C p.val.1,(labelImage C p.val.2.1,labelImage C p.val.2.2)),
    (radical_pair_image C p.val.1 p.val.2).mp p.property⟩

theorem decoratedAntiTwoAction_mul (A B : PhysicalNormalizerChannel W) (p : DecoratedAntiPairTwo W) :
    decoratedAntiTwoAction (channelMul A B) p=decoratedAntiTwoAction A (decoratedAntiTwoAction B p) := by
  apply Subtype.ext
  exact Prod.ext (antiAction_mul A B p.val.1)
    (Prod.ext (labelImage_mul A B p.val.2.1) (labelImage_mul A B p.val.2.2))

theorem decoratedAntiTwoAction_injective (A : PhysicalNormalizerChannel W) :
    Function.Injective (decoratedAntiTwoAction A) := by
  intro p q h
  apply Subtype.ext
  have hh := congrArg Subtype.val h
  apply Prod.ext
  · exact antiAction_injective A (congrArg Prod.fst hh)
  · apply Prod.ext
    · exact (labelImage A).injective (congrArg (fun t=>t.2.1) hh)
    · exact (labelImage A).injective (congrArg (fun t=>t.2.2) hh)

theorem actual_decorated_anti_two_transitive (c d e : W) (hcd : c≠d) (hce : c≠e) (hde : d≠e)
    (p q : DecoratedAntiPairTwo W) :
    ∃ A : PhysicalNormalizerChannel W,decoratedAntiTwoAction A p=q := by
  have normalize (r : DecoratedAntiPairTwo W) :
      ∃ a : List (CliffordGate W),
        pauliAfter a (hermitianLabel r.val.1.val.1)=inputZ c ∧
        pauliAfter a (hermitianLabel r.val.1.val.2)=inputX c ∧
        pauliAfter a (hermitianLabel r.val.2.1)=inputZ d ∧
        pauliAfter a (hermitianLabel r.val.2.2)=inputZ e := by
    rcases r.property with ⟨hu,hv,hne,hcomm,⟨hup,huq⟩,⟨hvp,hvq⟩⟩
    apply signed_decorated_two_to_zxzz c d e hcd hce hde
      (hermitianLabel r.val.1.val.1) (hermitianLabel r.val.1.val.2)
      (hermitianLabel r.val.2.1) (hermitianLabel r.val.2.2)
      (hermitianLabel_hermitian _) (hermitianLabel_hermitian _)
      (hermitianLabel_hermitian _) (hermitianLabel_hermitian _)
    · simpa only [hermitianLabel_binary] using r.val.1.property
    · simpa only [hermitianLabel_binary] using hu
    · simpa only [hermitianLabel_binary] using hv
    · simpa only [hermitianLabel_binary] using hne
    · simpa only [hermitianLabel_binary] using hcomm
    · simpa only [hermitianLabel_binary] using hup
    · simpa only [hermitianLabel_binary] using huq
    · simpa only [hermitianLabel_binary] using hvp
    · simpa only [hermitianLabel_binary] using hvq
  obtain ⟨a,hap,haq,hau,hav⟩ := normalize p
  obtain ⟨b,hbp,hbq,hbu,hbv⟩ := normalize q
  let word := a++inverseWord b
  have hp : pauliAfter word (hermitianLabel p.val.1.val.1)=hermitianLabel q.val.1.val.1 := by
    rw [pauliAfter_append,hap,←hbp]
    exact inverseWord_return b _
  have hq : pauliAfter word (hermitianLabel p.val.1.val.2)=hermitianLabel q.val.1.val.2 := by
    rw [pauliAfter_append,haq,←hbq]
    exact inverseWord_return b _
  have hu : pauliAfter word (hermitianLabel p.val.2.1)=hermitianLabel q.val.2.1 := by
    rw [pauliAfter_append,hau,←hbu]
    exact inverseWord_return b _
  have hv : pauliAfter word (hermitianLabel p.val.2.2)=hermitianLabel q.val.2.2 := by
    rw [pauliAfter_append,hav,←hbv]
    exact inverseWord_return b _
  refine ⟨normalizerChannel (cliffordCircuitMatrix word) (cliffordCircuit_isClifford _),?_⟩
  apply Subtype.ext
  apply Prod.ext
  · apply Subtype.ext
    apply Prod.ext
    · change labelImage _ p.val.1.val.1=q.val.1.val.1
      rw [labelImage_word,←hermitianLabel_binary p.val.1.val.1,wordBinary_actual,hp,hermitianLabel_binary]
    · change labelImage _ p.val.1.val.2=q.val.1.val.2
      rw [labelImage_word,←hermitianLabel_binary p.val.1.val.2,wordBinary_actual,hq,hermitianLabel_binary]
  · apply Prod.ext
    · change labelImage _ p.val.2.1=q.val.2.1
      rw [labelImage_word,←hermitianLabel_binary p.val.2.1,wordBinary_actual,hu,hermitianLabel_binary]
    · change labelImage _ p.val.2.2=q.val.2.2
      rw [labelImage_word,←hermitianLabel_binary p.val.2.2,wordBinary_actual,hv,hermitianLabel_binary]

def decoratedAntiTwoLaw (p : DecoratedAntiPairTwo W) : FiniteLaw (DecoratedAntiPairTwo W) :=
  uniformChannelLaw.push (fun C=>decoratedAntiTwoAction C p)

theorem decoratedAntiTwoLaw_mass_equal (c d e : W) (hcd : c≠d) (hce : c≠e) (hde : d≠e)
    (p q r : DecoratedAntiPairTwo W) : (decoratedAntiTwoLaw p).mass q=(decoratedAntiTwoLaw p).mass r := by
  obtain ⟨A,hA⟩ := actual_decorated_anti_two_transitive c d e hcd hce hde q r
  have hc (C : PhysicalNormalizerChannel W) :
      decoratedAntiTwoAction (channelMul A C) p=r ↔ decoratedAntiTwoAction C p=q := by
    rw [decoratedAntiTwoAction_mul,←hA]
    exact (decoratedAntiTwoAction_injective A).eq_iff
  change (∑ C : PhysicalNormalizerChannel W,if decoratedAntiTwoAction C p=q then _ else 0)=
    ∑ C : PhysicalNormalizerChannel W,if decoratedAntiTwoAction C p=r then _ else 0
  simp_rw [uniformChannel_mass]
  calc
    _=(∑ C : PhysicalNormalizerChannel W,if decoratedAntiTwoAction (channelMul A C) p=r then
      (Fintype.card (PhysicalNormalizerChannel W) : ℝ)⁻¹ else 0) := by simp_rw [hc]
    _=_ := Equiv.sum_comp (channelLeftEquiv A) (fun C : PhysicalNormalizerChannel W=>
      if decoratedAntiTwoAction C p=r then (Fintype.card (PhysicalNormalizerChannel W) : ℝ)⁻¹ else 0)

theorem decoratedAntiTwoLaw_mass (c d e : W) (hcd : c≠d) (hce : c≠e) (hde : d≠e)
    (p q : DecoratedAntiPairTwo W) :
    (decoratedAntiTwoLaw p).mass q=(Fintype.card (DecoratedAntiPairTwo W) : ℝ)⁻¹ := by
  letI : Nonempty (DecoratedAntiPairTwo W) := ⟨p⟩
  have h := (decoratedAntiTwoLaw p).total
  have he (r : DecoratedAntiPairTwo W) : (decoratedAntiTwoLaw p).mass r=(decoratedAntiTwoLaw p).mass q :=
    decoratedAntiTwoLaw_mass_equal c d e hcd hce hde p r q
  simp_rw [he] at h
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at h
  have hn : (Fintype.card (DecoratedAntiPairTwo W) : ℝ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  rw [←one_div]
  apply (eq_div_iff hn).mpr
  simpa only [mul_comm] using h

theorem decoratedAntiTwoLaw_mass_explicit (c d e : W) (hcd : c≠d) (hce : c≠e) (hde : d≠e)
    (p q : DecoratedAntiPairTwo W) :
    (decoratedAntiTwoLaw p).mass q=
      ((((4^Fintype.card W-1)*(4^Fintype.card W/2))*
        ((4^Fintype.card W/4-1)*(4^Fintype.card W/8-2)) : ℕ) : ℝ)⁻¹ := by
  rw [decoratedAntiTwoLaw_mass c d e hcd hce hde,decorated_anti_two_card c]

end SixBirdsBH.Limits.OptimizedBudget

