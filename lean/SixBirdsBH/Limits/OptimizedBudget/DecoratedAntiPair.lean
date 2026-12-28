import SixBirdsBH.Limits.OptimizedBudget.AntiPair
import SixBirdsBH.Evaporation.FrameSynthesis.Relabel

/-! ACTUAL three-row decorated anticommuting orbit. A literal complement
word fixes BOTH canonical pair rows while moving the radical row. Uniform
mass is a push of the actual physical-channel law, never an orbit premise. -/
noncomputable section
open scoped BigOperators Matrix CharTwo
namespace SixBirdsBH.Limits.OptimizedBudget
attribute [local instance] Classical.propDecidable
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Decoding.PartialCut
open SixBirdsBH.Evaporation.NormalizerFrames SixBirdsBH.Evaporation.FrameSynthesis
open SixBirdsBH.Evaporation.GeneratorFaithfulness
open SixBirdsBH.Evaporation.UniformNormalizerChannels SixBirdsBH.Evaporation.FinalChannelSource
open SixBirdsBH.Limits.EarlyClassical SixBirdsBH.Limits.RecoveryFailure
open SixBirdsBH.Limits.UniformPurity
variable {W : Type*} [Fintype W] [DecidableEq W]

def PairRadical (p : AntiPair W) :=
  {u : BinaryLabel W // u≠0 ∧ labelPairing p.val.1 u=0 ∧ labelPairing p.val.2 u=0}

instance (p : AntiPair W) : Fintype (PairRadical p) := by unfold PairRadical; infer_instance

def DecoratedAntiPair (W : Type*) [Fintype W] :=
  {pu : AntiPair W × BinaryLabel W //
    pu.2≠0 ∧ labelPairing pu.1.val.1 pu.2=0 ∧ labelPairing pu.1.val.2 pu.2=0}

instance : Fintype (DecoratedAntiPair W) := by unfold DecoratedAntiPair; infer_instance
instance : DecidableEq (DecoratedAntiPair W) := Classical.decEq _

private theorem trim_nonzero {A : Type*} [Fintype A] [DecidableEq A]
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

private theorem trim_hermitian {A : Type*} [Fintype A] [DecidableEq A]
    (p : Pauli (Option A)) (hx : p.x none=false) (hp : p.matrixᴴ=p.matrix) :
    (trim p).matrixᴴ=(trim p).matrix := by
  apply phase_parity_hermitian
  have h := hermitian_phase_parity p hp
  rw [overlap_trim p hx] at h
  exact h

/-- Literal SAME-W complement synthesis. Head coordinates are structural
support facts; there is no frame, orbit, channel or success field. -/
theorem signed_complement_transitive (c : W) (p q : Pauli W)
    (hp : p.matrixᴴ=p.matrix) (hq : q.matrixᴴ=q.matrix)
    (hnp : p.binary≠0) (hnq : q.binary≠0)
    (hpx : p.x c=false) (hpz : p.z c=false) (hqx : q.x c=false) (hqz : q.z c=false) :
    ∃ word : List (CliffordGate W), pauliAfter word (inputZ c)=inputZ c ∧
      pauliAfter word (inputX c)=inputX c ∧ pauliAfter word p=q := by
  let A := {w : W // w≠c}
  let e : Option A ≃ W := Equiv.optionSubtypeNe c
  let p' := p.relabel e.symm
  let q' := q.relabel e.symm
  have px : p'.x none=false := by simpa [p',Pauli.relabel,e] using hpx
  have pz : p'.z none=false := by simpa [p',Pauli.relabel,e] using hpz
  have qx : q'.x none=false := by simpa [q',Pauli.relabel,e] using hqx
  have qz : q'.z none=false := by simpa [q',Pauli.relabel,e] using hqz
  have pn := trim_nonzero p' px pz (relabel_binary_nonzero e.symm p hnp)
  have qn := trim_nonzero q' qx qz (relabel_binary_nonzero e.symm q hnq)
  have hA : Nonempty A := by
    by_contra hn
    apply pn
    apply Prod.ext <;> funext w <;> exact (hn ⟨w⟩).elim
  let a : A := Classical.choice hA
  obtain ⟨v,hv⟩ := signed_noncentral_transitive a (trim p') (trim q')
    (trim_hermitian p' px (relabel_hermitian e.symm p hp))
    (trim_hermitian q' qx (relabel_hermitian e.symm q hq)) pn qn
  have hmove : pauliAfter (liftRest v) p'=q' := by
    rw [←extend_trim p' px pz,liftRest_extend,hv,extend_trim q' qx qz]
  let word := (liftRest v).map (CliffordGate.map e.toEmbedding)
  have hhead (b : Bool) : pauliAfter word (inputAxis (b,c))=inputAxis (b,c) := by
    have h := word_relabel e (liftRest v) (inputAxis (b,none))
    rw [liftRest_fixes_head] at h
    have he : (inputAxis (b,(none : Option A))).relabel e=inputAxis (b,c) := by
      simpa [e] using relabel_inputAxis e (b,none)
    simpa only [word,he] using h
  refine ⟨word,?_,?_,?_⟩
  · simpa only [inputAxis] using hhead true
  · simpa only [inputAxis] using hhead false
  · have h := word_relabel e (liftRest v) p'
    rw [hmove] at h
    have hpr : p'.relabel e=p := by
      simpa only [p',Equiv.symm_symm] using relabel_symm_return e.symm p
    have hqr : q'.relabel e=q := by
      simpa only [q',Equiv.symm_symm] using relabel_symm_return e.symm q
    simpa only [word,hpr,hqr] using h

private theorem inputZ_nonzero (d : W) : (inputZ d).binary≠0 := by
  intro h
  have he := congrArg (fun v : BinaryLabel W=>v.2 d) h
  simpa [Pauli.binary,inputZ,bitValue] using he

/-- Normalize the anti pair first; orthogonality EARNS both missing head bits.
The remaining word is supported off that head and fixes its full signed axes. -/
theorem signed_decorated_to_zxz (c d : W) (hcd : c≠d) (p q u : Pauli W)
    (hp : p.matrixᴴ=p.matrix) (hq : q.matrixᴴ=q.matrix) (hu : u.matrixᴴ=u.matrix)
    (hpq : labelPairing p.binary q.binary=1) (hnu : u.binary≠0)
    (hpu : labelPairing p.binary u.binary=0) (hqu : labelPairing q.binary u.binary=0) :
    ∃ word : List (CliffordGate W), pauliAfter word p=inputZ c ∧
      pauliAfter word q=inputX c ∧ pauliAfter word u=inputZ d := by
  obtain ⟨a,hap,haq⟩ := signed_pair_to_zx c p q hp hq hpq
  let u' := pauliAfter a u
  have hp' : wordBinary a p.binary=(inputZ c).binary := by rw [wordBinary_actual,hap]
  have hq' : wordBinary a q.binary=(inputX c).binary := by rw [wordBinary_actual,haq]
  have hnu' : u'.binary≠0 := by
    intro he
    apply hnu
    apply (wordBinary a).injective
    rw [map_zero,wordBinary_actual]
    exact he
  have hx : u'.x c=false := by
    have he := (wordBinary_pairing a p.binary u.binary).trans hpu
    rw [hp',wordBinary_actual] at he
    have hz : (inputZ c).binary=zLabel c := by simpa [inputAxis] using inputAxis_binary (true,c)
    rw [hz,pairing_symm,pairing_z_right] at he
    exact (bitValue_zero _).mp he
  have hz : u'.z c=false := by
    have he := (wordBinary_pairing a q.binary u.binary).trans hqu
    rw [hq',wordBinary_actual] at he
    have hx : (inputX c).binary=xLabel c := by simpa [inputAxis] using inputAxis_binary (false,c)
    rw [hx,pairing_symm,pairing_x_right] at he
    exact (bitValue_zero _).mp he
  obtain ⟨b,hbz,hbx,hbu⟩ := signed_complement_transitive c u' (inputZ d)
    (pauliAfter_hermitian a u hu) (by simpa [inputAxis] using inputAxis_hermitian (true,d))
    hnu' (inputZ_nonzero d) hx hz (by simp [inputZ]) (by simp [inputZ,hcd])
  exact ⟨a++b,by rw [pauliAfter_append,hap,hbz],by rw [pauliAfter_append,haq,hbx],
    by rw [pauliAfter_append]; exact hbu⟩

def decoratedAntiAction (C : PhysicalNormalizerChannel W) (p : DecoratedAntiPair W) :
    DecoratedAntiPair W :=
  ⟨(antiAction C p.val.1,labelImage C p.val.2),by
    refine ⟨?_,?_,?_⟩
    · intro h
      exact p.property.1 ((labelImage C).injective (by simpa only [map_zero] using h))
    · exact (wordBinary_pairing (channelWord C) _ _).trans p.property.2.1
    · exact (wordBinary_pairing (channelWord C) _ _).trans p.property.2.2⟩

theorem decoratedAntiAction_mul (A B : PhysicalNormalizerChannel W) (p : DecoratedAntiPair W) :
    decoratedAntiAction (channelMul A B) p=decoratedAntiAction A (decoratedAntiAction B p) := by
  apply Subtype.ext
  exact Prod.ext (antiAction_mul A B p.val.1) (labelImage_mul A B p.val.2)

theorem decoratedAntiAction_injective (A : PhysicalNormalizerChannel W) :
    Function.Injective (decoratedAntiAction A) := by
  intro p q h
  apply Subtype.ext
  have hh := congrArg Subtype.val h
  exact Prod.ext (antiAction_injective A (congrArg Prod.fst hh))
    ((labelImage A).injective (congrArg Prod.snd hh))

theorem actual_decorated_anti_transitive (c d : W) (hcd : c≠d) (p q : DecoratedAntiPair W) :
    ∃ A : PhysicalNormalizerChannel W,decoratedAntiAction A p=q := by
  let normalize (r : DecoratedAntiPair W) := signed_decorated_to_zxz c d hcd
    (hermitianLabel r.val.1.val.1) (hermitianLabel r.val.1.val.2) (hermitianLabel r.val.2)
    (hermitianLabel_hermitian _) (hermitianLabel_hermitian _) (hermitianLabel_hermitian _)
    (by simpa only [hermitianLabel_binary] using r.val.1.property)
    (by simpa only [hermitianLabel_binary] using r.property.1)
    (by simpa only [hermitianLabel_binary] using r.property.2.1)
    (by simpa only [hermitianLabel_binary] using r.property.2.2)
  obtain ⟨a,hap,haq,hau⟩ := normalize p
  obtain ⟨b,hbp,hbq,hbu⟩ := normalize q
  let word := a++inverseWord b
  have hp : pauliAfter word (hermitianLabel p.val.1.val.1)=hermitianLabel q.val.1.val.1 := by
    rw [pauliAfter_append,hap,←hbp]
    exact inverseWord_return b _
  have hq : pauliAfter word (hermitianLabel p.val.1.val.2)=hermitianLabel q.val.1.val.2 := by
    rw [pauliAfter_append,haq,←hbq]
    exact inverseWord_return b _
  have hu : pauliAfter word (hermitianLabel p.val.2)=hermitianLabel q.val.2 := by
    rw [pauliAfter_append,hau,←hbu]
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
  · change labelImage _ p.val.2=q.val.2
    rw [labelImage_word,←hermitianLabel_binary p.val.2,wordBinary_actual,hu,hermitianLabel_binary]

def canonicalAntiPair (c : W) : AntiPair W :=
  ⟨(zLabel c,xLabel c),by rw [pairing_symm,pairing_z_right]; simp [xLabel]⟩

def radicalTransport (C : PhysicalNormalizerChannel W) (p : AntiPair W) :
    PairRadical p ≃ PairRadical (antiAction C p) :=
  (labelImage C).toEquiv.subtypeEquiv (fun u => by
    change (u≠0 ∧ labelPairing p.val.1 u=0 ∧ labelPairing p.val.2 u=0) ↔
      (labelImage C u≠0 ∧ labelPairing (labelImage C p.val.1) (labelImage C u)=0 ∧
        labelPairing (labelImage C p.val.2) (labelImage C u)=0)
    have hn : labelImage C u≠0 ↔ u≠0 := by
      constructor
      · intro h hz; exact h (by rw [hz,map_zero])
      · intro h hz; exact h ((labelImage C).injective (by simpa only [map_zero] using hz))
    have hp := wordBinary_pairing (channelWord C) p.val.1 u
    have hq := wordBinary_pairing (channelWord C) p.val.2 u
    change labelPairing (labelImage C p.val.1) (labelImage C u)=_ at hp
    change labelPairing (labelImage C p.val.2) (labelImage C u)=_ at hq
    rw [hn,hp,hq])

private def restrictAt (c : W) (u : BinaryLabel W) : BinaryLabel {w : W // w≠c} :=
  (fun w=>u.1 w.val,fun w=>u.2 w.val)

private def extendAt (c : W) (u : BinaryLabel {w : W // w≠c}) : BinaryLabel W :=
  (fun w=>if h:w=c then 0 else u.1 ⟨w,h⟩,
   fun w=>if h:w=c then 0 else u.2 ⟨w,h⟩)

private theorem restrict_extend (c : W) (u : BinaryLabel {w : W // w≠c}) :
    restrictAt c (extendAt c u)=u := by
  apply Prod.ext <;> funext w <;> simp [restrictAt,extendAt,w.property]

private theorem extend_restrict (c : W) (u : BinaryLabel W) (hx : u.1 c=0) (hz : u.2 c=0) :
    extendAt c (restrictAt c u)=u := by
  apply Prod.ext <;> funext w <;> by_cases hw:w=c
  all_goals simp [restrictAt,extendAt,hw,hx,hz]

private theorem restrict_nonzero (c : W) (u : BinaryLabel W)
    (hn : u≠0) (hx : u.1 c=0) (hz : u.2 c=0) : restrictAt c u≠0 := by
  intro he
  apply hn
  rw [←extend_restrict c u hx hz,he]
  apply Prod.ext <;> funext w <;> simp [extendAt]

/-- Explicit canonical fiber equivalence. The deleted physical wire is the
one supporting the anti pair; zero is removed in the remaining label space. -/
def radicalRestEquiv (c : W) :
    PairRadical (canonicalAntiPair c) ≃ NonzeroLabel {w : W // w≠c} where
  toFun u := ⟨restrictAt c u.val,by
    have hx : u.val.1 c=0 := by
      have h := u.property.2.1
      change labelPairing (zLabel c) u.val=0 at h
      rwa [pairing_symm,pairing_z_right] at h
    have hz : u.val.2 c=0 := by
      have h := u.property.2.2
      change labelPairing (xLabel c) u.val=0 at h
      rwa [pairing_symm,pairing_x_right] at h
    exact restrict_nonzero c u.val u.property.1 hx hz⟩
  invFun u := ⟨extendAt c u.val,by
    refine ⟨?_,?_,?_⟩
    · intro he
      apply u.property
      have h := congrArg (restrictAt c) he
      rw [restrict_extend] at h
      simpa [restrictAt] using h
    · change labelPairing (zLabel c) (extendAt c u.val)=0
      rw [pairing_symm,pairing_z_right]
      simp [extendAt]
    · change labelPairing (xLabel c) (extendAt c u.val)=0
      rw [pairing_symm,pairing_x_right]
      simp [extendAt]⟩
  left_inv u := by
    apply Subtype.ext
    apply extend_restrict
    · have h := u.property.2.1
      change labelPairing (zLabel c) u.val=0 at h
      rwa [pairing_symm,pairing_z_right] at h
    · have h := u.property.2.2
      change labelPairing (xLabel c) u.val=0 at h
      rwa [pairing_symm,pairing_x_right] at h
  right_inv u := Subtype.ext (restrict_extend c u.val)

theorem pair_radical_card (c : W) (p : AntiPair W) :
    Fintype.card (PairRadical p)=4^Fintype.card W/4-1 := by
  obtain ⟨A,hA⟩ := actual_anti_action_transitive c p (canonicalAntiPair c)
  have he := Fintype.card_congr ((radicalTransport A p).trans
    (Equiv.cast (congrArg (fun q : AntiPair W=>PairRadical q) hA)))
  rw [he,Fintype.card_congr (radicalRestEquiv c),nonzero_label_card]
  have hn : Fintype.card W=Fintype.card {w : W // w≠c}+1 := by
    have h := Fintype.card_congr (Equiv.optionSubtypeNe c)
    simpa only [Fintype.card_option] using h.symm
  rw [hn,pow_succ,Nat.mul_div_cancel] <;> norm_num

private def decoratedSigmaEquiv : DecoratedAntiPair W ≃ Σ p : AntiPair W,PairRadical p where
  toFun p := ⟨p.val.1,⟨p.val.2,p.property⟩⟩
  invFun p := ⟨(p.1,p.2.val),p.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Exactly A*(q/4-1); no orbit on an empty radical is normalized. -/
theorem decorated_anti_card (c : W) :
    Fintype.card (DecoratedAntiPair W)=
      ((4^Fintype.card W-1)*(4^Fintype.card W/2))*(4^Fintype.card W/4-1) := by
  rw [Fintype.card_congr decoratedSigmaEquiv,Fintype.card_sigma]
  simp_rw [pair_radical_card c]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,anti_pair_card] <;> norm_cast

def decoratedAntiLaw (p : DecoratedAntiPair W) : FiniteLaw (DecoratedAntiPair W) :=
  uniformChannelLaw.push (fun C=>decoratedAntiAction C p)

theorem decoratedAntiLaw_mass_equal (c d : W) (hcd : c≠d) (p q r : DecoratedAntiPair W) :
    (decoratedAntiLaw p).mass q=(decoratedAntiLaw p).mass r := by
  obtain ⟨A,hA⟩ := actual_decorated_anti_transitive c d hcd q r
  have hc (C : PhysicalNormalizerChannel W) :
      decoratedAntiAction (channelMul A C) p=r ↔ decoratedAntiAction C p=q := by
    rw [decoratedAntiAction_mul,←hA]
    exact (decoratedAntiAction_injective A).eq_iff
  change (∑ C : PhysicalNormalizerChannel W,if decoratedAntiAction C p=q then _ else 0)=
    ∑ C : PhysicalNormalizerChannel W,if decoratedAntiAction C p=r then _ else 0
  simp_rw [uniformChannel_mass]
  calc
    _=(∑ C : PhysicalNormalizerChannel W,if decoratedAntiAction (channelMul A C) p=r then
      (Fintype.card (PhysicalNormalizerChannel W) : ℝ)⁻¹ else 0) := by simp_rw [hc]
    _=_ := Equiv.sum_comp (channelLeftEquiv A) (fun C : PhysicalNormalizerChannel W=>
      if decoratedAntiAction C p=r then (Fintype.card (PhysicalNormalizerChannel W) : ℝ)⁻¹ else 0)

theorem decoratedAntiLaw_mass (c d : W) (hcd : c≠d) (p q : DecoratedAntiPair W) :
    (decoratedAntiLaw p).mass q=(Fintype.card (DecoratedAntiPair W) : ℝ)⁻¹ := by
  letI : Nonempty (DecoratedAntiPair W) := ⟨p⟩
  have h := (decoratedAntiLaw p).total
  have he (r : DecoratedAntiPair W) : (decoratedAntiLaw p).mass r=(decoratedAntiLaw p).mass q :=
    decoratedAntiLaw_mass_equal c d hcd p r q
  simp_rw [he] at h
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at h
  have hn : (Fintype.card (DecoratedAntiPair W) : ℝ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  rw [←one_div]
  apply (eq_div_iff hn).mpr
  simpa only [mul_comm] using h

theorem decoratedAntiLaw_mass_explicit (c d : W) (hcd : c≠d) (p q : DecoratedAntiPair W) :
    (decoratedAntiLaw p).mass q=
      ((((4^Fintype.card W-1)*(4^Fintype.card W/2))*(4^Fintype.card W/4-1) : ℕ) : ℝ)⁻¹ := by
  rw [decoratedAntiLaw_mass c d hcd,decorated_anti_card c]

end SixBirdsBH.Limits.OptimizedBudget

