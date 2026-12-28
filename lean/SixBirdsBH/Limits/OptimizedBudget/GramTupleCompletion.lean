import SixBirdsBH.Limits.OptimizedBudget.GramTuple
import SixBirdsBH.Limits.OptimizedBudget.GramTupleCard
import SixBirdsBH.Evaporation.FrameSynthesis.Inverse

/-! Constructive partial-frame realization on the ORIGINAL physical wires.
Hyperbolic pairs are normalized by head reduction and literal trim/lift
recursion. Isotropic rows acquire duals by the earned pairing-map surjection
and an explicit triangular Gram correction. No completion/transitivity field
or desired probability is supplied. -/
noncomputable section
open scoped BigOperators Matrix CharTwo
namespace SixBirdsBH.Limits.OptimizedBudget
attribute [local instance] Classical.propDecidable
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Decoding.PartialCut
open SixBirdsBH.Evaporation.NormalizerFrames SixBirdsBH.Evaporation.FrameSynthesis
open SixBirdsBH.Evaporation.GeneratorFaithfulness
open SixBirdsBH.Evaporation.UniformNormalizerChannels SixBirdsBH.Evaporation.FinalChannelSource
open SixBirdsBH.Limits.EarlyClassical
universe u
variable {W : Type u} [Fintype W] [DecidableEq W]

private theorem trim_partial_hermitian {A : Type u} [Fintype A] [DecidableEq A]
    (p : Pauli (Option A)) (hx : p.x none=false) (hp : p.matrixᴴ=p.matrix) :
    (trim p).matrixᴴ=(trim p).matrix := by
  apply phase_parity_hermitian
  have h := hermitian_phase_parity p hp
  rw [overlap_trim p hx] at h
  exact h

/-- Arbitrarily many prescribed hyperbolic pairs, normalized by one literal
word. The embedding specifies actual distinct physical wires, not a decoder. -/
theorem signed_partial_hyperbolic_normalization (m : ℕ) (sites : Fin m ↪ W)
    (rows : Bool×Fin m→Pauli W) (hh : ∀i,(rows i).matrixᴴ=(rows i).matrix)
    (hg : ∀i j,labelPairing (rows i).binary (rows j).binary=axisGram i j) :
    ∃ word : List (CliffordGate W),∀i,
      pauliAfter word (rows i)=inputAxis (i.1,sites i.2) := by
  induction m generalizing W with
  | zero =>
    refine ⟨[],?_⟩
    intro i
    exact Fin.elim0 i.2
  | succ m ih =>
    let c : W := sites 0
    have hpq : labelPairing (rows (false,0)).binary (rows (true,0)).binary=1 := by
      simpa [axisGram] using hg (false,0) (true,0)
    obtain ⟨a,hax,haz⟩ := signed_pair_to_xz c (rows (false,0)) (rows (true,0))
      (hh _) (hh _) hpq
    have hhead (b : Bool) : pauliAfter a (rows (b,0))=inputAxis (b,c) := by
      cases b
      · simpa [inputAxis] using hax
      · simpa [inputAxis] using haz
    let A := {w : W // w≠c}
    let chart : Option A ≃ W := Equiv.optionSubtypeNe c
    let post (i : Bool×Fin m) := pauliAfter a (rows (i.1,i.2.succ))
    have hzero (i : Bool×Fin m) : (post i).x c=false ∧ (post i).z c=false := by
      apply commuting_head_bits c
      · have h := wordBinary_pairing a (rows (i.1,i.2.succ)).binary (rows (false,0)).binary
        rw [wordBinary_actual,wordBinary_actual,hax] at h
        exact h.trans (by simpa [axisGram] using hg (i.1,i.2.succ) (false,0))
      · have h := wordBinary_pairing a (rows (i.1,i.2.succ)).binary (rows (true,0)).binary
        rw [wordBinary_actual,wordBinary_actual,haz] at h
        exact h.trans (by simpa [axisGram] using hg (i.1,i.2.succ) (true,0))
    let rel (i : Bool×Fin m) := (post i).relabel chart.symm
    have hrel (i : Bool×Fin m) : (rel i).x none=false ∧ (rel i).z none=false := by
      simpa [rel,Pauli.relabel,chart] using hzero i
    let tailRows (i : Bool×Fin m) := trim (rel i)
    let tailSites : Fin m ↪ A :=
      ⟨fun i=>⟨sites i.succ,by
        intro h
        have he : i.succ=0 := sites.injective h
        exact Fin.succ_ne_zero i he⟩,
       fun i j h=>Fin.succ_injective _ (sites.injective (congrArg Subtype.val h))⟩
    have htH (i : Bool×Fin m) : (tailRows i).matrixᴴ=(tailRows i).matrix :=
      trim_partial_hermitian (rel i) (hrel i).1
        (relabel_hermitian chart.symm (post i) (pauliAfter_hermitian a _ (hh _)))
    have htG (i j : Bool×Fin m) :
        labelPairing (tailRows i).binary (tailRows j).binary=axisGram i j := by
      rw [pairing_trim (rel i) (rel j) (hrel i).1 (hrel i).2,pairing_relabel]
      change labelPairing (pauliAfter a _).binary (pauliAfter a _).binary=axisGram i j
      rw [←wordBinary_actual,←wordBinary_actual,wordBinary_pairing,hg]
      simp [axisGram]
    obtain ⟨v,hv⟩ := ih tailSites tailRows htH htG
    let b := (liftRest v).map (CliffordGate.map chart.toEmbedding)
    have hbhead (axis : Bool) : pauliAfter b (inputAxis (axis,c))=inputAxis (axis,c) := by
      have h := word_relabel chart (liftRest v) (inputAxis (axis,none))
      rw [liftRest_fixes_head] at h
      have he : (inputAxis (axis,(none : Option A))).relabel chart=inputAxis (axis,c) := by
        simpa [chart] using relabel_inputAxis chart (axis,none)
      simpa only [b,he] using h
    have hbrest (i : Bool×Fin m) : pauliAfter b (post i)=inputAxis (i.1,sites i.2.succ) := by
      have hmove : pauliAfter (liftRest v) (rel i)=inputAxis (i.1,some (tailSites i.2)) := by
        rw [←extend_trim (rel i) (hrel i).1 (hrel i).2,liftRest_extend,hv]
        exact extend_inputAxis _
      have h := word_relabel chart (liftRest v) (rel i)
      rw [hmove] at h
      have hr : (rel i).relabel chart=post i := by
        simpa only [rel,Equiv.symm_symm] using relabel_symm_return chart.symm (post i)
      have he : (inputAxis (i.1,some (tailSites i.2))).relabel chart=
          inputAxis (i.1,sites i.2.succ) := by
        simpa [chart,tailSites] using relabel_inputAxis chart (i.1,some (tailSites i.2))
      simpa only [b,hr,he] using h
    refine ⟨a++b,?_⟩
    rintro ⟨axis,i⟩
    refine Fin.cases ?_ (fun j=>?_) i
    · rw [pauliAfter_append,hhead,hbhead]
    · rw [pauliAfter_append]
      exact hbrest (axis,j)

private theorem canonical_valid_frame : ValidSignedFrame (inputAxis (W:=W)) := by
  constructor
  · intro i
    exact hermitian_phase_parity _ (inputAxis_hermitian i)
  · intro i j
    rw [inputAxis_binary,inputAxis_binary,inputAxis_pairing]

/-- Full signed-frame completion is a CONCLUSION of actual normalization.
The original partial rows occupy precisely their declared physical slots. -/
theorem signed_partial_hyperbolic_completion (m : ℕ) (sites : Fin m ↪ W)
    (rows : Bool×Fin m→Pauli W) (hh : ∀i,(rows i).matrixᴴ=(rows i).matrix)
    (hg : ∀i j,labelPairing (rows i).binary (rows j).binary=axisGram i j) :
    ∃ full : FrameIndex W→Pauli W,ValidSignedFrame full ∧
      ∀i,full (i.1,sites i.2)=rows i := by
  obtain ⟨word,hw⟩ := signed_partial_hyperbolic_normalization m sites rows hh hg
  refine ⟨fun j=>pauliAfter (inverseWord word) (inputAxis j),
    transformed_frame_valid _ canonical_valid_frame _,?_⟩
  intro i
  change pauliAfter (inverseWord word) (inputAxis (i.1,sites i.2))=rows i
  rw [←hw i]
  exact inverseWord_return word (rows i)

private def triangularCoefficient {m : ℕ} (x : Fin m→BinaryLabel W) (i j : Fin m) : ZMod 2 :=
  if i < j then labelPairing (x i) (x j) else 0

/-- Dual partners are earned from independent rows. The triangular edit
preserves all dual pairings and kills every partner/partner Gram entry. -/
theorem isotropic_dual_partners {m : ℕ} (z : Fin m→BinaryLabel W)
    (hli : LinearIndependent (ZMod 2) z) (hzz : ∀i j,labelPairing (z i) (z j)=0) :
    ∃ x : Fin m→BinaryLabel W,
      (∀i j,labelPairing (x i) (z j)=if i=j then 1 else 0) ∧
      (∀i j,labelPairing (x i) (x j)=0) := by
  have hex (i : Fin m) : ∃ v : BinaryLabel W,
      ∀j,labelPairing (z j) v=if j=i then 1 else 0 := by
    obtain ⟨v,hv⟩ := pairingMap_surjective z hli (fun j=>if j=i then 1 else 0)
    refine ⟨v,?_⟩
    intro j
    exact congrFun hv j
  choose raw hraw using hex
  have hxz (i j : Fin m) : labelPairing (raw i) (z j)=if i=j then 1 else 0 := by
    rw [pairing_symm,hraw]
    simp only [eq_comm]
  have hzx (i j : Fin m) : labelPairing (z i) (raw j)=if i=j then 1 else 0 := hraw j i
  have sum_z (a : Fin m→ZMod 2) (k : Fin m) :
      labelPairing (∑j,a j • z j) (z k)=0 := by
    simp only [map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,smul_eq_mul]
    simp_rw [hzz]
    simp
  have sum_x (a : Fin m→ZMod 2) (k : Fin m) :
      labelPairing (∑j,a j • z j) (raw k)=a k := by
    simp only [map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,smul_eq_mul]
    simp_rw [hzx]
    simp only [mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  let x (i : Fin m) := raw i+∑j,triangularCoefficient raw i j • z j
  have xz (i j : Fin m) : labelPairing (x i) (z j)=if i=j then 1 else 0 := by
    change labelPairing (raw i+∑k,triangularCoefficient raw i k • z k) (z j)=_
    rw [map_add,LinearMap.add_apply,sum_z,hxz,add_zero]
  have xr (i j : Fin m) : labelPairing (x i) (raw j)=
      labelPairing (raw i) (raw j)+triangularCoefficient raw i j := by
    change labelPairing (raw i+∑k,triangularCoefficient raw i k • z k) (raw j)=_
    rw [map_add,LinearMap.add_apply,sum_x]
  have xs (i : Fin m) (a : Fin m→ZMod 2) : labelPairing (x i) (∑j,a j • z j)=a i := by
    simp only [map_sum,map_smul,smul_eq_mul]
    simp_rw [xz]
    simp only [mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,if_true]
  refine ⟨x,xz,?_⟩
  intro i j
  change labelPairing (x i) (raw j+∑k,triangularCoefficient raw j k • z k)=0
  rw [map_add,xr,xs]
  rcases lt_trichotomy i j with hij | rfl | hji
  · have hji : ¬ (j < i) := not_lt_of_ge hij.le
    simp only [triangularCoefficient,if_pos hij,if_neg hji,add_zero,CharTwo.add_self_eq_zero]
  · simp only [triangularCoefficient,lt_self_iff_false,if_false,pairing_self,add_zero]
  · have hij : ¬ (i < j) := not_lt_of_ge hji.le
    rw [triangularCoefficient,triangularCoefficient,if_neg hij,if_pos hji,pairing_symm (raw j) (raw i)]
    simp only [add_zero,CharTwo.add_self_eq_zero]

def isotropicGram (m : ℕ) : Fin m→Fin m→ZMod 2 := fun _ _=>0

def hyperbolicIndex (m : ℕ) : Fin (2*m) ≃ Bool×Fin m :=
  finProdFinEquiv.symm.trans (Equiv.prodCongr finTwoEquiv (Equiv.refl (Fin m)))

def hyperbolicGram (m : ℕ) (i j : Fin (2*m)) : ZMod 2 :=
  axisGram (hyperbolicIndex m i) (hyperbolicIndex m j)

private theorem isotropic_partial_rows (m : ℕ) (p : GramTuple W m (isotropicGram m)) :
    ∃ rows : Bool×Fin m→Pauli W,
      (∀i,(rows i).matrixᴴ=(rows i).matrix) ∧
      (∀i j,labelPairing (rows i).binary (rows j).binary=axisGram i j) ∧
      ∀i,rows (true,i)=hermitianLabel (p.val i) := by
  have hzz (i j : Fin m) : labelPairing (p.val i) (p.val j)=0 := p.property.2 i j
  obtain ⟨x,hxz,hxx⟩ := isotropic_dual_partners p.val p.property.1 hzz
  let rows (i : Bool×Fin m) := hermitianLabel (if i.1 then p.val i.2 else x i.2)
  refine ⟨rows,fun i=>hermitianLabel_hermitian _,?_,fun _=>rfl⟩
  rintro ⟨a,i⟩ ⟨b,j⟩
  cases a <;> cases b
  · simpa [rows,axisGram,hermitianLabel_binary] using hxx i j
  · simpa [rows,axisGram,hermitianLabel_binary] using hxz i j
  · have h := hxz j i
    rw [pairing_symm] at h
    have he : (if j=i then (1 : ZMod 2) else 0)=(if i=j then 1 else 0) := by
      by_cases hij : i=j
      · subst j; simp
      · simp [hij,Ne.symm hij]
    rw [he] at h
    simpa [rows,axisGram,hermitianLabel_binary] using h
  · simpa [rows,axisGram,hermitianLabel_binary] using hzz i j

theorem isotropic_tuple_normalization (m : ℕ) (sites : Fin m ↪ W)
    (p : GramTuple W m (isotropicGram m)) :
    ∃ word : List (CliffordGate W),∀i,
      pauliAfter word (hermitianLabel (p.val i))=inputZ (sites i) := by
  obtain ⟨rows,hh,hg,hz⟩ := isotropic_partial_rows m p
  obtain ⟨word,hw⟩ := signed_partial_hyperbolic_normalization m sites rows hh hg
  refine ⟨word,?_⟩
  intro i
  have h := hw (true,i)
  rw [hz] at h
  simpa only [inputAxis] using h

theorem isotropic_tuple_completion (m : ℕ) (sites : Fin m ↪ W)
    (p : GramTuple W m (isotropicGram m)) :
    ∃ full : FrameIndex W→Pauli W,ValidSignedFrame full ∧
      ∀i,full (true,sites i)=hermitianLabel (p.val i) := by
  obtain ⟨rows,hh,hg,hz⟩ := isotropic_partial_rows m p
  obtain ⟨full,hfull,he⟩ := signed_partial_hyperbolic_completion m sites rows hh hg
  exact ⟨full,hfull,fun i=>(he (true,i)).trans (hz i)⟩

theorem hyperbolic_tuple_normalization (m : ℕ) (sites : Fin m ↪ W)
    (p : GramTuple W (2*m) (hyperbolicGram m)) :
    ∃ word : List (CliffordGate W),∀i,
      pauliAfter word (hermitianLabel (p.val i))=
        inputAxis ((hyperbolicIndex m i).1,sites (hyperbolicIndex m i).2) := by
  let rows (i : Bool×Fin m) := hermitianLabel (p.val ((hyperbolicIndex m).symm i))
  have hg (i j : Bool×Fin m) : labelPairing (rows i).binary (rows j).binary=axisGram i j := by
    rw [hermitianLabel_binary,hermitianLabel_binary,p.property.2]
    simp only [hyperbolicGram,Equiv.apply_symm_apply]
  obtain ⟨word,hw⟩ := signed_partial_hyperbolic_normalization m sites rows
    (fun i=>hermitianLabel_hermitian _) hg
  refine ⟨word,?_⟩
  intro i
  simpa only [rows,Equiv.symm_apply_apply] using hw (hyperbolicIndex m i)

theorem hyperbolic_tuple_completion (m : ℕ) (sites : Fin m ↪ W)
    (p : GramTuple W (2*m) (hyperbolicGram m)) :
    ∃ full : FrameIndex W→Pauli W,ValidSignedFrame full ∧
      ∀i,full ((hyperbolicIndex m i).1,sites (hyperbolicIndex m i).2)=hermitianLabel (p.val i) := by
  let rows (i : Bool×Fin m) := hermitianLabel (p.val ((hyperbolicIndex m).symm i))
  have hg (i j : Bool×Fin m) : labelPairing (rows i).binary (rows j).binary=axisGram i j := by
    rw [hermitianLabel_binary,hermitianLabel_binary,p.property.2]
    simp only [hyperbolicGram,Equiv.apply_symm_apply]
  obtain ⟨full,hfull,he⟩ := signed_partial_hyperbolic_completion m sites rows
    (fun i=>hermitianLabel_hermitian _) hg
  refine ⟨full,hfull,?_⟩
  intro i
  simpa only [rows,Equiv.symm_apply_apply] using he (hyperbolicIndex m i)

/-- Both tuples are moved by ONE literal same-wire channel, not independent
row actions. No transitivity or completion record is assumed. -/
theorem actual_isotropic_tuple_transitive (m : ℕ) (sites : Fin m ↪ W)
    (p q : GramTuple W m (isotropicGram m)) :
    ∃ C : PhysicalNormalizerChannel W,gramTupleAction C p=q := by
  obtain ⟨a,ha⟩ := isotropic_tuple_normalization m sites p
  obtain ⟨b,hb⟩ := isotropic_tuple_normalization m sites q
  let word := a++inverseWord b
  have he (i : Fin m) : pauliAfter word (hermitianLabel (p.val i))=hermitianLabel (q.val i) := by
    rw [pauliAfter_append,ha,←hb i]
    exact inverseWord_return b _
  refine ⟨normalizerChannel (cliffordCircuitMatrix word) (cliffordCircuit_isClifford _),?_⟩
  apply Subtype.ext
  funext i
  change labelImage _ (p.val i)=q.val i
  rw [labelImage_word,←hermitianLabel_binary (p.val i),wordBinary_actual,he,hermitianLabel_binary]

theorem actual_hyperbolic_tuple_transitive (m : ℕ) (sites : Fin m ↪ W)
    (p q : GramTuple W (2*m) (hyperbolicGram m)) :
    ∃ C : PhysicalNormalizerChannel W,gramTupleAction C p=q := by
  obtain ⟨a,ha⟩ := hyperbolic_tuple_normalization m sites p
  obtain ⟨b,hb⟩ := hyperbolic_tuple_normalization m sites q
  let word := a++inverseWord b
  have he (i : Fin (2*m)) :
      pauliAfter word (hermitianLabel (p.val i))=hermitianLabel (q.val i) := by
    rw [pauliAfter_append,ha,←hb i]
    exact inverseWord_return b _
  refine ⟨normalizerChannel (cliffordCircuitMatrix word) (cliffordCircuit_isClifford _),?_⟩
  apply Subtype.ext
  funext i
  change labelImage _ (p.val i)=q.val i
  rw [labelImage_word,←hermitianLabel_binary (p.val i),wordBinary_actual,he,hermitianLabel_binary]

theorem isotropic_tuple_law_mass_equal (m : ℕ) (sites : Fin m ↪ W)
    (p q r : GramTuple W m (isotropicGram m)) :
    (gramTupleLaw p).mass q=(gramTupleLaw p).mass r := by
  obtain ⟨A,hA⟩ := actual_isotropic_tuple_transitive m sites q r
  have hc (C : PhysicalNormalizerChannel W) :
      gramTupleAction (channelMul A C) p=r ↔ gramTupleAction C p=q := by
    rw [gramTupleAction_mul,←hA]
    exact (gramTupleAction_injective A).eq_iff
  change (∑ C : PhysicalNormalizerChannel W,if gramTupleAction C p=q then _ else 0)=
    ∑ C : PhysicalNormalizerChannel W,if gramTupleAction C p=r then _ else 0
  simp_rw [uniformChannel_mass]
  calc
    _=(∑ C : PhysicalNormalizerChannel W,if gramTupleAction (channelMul A C) p=r then
      (Fintype.card (PhysicalNormalizerChannel W) : ℝ)⁻¹ else 0) := by simp_rw [hc]
    _=_ := Equiv.sum_comp (channelLeftEquiv A) (fun C : PhysicalNormalizerChannel W=>
      if gramTupleAction C p=r then (Fintype.card (PhysicalNormalizerChannel W) : ℝ)⁻¹ else 0)

theorem hyperbolic_tuple_law_mass_equal (m : ℕ) (sites : Fin m ↪ W)
    (p q r : GramTuple W (2*m) (hyperbolicGram m)) :
    (gramTupleLaw p).mass q=(gramTupleLaw p).mass r := by
  obtain ⟨A,hA⟩ := actual_hyperbolic_tuple_transitive m sites q r
  have hc (C : PhysicalNormalizerChannel W) :
      gramTupleAction (channelMul A C) p=r ↔ gramTupleAction C p=q := by
    rw [gramTupleAction_mul,←hA]
    exact (gramTupleAction_injective A).eq_iff
  change (∑ C : PhysicalNormalizerChannel W,if gramTupleAction C p=q then _ else 0)=
    ∑ C : PhysicalNormalizerChannel W,if gramTupleAction C p=r then _ else 0
  simp_rw [uniformChannel_mass]
  calc
    _=(∑ C : PhysicalNormalizerChannel W,if gramTupleAction (channelMul A C) p=r then
      (Fintype.card (PhysicalNormalizerChannel W) : ℝ)⁻¹ else 0) := by simp_rw [hc]
    _=_ := Equiv.sum_comp (channelLeftEquiv A) (fun C : PhysicalNormalizerChannel W=>
      if gramTupleAction C p=r then (Fintype.card (PhysicalNormalizerChannel W) : ℝ)⁻¹ else 0)

theorem isotropic_tuple_law_mass (m : ℕ) (sites : Fin m ↪ W)
    (p q : GramTuple W m (isotropicGram m)) :
    (gramTupleLaw p).mass q=(Fintype.card (GramTuple W m (isotropicGram m)) : ℝ)⁻¹ := by
  letI : Nonempty (GramTuple W m (isotropicGram m)) := ⟨p⟩
  have ht := (gramTupleLaw p).total
  have he (r : GramTuple W m (isotropicGram m)) : (gramTupleLaw p).mass r=(gramTupleLaw p).mass q :=
    isotropic_tuple_law_mass_equal m sites p r q
  simp_rw [he] at ht
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at ht
  have hn : (Fintype.card (GramTuple W m (isotropicGram m)) : ℝ)≠0 :=
    by exact_mod_cast Fintype.card_ne_zero
  rw [←one_div]
  apply (eq_div_iff hn).mpr
  simpa only [mul_comm] using ht

theorem hyperbolic_tuple_law_mass (m : ℕ) (sites : Fin m ↪ W)
    (p q : GramTuple W (2*m) (hyperbolicGram m)) :
    (gramTupleLaw p).mass q=(Fintype.card (GramTuple W (2*m) (hyperbolicGram m)) : ℝ)⁻¹ := by
  letI : Nonempty (GramTuple W (2*m) (hyperbolicGram m)) := ⟨p⟩
  have ht := (gramTupleLaw p).total
  have he (r : GramTuple W (2*m) (hyperbolicGram m)) : (gramTupleLaw p).mass r=(gramTupleLaw p).mass q :=
    hyperbolic_tuple_law_mass_equal m sites p r q
  simp_rw [he] at ht
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at ht
  have hn : (Fintype.card (GramTuple W (2*m) (hyperbolicGram m)) : ℝ)≠0 :=
    by exact_mod_cast Fintype.card_ne_zero
  rw [←one_div]
  apply (eq_div_iff hn).mpr
  simpa only [mul_comm] using ht

/-- Explicit empty-diary endpoint; no physical wire or positive size needed. -/
theorem gram_zero_tuple_action {G : Fin 0→Fin 0→ZMod 2}
    (C : PhysicalNormalizerChannel W) (p : GramTuple W 0 G) : gramTupleAction C p=p := by
  apply Subtype.ext
  funext i
  exact Fin.elim0 i

end SixBirdsBH.Limits.OptimizedBudget


