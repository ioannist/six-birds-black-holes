import SixBirdsBH.Limits.OptimizedBudget.GramTupleCompletion

/-! Actual mixed hyperbolic/radical tuple orbit. The first 2m rows use the
installed hyperbolicIndex; the last r rows are independent commuting radicals.
All duals are earned on the full independent tuple before triangular edits.
One signed partial-hyperbolic normalization then realizes every original row
on the same physical wires. No orbit/count/uniformity/completion field occurs. -/
noncomputable section
open scoped BigOperators Matrix CharTwo
namespace SixBirdsBH.Limits.OptimizedBudget
attribute [local instance] Classical.propDecidable
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Decoding.PartialCut
open SixBirdsBH.Evaporation.NormalizerFrames SixBirdsBH.Evaporation.FrameSynthesis
open SixBirdsBH.Evaporation.UniformNormalizerChannels SixBirdsBH.Evaporation.FinalChannelSource
open SixBirdsBH.Limits.EarlyClassical
universe u
variable {W : Type u} [Fintype W] [DecidableEq W]

def mixedGram (m r : ℕ) : Fin (2*m+r)→Fin (2*m+r)→ZMod 2 :=
  Fin.addCases (fun i=>Fin.addCases (hyperbolicGram m i) (fun _=>0)) (fun _ _=>0)

/-- Original-row positions in the completed m+r hyperbolic pairs. -/
def mixedSlot (m r : ℕ) : Fin (2*m+r)→Bool×Fin (m+r) :=
  Fin.addCases (fun i=>((hyperbolicIndex m i).1,(hyperbolicIndex m i).2.castAdd r))
    (fun a=>(true,Fin.natAdd m a))

theorem mixedGram_alternating (m r : ℕ) : AlternatingGram (mixedGram m r) := by
  constructor
  · intro i
    refine Fin.addCases (fun i=>?_) (fun a=>?_) i
    · simp [mixedGram,hyperbolicGram,axisGram]
    · simp [mixedGram]
  · intro i j
    refine Fin.addCases (fun i=>?_) (fun a=>?_) i
    · refine Fin.addCases (fun j=>?_) (fun b=>?_) j
      · simp [mixedGram,hyperbolicGram,axisGram,eq_comm,and_comm]
      · simp [mixedGram]
    · refine Fin.addCases (fun j=>?_) (fun b=>?_) j <;> simp [mixedGram]

private def baseRows {m r : ℕ} (p : GramTuple W (2*m+r) (mixedGram m r))
    (i : Fin (2*m)) : BinaryLabel W := p.val (i.castAdd r)

private def radicalRows {m r : ℕ} (p : GramTuple W (2*m+r) (mixedGram m r))
    (a : Fin r) : BinaryLabel W := p.val (Fin.natAdd (2*m) a)

private theorem base_gram {m r : ℕ} (p : GramTuple W (2*m+r) (mixedGram m r)) (i j : Fin (2*m)) :
    labelPairing (baseRows p i) (baseRows p j)=hyperbolicGram m i j := by
  simpa only [baseRows,mixedGram,Fin.addCases_left] using p.property.2 (i.castAdd r) (j.castAdd r)

private theorem radical_gram {m r : ℕ} (p : GramTuple W (2*m+r) (mixedGram m r)) (a b : Fin r) :
    labelPairing (radicalRows p a) (radicalRows p b)=0 := by
  simpa only [radicalRows,mixedGram,Fin.addCases_right] using
    p.property.2 (Fin.natAdd (2*m) a) (Fin.natAdd (2*m) b)

private theorem base_radical_gram {m r : ℕ} (p : GramTuple W (2*m+r) (mixedGram m r))
    (i : Fin (2*m)) (a : Fin r) : labelPairing (baseRows p i) (radicalRows p a)=0 := by
  simpa only [baseRows,radicalRows,mixedGram,Fin.addCases_left,Fin.addCases_right] using
    p.property.2 (i.castAdd r) (Fin.natAdd (2*m) a)

private def triangular {r : ℕ} (v : Fin r→BinaryLabel W) (a b : Fin r) : ZMod 2 :=
  if a<b then labelPairing (v a) (v b) else 0

/-- The full pairing surjection earns raw radical duals ORTHOGONAL to the
base. Triangular edits along the radicals preserve those equations and earn
commuting duals; no completion or dual-partner witness is a premise. -/
private theorem mixed_radical_duals (m r : ℕ) (p : GramTuple W (2*m+r) (mixedGram m r)) :
    ∃ v : Fin r→BinaryLabel W,
      (∀a b,labelPairing (v a) (radicalRows p b)=if a=b then 1 else 0) ∧
      (∀a b,labelPairing (v a) (v b)=0) ∧
      (∀i a,labelPairing (baseRows p i) (v a)=0) := by
  have hex (a : Fin r) : ∃ v : BinaryLabel W,
      (∀i : Fin (2*m),labelPairing (baseRows p i) v=0) ∧
      (∀b : Fin r,labelPairing (radicalRows p b) v=if b=a then 1 else 0) := by
    let target : Fin (2*m+r)→ZMod 2 := Fin.addCases (fun _=>0) (fun b=>if b=a then 1 else 0)
    obtain ⟨v,hv⟩ := pairingMap_surjective p.val p.property.1 target
    refine ⟨v,?_,?_⟩
    · intro i
      simpa only [pairingMap,LinearMap.pi_apply,baseRows,target,Fin.addCases_left] using
        congrFun hv (i.castAdd r)
    · intro b
      simpa only [pairingMap,LinearMap.pi_apply,radicalRows,target,Fin.addCases_right] using
        congrFun hv (Fin.natAdd (2*m) b)
  choose raw hbase hrad using hex
  have hdual (a b : Fin r) : labelPairing (raw a) (radicalRows p b)=if a=b then 1 else 0 := by
    rw [pairing_symm,hrad]
    simp only [eq_comm]
  have sum_u (c : Fin r→ZMod 2) (b : Fin r) :
      labelPairing (∑a,c a • radicalRows p a) (radicalRows p b)=0 := by
    simp only [map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,smul_eq_mul]
    simp_rw [radical_gram]
    simp
  have sum_raw (c : Fin r→ZMod 2) (b : Fin r) :
      labelPairing (∑a,c a • radicalRows p a) (raw b)=c b := by
    simp only [map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,smul_eq_mul]
    simp_rw [hrad]
    simp only [mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  let v (a : Fin r) := raw a+∑b,triangular raw a b • radicalRows p b
  have vu (a b : Fin r) : labelPairing (v a) (radicalRows p b)=if a=b then 1 else 0 := by
    change labelPairing (raw a+∑j,triangular raw a j • radicalRows p j) (radicalRows p b)=_
    rw [map_add,LinearMap.add_apply,sum_u,hdual,add_zero]
  have vr (a b : Fin r) : labelPairing (v a) (raw b)=
      labelPairing (raw a) (raw b)+triangular raw a b := by
    change labelPairing (raw a+∑j,triangular raw a j • radicalRows p j) (raw b)=_
    rw [map_add,LinearMap.add_apply,sum_raw]
  have vs (a : Fin r) (c : Fin r→ZMod 2) : labelPairing (v a) (∑b,c b • radicalRows p b)=c a := by
    simp only [map_sum,map_smul,smul_eq_mul]
    simp_rw [vu]
    simp only [mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,if_true]
  refine ⟨v,vu,?_,?_⟩
  · intro a b
    change labelPairing (v a) (raw b+∑j,triangular raw b j • radicalRows p j)=0
    rw [map_add,vr,vs]
    rcases lt_trichotomy a b with hab | rfl | hba
    · have hba : ¬b<a := not_lt_of_ge hab.le
      simp only [triangular,if_pos hab,if_neg hba,add_zero,CharTwo.add_self_eq_zero]
    · simp only [triangular,lt_self_iff_false,if_false,pairing_self,add_zero]
    · have hab : ¬a<b := not_lt_of_ge hba.le
      rw [triangular,triangular,if_neg hab,if_pos hba,pairing_symm (raw b) (raw a)]
      simp only [add_zero,CharTwo.add_self_eq_zero]
  · intro i a
    change labelPairing (baseRows p i) (raw a+∑j,triangular raw a j • radicalRows p j)=0
    rw [map_add,hbase]
    simp only [map_sum,map_smul,smul_eq_mul]
    simp_rw [base_radical_gram]
    simp

private theorem fin_blocks_ne {m r : ℕ} (i : Fin m) (a : Fin r) : i.castAdd r≠Fin.natAdd m a := by
  intro h
  have he := congrArg Fin.val h
  simp only [Fin.val_castAdd,Fin.val_natAdd] at he
  omega

private theorem mixed_partial_rows (m r : ℕ) (p : GramTuple W (2*m+r) (mixedGram m r)) :
    ∃ rows : Bool×Fin (m+r)→Pauli W,
      (∀i,(rows i).matrixᴴ=(rows i).matrix) ∧
      (∀i j,labelPairing (rows i).binary (rows j).binary=axisGram i j) ∧
      ∀i,rows (mixedSlot m r i)=hermitianLabel (p.val i) := by
  obtain ⟨v,hvu,hvv,hbv⟩ := mixed_radical_duals m r p
  let rows (i : Bool×Fin (m+r)) : Pauli W := Fin.addCases
    (fun a=>hermitianLabel (baseRows p ((hyperbolicIndex m).symm (i.1,a))))
    (fun a=>hermitianLabel (if i.1 then radicalRows p a else v a)) i.2
  have hh (i : Bool×Fin (m+r)) : (rows i).matrixᴴ=(rows i).matrix := by
    rcases i with ⟨axis,i⟩
    refine Fin.addCases (fun a=>?_) (fun a=>?_) i
    · simpa only [rows,Fin.addCases_left] using hermitianLabel_hermitian
        (baseRows p ((hyperbolicIndex m).symm (axis,a)))
    · simpa only [rows,Fin.addCases_right] using hermitianLabel_hermitian
        (if axis then radicalRows p a else v a)
  have hg (i j : Bool×Fin (m+r)) : labelPairing (rows i).binary (rows j).binary=axisGram i j := by
    rcases i with ⟨axis,i⟩
    rcases j with ⟨other,j⟩
    refine Fin.addCases (fun i=>?_) (fun a=>?_) i
    · refine Fin.addCases (fun j=>?_) (fun b=>?_) j
      · simpa [rows,hyperbolicGram,axisGram,hermitianLabel_binary] using
          base_gram p ((hyperbolicIndex m).symm (axis,i)) ((hyperbolicIndex m).symm (other,j))
      · have hne := fin_blocks_ne i b
        cases other
        · simpa [rows,axisGram,hne,hermitianLabel_binary] using hbv ((hyperbolicIndex m).symm (axis,i)) b
        · simpa [rows,axisGram,hne,hermitianLabel_binary] using
            base_radical_gram p ((hyperbolicIndex m).symm (axis,i)) b
    · refine Fin.addCases (fun j=>?_) (fun b=>?_) j
      · have hne := Ne.symm (fin_blocks_ne j a)
        cases axis
        · have h := hbv ((hyperbolicIndex m).symm (other,j)) a
          rw [pairing_symm] at h
          simpa [rows,axisGram,hne,hermitianLabel_binary] using h
        · have h := base_radical_gram p ((hyperbolicIndex m).symm (other,j)) a
          rw [pairing_symm] at h
          simpa [rows,axisGram,hne,hermitianLabel_binary] using h
      · cases axis <;> cases other
        · simpa [rows,axisGram,hermitianLabel_binary] using hvv a b
        · simpa [rows,axisGram,hermitianLabel_binary] using hvu a b
        · have h := hvu b a
          rw [pairing_symm] at h
          have he : (if b=a then (1 : ZMod 2) else 0)=(if a=b then 1 else 0) := by
            by_cases hab : a=b
            · subst b; simp
            · simp [hab,Ne.symm hab]
          rw [he] at h
          simpa [rows,axisGram,hermitianLabel_binary] using h
        · simpa [rows,axisGram,hermitianLabel_binary] using radical_gram p a b
  refine ⟨rows,hh,hg,?_⟩
  intro i
  refine Fin.addCases (fun a=>?_) (fun a=>?_) i
  · simp only [mixedSlot,Fin.addCases_left,rows,Prod.eta,Equiv.symm_apply_apply,baseRows]
  · simp only [mixedSlot,Fin.addCases_right,rows,if_true,radicalRows]

/-- The complete signed frame is EARNED, with all original mixed rows kept
at their declared slots. This includes m=0 and r=0. -/
theorem mixed_tuple_completion (m r : ℕ) (sites : Fin (m+r) ↪ W)
    (p : GramTuple W (2*m+r) (mixedGram m r)) :
    ∃ full : FrameIndex W→Pauli W,ValidSignedFrame full ∧
      ∀i,full ((mixedSlot m r i).1,sites (mixedSlot m r i).2)=hermitianLabel (p.val i) := by
  obtain ⟨rows,hh,hg,hrows⟩ := mixed_partial_rows m r p
  obtain ⟨full,hfull,he⟩ := signed_partial_hyperbolic_completion (m+r) sites rows hh hg
  exact ⟨full,hfull,fun i=>(he (mixedSlot m r i)).trans (hrows i)⟩

theorem mixed_tuple_normalization (m r : ℕ) (sites : Fin (m+r) ↪ W)
    (p : GramTuple W (2*m+r) (mixedGram m r)) :
    ∃ word : List (CliffordGate W),∀i,pauliAfter word (hermitianLabel (p.val i))=
      inputAxis ((mixedSlot m r i).1,sites (mixedSlot m r i).2) := by
  obtain ⟨rows,hh,hg,hrows⟩ := mixed_partial_rows m r p
  obtain ⟨word,hw⟩ := signed_partial_hyperbolic_normalization (m+r) sites rows hh hg
  refine ⟨word,?_⟩
  intro i
  have h := hw (mixedSlot m r i)
  rwa [hrows] at h

/-- ONE actual same-wire word transports every original mixed row. The
normalizations and inverse chronology construct its physical channel. -/
theorem actual_mixed_tuple_transitive (m r : ℕ) (sites : Fin (m+r) ↪ W)
    (p q : GramTuple W (2*m+r) (mixedGram m r)) :
    ∃ C : PhysicalNormalizerChannel W,gramTupleAction C p=q := by
  obtain ⟨a,ha⟩ := mixed_tuple_normalization m r sites p
  obtain ⟨b,hb⟩ := mixed_tuple_normalization m r sites q
  let word := a++inverseWord b
  have he (i : Fin (2*m+r)) :
      pauliAfter word (hermitianLabel (p.val i))=hermitianLabel (q.val i) := by
    rw [pauliAfter_append,ha,←hb i]
    exact inverseWord_return b _
  refine ⟨normalizerChannel (cliffordCircuitMatrix word) (cliffordCircuit_isClifford _),?_⟩
  apply Subtype.ext
  funext i
  change labelImage _ (p.val i)=q.val i
  rw [labelImage_word,←hermitianLabel_binary (p.val i),wordBinary_actual,he,hermitianLabel_binary]

theorem mixed_tuple_law_mass_equal (m r : ℕ) (sites : Fin (m+r) ↪ W)
    (p q s : GramTuple W (2*m+r) (mixedGram m r)) :
    (gramTupleLaw p).mass q=(gramTupleLaw p).mass s := by
  obtain ⟨A,hA⟩ := actual_mixed_tuple_transitive m r sites q s
  have hc (C : PhysicalNormalizerChannel W) :
      gramTupleAction (channelMul A C) p=s ↔ gramTupleAction C p=q := by
    rw [gramTupleAction_mul,←hA]
    exact (gramTupleAction_injective A).eq_iff
  change (∑ C : PhysicalNormalizerChannel W,if gramTupleAction C p=q then _ else 0)=
    ∑ C : PhysicalNormalizerChannel W,if gramTupleAction C p=s then _ else 0
  simp_rw [uniformChannel_mass]
  calc
    _=(∑ C : PhysicalNormalizerChannel W,if gramTupleAction (channelMul A C) p=s then
      (Fintype.card (PhysicalNormalizerChannel W) : ℝ)⁻¹ else 0) := by simp_rw [hc]
    _=_ := Equiv.sum_comp (channelLeftEquiv A) (fun C : PhysicalNormalizerChannel W=>
      if gramTupleAction C p=s then (Fintype.card (PhysicalNormalizerChannel W) : ℝ)⁻¹ else 0)

/-- Exact normalization is the actual finite Gram-carrier cardinality.
Refined card estimates are separate; no closed-product count is assumed. -/
theorem mixed_tuple_law_mass (m r : ℕ) (sites : Fin (m+r) ↪ W)
    (p q : GramTuple W (2*m+r) (mixedGram m r)) :
    (gramTupleLaw p).mass q=(Fintype.card (GramTuple W (2*m+r) (mixedGram m r)) : ℝ)⁻¹ := by
  letI : Nonempty (GramTuple W (2*m+r) (mixedGram m r)) := ⟨p⟩
  have ht := (gramTupleLaw p).total
  have he (s : GramTuple W (2*m+r) (mixedGram m r)) :
      (gramTupleLaw p).mass s=(gramTupleLaw p).mass q := mixed_tuple_law_mass_equal m r sites p s q
  simp_rw [he] at ht
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at ht
  have hn : (Fintype.card (GramTuple W (2*m+r) (mixedGram m r)) : ℝ)≠0 :=
    by exact_mod_cast Fintype.card_ne_zero
  rw [←one_div]
  apply (eq_div_iff hn).mpr
  simpa only [mul_comm] using ht

/-- Empty mixed data act trivially even when the physical carrier is empty. -/
theorem mixed_empty_action (C : PhysicalNormalizerChannel W)
    (p : GramTuple W 0 (mixedGram 0 0)) : gramTupleAction C p=p :=
  gram_zero_tuple_action C p

end SixBirdsBH.Limits.OptimizedBudget

