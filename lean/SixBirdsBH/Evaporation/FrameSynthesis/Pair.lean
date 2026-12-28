import SixBirdsBH.Evaporation.FrameSynthesis.Binary

noncomputable section
open scoped BigOperators Matrix CharTwo
namespace SixBirdsBH.Evaporation.FrameSynthesis
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
open SixBirdsBH.Decoding.PartialCut SixBirdsBH.Evaporation.GeneratorFaithfulness
open SixBirdsBH.Evaporation.NormalizerFrames
variable {W : Type*} [Fintype W] [DecidableEq W]

def localX (w : W) (p : BinaryLabel W) : List (CliffordGate W) :=
  localZ w p++[.single .h w]

theorem localX_return (w : W) (p : BinaryLabel W) :
    (wordBinary (localX w p) p).2 w=0 ∧
    ∀ v,v≠w → (wordBinary (localX w p) p).1 v=p.1 v ∧
      (wordBinary (localX w p) p).2 v=p.2 v := by
  rw [localX]
  simp only [wordBinary_append,wordBinary,LinearEquiv.trans_apply,LinearEquiv.refl_apply,
    gateBinary_formula,gateBinaryFormula]
  constructor
  · simpa using (localZ_return w p).1
  · intro v hv
    simpa [hv] using (localZ_return w p).2 v hv

theorem localX_fixes_z (c w : W) (p : BinaryLabel W) (hw : w≠c) :
    wordBinary (localX w p) (zLabel c)=zLabel c := by
  rcases bit_cases (p.1 w) with hx|hx <;> rcases bit_cases (p.2 w) with hz|hz
  all_goals apply Prod.ext <;> funext v <;> by_cases hv:v=w <;>
    simp [localX,localZ,hx,hz,wordBinary,LinearEquiv.trans_apply,gateBinary_formula,
      gateBinaryFormula,zLabel,Pi.single_apply,hv,hw,Ne.symm hw]

/-- Off-head local normalization fixes the established Z head on all inputs. -/
theorem partner_z_clear (s : Finset W) (c : W) (p : BinaryLabel W) :
    ∃ word : List (CliffordGate W),wordBinary word (zLabel c)=zLabel c ∧
      ∀w∈s,w≠c → (wordBinary word p).2 w=0 := by
  induction s using Finset.induction_on generalizing p with
  | empty => exact ⟨[],rfl,by simp⟩
  | @insert w s hw ih =>
    obtain ⟨a,ha,hs⟩ := ih p
    by_cases hwc:w=c
    · refine ⟨a,ha,?_⟩
      intro v hv hvc
      rcases Finset.mem_insert.mp hv with he|he
      · exact (hvc (he.trans hwc)).elim
      · exact hs v he hvc
    · let r := wordBinary a p
      refine ⟨a++localX w r,?_,?_⟩
      · rw [wordBinary_append,ha]; exact localX_fixes_z c w r hwc
      · intro v hv hvc
        rw [wordBinary_append]
        rcases Finset.mem_insert.mp hv with he|he
        · subst v; exact (localX_return w r).1
        · exact ((localX_return w r).2 v (by intro e; subst v; exact hw he)).2.trans (hs v he hvc)

def clearX (c w : W) (p : BinaryLabel W) : List (CliffordGate W) :=
  if h:c=w then [] else if p.1 w=0 then [] else [.cx c w h]

theorem clearX_fixes_z (c w : W) (p : BinaryLabel W) :
    wordBinary (clearX c w p) (zLabel c)=zLabel c := by
  by_cases h:c=w
  · simp [clearX,h,wordBinary]
  · by_cases hx:p.1 w=0
    · simp [clearX,h,hx,wordBinary]
    · apply Prod.ext <;> funext v <;> by_cases hv:v=c <;> by_cases hvw:v=w <;>
        simp_all [clearX,wordBinary,LinearEquiv.trans_apply,gateBinary_formula,
          gateBinaryFormula,zLabel,Pi.single_apply]

theorem clearX_return (c w : W) (p : BinaryLabel W)
    (hc : p.1 c=1) (hz : ∀v,v≠c → p.2 v=0) :
    (wordBinary (clearX c w p) p).1 c=1 ∧
    (∀v,v≠c → (wordBinary (clearX c w p) p).2 v=0) ∧
    (w≠c → (wordBinary (clearX c w p) p).1 w=0) ∧
    ∀v,v≠w → (wordBinary (clearX c w p) p).1 v=p.1 v := by
  by_cases hw:c=w
  · subst w; simpa [clearX,wordBinary,hc] using hz
  · rcases bit_cases (p.1 w) with hx|hx
    · simpa [clearX,hw,hx,wordBinary,hc] using hz
    · simp only [clearX,hw,↓reduceDIte,hx,one_ne_zero,↓reduceIte,wordBinary,
        LinearEquiv.trans_apply,LinearEquiv.refl_apply,gateBinary_formula,gateBinaryFormula]
      refine ⟨?_,?_,?_,?_⟩
      · simp [hw,hc]
      · intro v hv; simp [hv,hz v hv]
      · intro _; simp [hx,hc]
      · intro v hv; simp [hv]

theorem partner_x_clear (s : Finset W) (c : W) (p : BinaryLabel W)
    (hc : p.1 c=1) (hz : ∀v,v≠c → p.2 v=0) :
    ∃ word : List (CliffordGate W),wordBinary word (zLabel c)=zLabel c ∧
      (wordBinary word p).1 c=1 ∧
      (∀v,v≠c → (wordBinary word p).2 v=0) ∧
      ∀v∈s,v≠c → (wordBinary word p).1 v=0 := by
  induction s using Finset.induction_on generalizing p with
  | empty => exact ⟨[],rfl,hc,hz,by simp⟩
  | @insert w s hw ih =>
    obtain ⟨a,ha,hc',hz',hs⟩ := ih p hc hz
    let r := wordBinary a p
    have hh := clearX_return c w r hc' hz'
    refine ⟨a++clearX c w r,?_,?_,?_,?_⟩
    · rw [wordBinary_append,ha]; exact clearX_fixes_z c w r
    · rw [wordBinary_append]; exact hh.1
    · rw [wordBinary_append]; exact hh.2.1
    · intro v hv hvc
      rw [wordBinary_append]
      rcases Finset.mem_insert.mp hv with he|he
      · subst v; exact hh.2.2.1 hvc
      · exact (hh.2.2.2 v (by intro e; subst v; exact hw he)).trans (hs v he hvc)

/-- One actual word normalizes a binary symplectic pair, not two independent
words. The first axis remains fixed throughout the second normalization. -/
theorem binary_pair_to_zx (c : W) (p q : BinaryLabel W)
    (hpq : labelPairing p q=1) :
    ∃ word : List (CliffordGate W),wordBinary word p=zLabel c ∧
      wordBinary word q=xLabel c := by
  have hp : p≠0 := by intro h; simp [h] at hpq
  obtain ⟨a,ha⟩ := exists_binary_to_z c p hp
  let r := wordBinary a q
  have hr : labelPairing (zLabel c) r=1 := by
    rw [←ha]; exact wordBinary_pairing a p q |>.trans hpq
  obtain ⟨b,hb,hz⟩ := partner_z_clear Finset.univ c r
  let t := wordBinary b r
  have htc : t.1 c=1 := by
    have he := wordBinary_pairing b (zLabel c) r
    rw [hb,hr,pairing_symm,pairing_z_right] at he
    exact he
  have htz : ∀v,v≠c → t.2 v=0 := fun v hv=>hz v (Finset.mem_univ v) hv
  obtain ⟨d,hd,hdc,hdz,hdx⟩ := partner_x_clear Finset.univ c t htc htz
  let u := wordBinary d t
  let e : List (CliffordGate W) := if u.2 c=0 then [] else [.single .s c]
  have hez : wordBinary e (zLabel c)=zLabel c := by
    by_cases h:u.2 c=0 <;> apply Prod.ext <;> funext v <;> by_cases hv:v=c <;>
      simp [e,h,wordBinary,LinearEquiv.trans_apply,gateBinary_formula,gateBinaryFormula,
        zLabel,Pi.single_apply,hv]
  have hex : wordBinary e u=xLabel c := by
    have huc : u.1 c=1 := hdc
    have huz : ∀v,v≠c → u.2 v=0 := hdz
    have hux : ∀v,v≠c → u.1 v=0 := fun v hv=>hdx v (Finset.mem_univ v) hv
    rcases bit_cases (u.2 c) with hh|hh
    all_goals apply Prod.ext <;> funext v <;> by_cases hv:v=c
    all_goals simp [e,hh,wordBinary,LinearEquiv.trans_apply,gateBinary_formula,
      gateBinaryFormula,xLabel,Pi.single_apply,hv,huc,huz,hux]
  refine ⟨a++b++d++e,?_,?_⟩
  · rw [wordBinary_append,wordBinary_append,wordBinary_append,ha,hb,hd,hez]
  · rw [wordBinary_append,wordBinary_append,wordBinary_append]; exact hex

#print axioms partner_z_clear
#print axioms partner_x_clear
#print axioms binary_pair_to_zx
end SixBirdsBH.Evaporation.FrameSynthesis
