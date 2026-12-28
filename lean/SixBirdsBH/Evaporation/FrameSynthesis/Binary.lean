import SixBirdsBH.Evaporation.NormalizerFrames.Frame

noncomputable section
open scoped BigOperators Matrix CharTwo
namespace SixBirdsBH.Evaporation.FrameSynthesis
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
open SixBirdsBH.Decoding.PartialCut SixBirdsBH.Evaporation.GeneratorFaithfulness
open SixBirdsBH.Evaporation.NormalizerFrames
variable {W : Type*} [Fintype W] [DecidableEq W]

theorem bit_cases (a : ZMod 2) : a=0 ∨ a=1 := by
  fin_cases a <;> simp

/-- Chronological composition; the right word acts second. -/
theorem wordBinary_append (a b : List (CliffordGate W)) (p : BinaryLabel W) :
    wordBinary (a++b) p=wordBinary b (wordBinary a p) := by
  induction a generalizing p with
  | nil => rfl
  | cons g a ih => exact ih (gateBinary g p)

/-- Local S then H sends each nonidentity local label to Z. No phase is dropped
in the implementation: the binary return is later coupled to SignedTableau. -/
def localZ (c : W) (p : BinaryLabel W) : List (CliffordGate W) :=
  if p.1 c=0 then [] else (if p.2 c=0 then [] else [.single .s c])++[.single .h c]

theorem localZ_return (c : W) (p : BinaryLabel W) :
    (wordBinary (localZ c p) p).1 c=0 ∧
    ∀ w,w≠c → (wordBinary (localZ c p) p).1 w=p.1 w ∧
      (wordBinary (localZ c p) p).2 w=p.2 w := by
  have hx : p.1 c=0 ∨ p.1 c=1 := bit_cases (p.1 c)
  have hz : p.2 c=0 ∨ p.2 c=1 := bit_cases (p.2 c)
  rcases hx with hx|hx <;> rcases hz with hz|hz
  all_goals constructor
  all_goals try {simp [localZ,hx,hz,wordBinary,LinearEquiv.trans_apply,gateBinary_formula,gateBinaryFormula]}
  all_goals intro w hw; simp [localZ,hx,hz,wordBinary,LinearEquiv.trans_apply,gateBinary_formula,gateBinaryFormula,hw]

/-- Native finite elimination of all X components. -/
theorem exists_z_only_on (s : Finset W) (p : BinaryLabel W) :
    ∃ word : List (CliffordGate W),∀w∈s,(wordBinary word p).1 w=0 := by
  induction s using Finset.induction_on generalizing p with
  | empty => exact ⟨[],by simp⟩
  | @insert c s hc ih =>
    obtain ⟨a,ha⟩ := ih p
    let r := wordBinary a p
    refine ⟨a++localZ c r,?_⟩
    intro w hw
    rw [wordBinary_append]
    rcases Finset.mem_insert.mp hw with h|h
    · subst w; exact (localZ_return c r).1
    · exact ((localZ_return c r).2 w (by intro he; subst w; exact hc h)).1.trans (ha w h)

theorem exists_z_only (p : BinaryLabel W) :
    ∃ word : List (CliffordGate W),(wordBinary word p).1=0 := by
  obtain ⟨word,hw⟩ := exists_z_only_on Finset.univ p
  exact ⟨word,funext (fun w=>hw w (Finset.mem_univ w))⟩

/-- For a Z-only row with a unit target bit, CX clears one other Z bit and
leaves the target bit and all other sites unchanged. -/
def clearZ (c w : W) (p : BinaryLabel W) : List (CliffordGate W) :=
  if h:w=c then [] else if p.2 w=0 then [] else [.cx w c h]

theorem clearZ_return (c w : W) (p : BinaryLabel W) (hx : p.1=0) (hc : p.2 c=1) :
    (wordBinary (clearZ c w p) p).1=0 ∧ (wordBinary (clearZ c w p) p).2 c=1 ∧
    (w≠c → (wordBinary (clearZ c w p) p).2 w=0) ∧
    ∀ v,v≠w → (wordBinary (clearZ c w p) p).2 v=p.2 v := by
  have hz : p.2 w=0 ∨ p.2 w=1 := bit_cases (p.2 w)
  by_cases hw:w=c
  · subst w; simp [clearZ,wordBinary,hx,hc]
  · rcases hz with hz|hz
    · simp [clearZ,hw,hz,wordBinary,hx,hc]
    · simp only [clearZ,hw,↓reduceDIte,hz,one_ne_zero,↓reduceIte,wordBinary,
        LinearEquiv.trans_apply,LinearEquiv.refl_apply,gateBinary_formula,gateBinaryFormula]
      refine ⟨?_,?_,?_,?_⟩
      · funext v; simp [hx]
      · simp [hw,Ne.symm hw,hc]
      · intro _; simp [hz,hc]
      · intro v hv; simp [hv]

theorem clear_z_support (s : Finset W) (c : W) (p : BinaryLabel W)
    (hx : p.1=0) (hc : p.2 c=1) :
    ∃ word : List (CliffordGate W),
      (wordBinary word p).1=0 ∧ (wordBinary word p).2 c=1 ∧
      ∀ w∈s,w≠c → (wordBinary word p).2 w=0 := by
  induction s using Finset.induction_on generalizing p with
  | empty => exact ⟨[],hx,hc,by simp⟩
  | @insert w s hw ih =>
    obtain ⟨a,ha,hc',hs⟩ := ih p hx hc
    let r := wordBinary a p
    have hh := clearZ_return c w r ha hc'
    refine ⟨a++clearZ c w r,?_,?_,?_⟩
    · rw [wordBinary_append]; exact hh.1
    · rw [wordBinary_append]; exact hh.2.1
    · intro v hv hvc
      rw [wordBinary_append]
      rcases Finset.mem_insert.mp hv with he|he
      · subst v; exact hh.2.2.1 hvc
      · exact (hh.2.2.2 v (by intro e; subst v; exact hw he)).trans (hs v he hvc)

/-- Any nonzero binary Pauli row is sent to the selected Z axis using native
same-carrier gates. The selected wire need not initially lie in its support. -/
theorem exists_binary_to_z (c : W) (p : BinaryLabel W) (hp : p≠0) :
    ∃ word : List (CliffordGate W),wordBinary word p=zLabel c := by
  obtain ⟨a,ha⟩ := exists_z_only p
  let r := wordBinary a p
  have har : r.1=0 := ha
  have hr : r≠0 := by
    intro h
    apply hp
    exact (wordBinary a).injective (h.trans (map_zero _).symm)
  have he : ∃w,r.2 w≠0 := by
    by_contra! h
    apply hr
    exact Prod.ext ha (funext h)
  obtain ⟨w,hw⟩ := he
  have hw1 : r.2 w=1 := (bit_cases (r.2 w)).resolve_left hw
  have prep : ∃b : List (CliffordGate W),(wordBinary b r).1=0 ∧ (wordBinary b r).2 c=1 := by
    by_cases hc:r.2 c=0
    · have hcw:c≠w := by intro h; subst w; exact hw hc
      refine ⟨[.cx c w hcw],?_,?_⟩
      · funext v
        simp [wordBinary,LinearEquiv.trans_apply,gateBinary_formula,gateBinaryFormula,har]
      · simp [wordBinary,LinearEquiv.trans_apply,gateBinary_formula,gateBinaryFormula,hc,hw1]
    · exact ⟨[],ha,by simpa [wordBinary] using (bit_cases (r.2 c)).resolve_left hc⟩
  obtain ⟨b,hb,hc⟩ := prep
  obtain ⟨d,hd,ht,hs⟩ := clear_z_support Finset.univ c (wordBinary b r) hb hc
  refine ⟨a++b++d,?_⟩
  rw [wordBinary_append,wordBinary_append]
  apply Prod.ext hd
  funext v
  by_cases hv:v=c
  · subst v; simpa [zLabel] using ht
  · simpa [zLabel,Pi.single_apply,hv] using hs v (Finset.mem_univ v) hv

#print axioms wordBinary_append
#print axioms exists_z_only
#print axioms clear_z_support
#print axioms exists_binary_to_z
end SixBirdsBH.Evaporation.FrameSynthesis
