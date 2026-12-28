import SixBirdsBH.Decoding.PartialCut.Symplectic

noncomputable section
open scoped BigOperators Matrix Kronecker CharTwo
namespace SixBirdsBH.Decoding.PartialCut
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery

variable {W : Type*} [Fintype W] [DecidableEq W]

def zeroOn (A : Finset W) : Submodule (ZMod 2) (BinaryLabel W) where
  carrier := {p | ∀ w ∈ A, p.1 w = 0 ∧ p.2 w = 0}
  zero_mem' := by simp
  add_mem' hp hq w hw := by simp [hp w hw, hq w hw]
  smul_mem' c p hp w hw := by simp [hp w hw]

def supportedOn (A : Finset W) : Submodule (ZMod 2) (BinaryLabel W) := zeroOn Aᶜ

theorem xLabel_supported (A : Finset W) (w : W) (hw : w ∈ A) : xLabel w ∈ supportedOn A := by
  intro q hq
  have hqw : q ≠ w := by intro h; subst q; exact (Finset.mem_compl.mp hq) hw
  simp [xLabel, Pi.single_apply, hqw, Ne.symm hqw]

theorem zLabel_supported (A : Finset W) (w : W) (hw : w ∈ A) : zLabel w ∈ supportedOn A := by
  intro q hq
  have hqw : q ≠ w := by intro h; subst q; exact (Finset.mem_compl.mp hq) hw
  simp [zLabel, Pi.single_apply, hqw, Ne.symm hqw]

theorem supported_orthogonal (A : Finset W) :
    labelPairing.orthogonal (supportedOn A) = zeroOn A := by
  ext q
  constructor
  · intro h w hw
    have hz : labelPairing (zLabel w) q = 0 := h (zLabel w) (zLabel_supported A w hw)
    have hx : labelPairing (xLabel w) q = 0 := h (xLabel w) (xLabel_supported A w hw)
    rw [pairing_symm, pairing_z_right] at hz
    rw [pairing_symm, pairing_x_right] at hx
    exact ⟨hz, hx⟩
  · intro h p hp
    change labelPairing p q = 0
    have hx (w : W) : p.1 w * q.2 w = 0 := by
      by_cases hw : w ∈ A
      · simp [(h w hw).2]
      · simp [(hp w (Finset.mem_compl.mpr hw)).1]
    have hz (w : W) : p.2 w * q.1 w = 0 := by
      by_cases hw : w ∈ A
      · simp [(h w hw).1]
      · simp [(hp w (Finset.mem_compl.mpr hw)).2]
    simp [labelPairing_apply, dotProduct, hx, hz]

def inputAccess (word : List (CliffordGate W)) (A : Finset W) : Submodule (ZMod 2) (BinaryLabel W) :=
  (supportedOn A).comap (wordBinary word).toLinearMap

def inputComplement (word : List (CliffordGate W)) (A : Finset W) : Submodule (ZMod 2) (BinaryLabel W) :=
  (zeroOn A).comap (wordBinary word).toLinearMap

theorem input_access_orthogonal (word : List (CliffordGate W)) (A : Finset W) :
    labelPairing.orthogonal (inputAccess word A) = inputComplement word A := by
  ext p
  constructor
  · intro h
    change wordBinary word p ∈ zeroOn A
    rw [← supported_orthogonal]
    intro q hq
    have hi : (wordBinary word).symm q ∈ inputAccess word A := by
      change wordBinary word ((wordBinary word).symm q) ∈ supportedOn A
      simpa using hq
    have hh := h ((wordBinary word).symm q) hi
    have he := wordBinary_pairing word ((wordBinary word).symm q) p
    simpa only [LinearEquiv.apply_symm_apply] using he.trans hh
  · intro h q hq
    change wordBinary word p ∈ zeroOn A at h
    have ho : wordBinary word p ∈ labelPairing.orthogonal (supportedOn A) := by
      rwa [supported_orthogonal]
    have hh := ho (wordBinary word q) hq
    exact (wordBinary_pairing word q p).symm.trans hh

def labelPauli (v : BinaryLabel W) : Pauli W :=
  ⟨0, coefficientEquiv W v.1, coefficientEquiv W v.2⟩

theorem bitValue_finTwo (b : ZMod 2) : bitValue (finTwoEquiv b) = b := by
  fin_cases b <;> decide

@[simp] theorem labelPauli_binary (v : BinaryLabel W) : (labelPauli v).binary = v := by
  apply Prod.ext <;> funext w <;>
    exact bitValue_finTwo _

def physicalAccessWires (A : Finset W) : W ≃ (Selected A ⊕ Unselected A) where
  toFun w := if h : w ∈ A then .inl ⟨w,h⟩ else .inr ⟨w,h⟩
  invFun := Sum.elim Subtype.val Subtype.val
  left_inv w := by by_cases h : w ∈ A <;> simp [h]
  right_inv w := by cases w with
    | inl a => simp [a.property]
    | inr b => simp [b.property]

def accessPauli (A : Finset W) (p : Pauli W) : Pauli (Selected A) :=
  ⟨p.phaseIndex, fun a => p.x a.val, fun a => p.z a.val⟩

/-- Restriction retains the actual signed phase on the radiation factor. -/
theorem supported_pauli_matrix_return (A : Finset W) (p : Pauli W)
    (hp : p.binary ∈ supportedOn A) :
    relocate (physicalSelectionChart A) p.matrix =
      (accessPauli A p).matrix ⊗ₖ (1 : CMatrix (Basis (Unselected A)) (Basis (Unselected A))) := by
  classical
  have ht : (p.relabel (physicalAccessWires A)).rightPart.TrivialBits := by
    constructor
    · intro b
      have h := (bitValue_zero _).mp (hp b.val (Finset.mem_compl.mpr b.property)).1
      simpa [Pauli.relabel, Pauli.rightPart, physicalAccessWires] using h
    · intro b
      have h := (bitValue_zero _).mp (hp b.val (Finset.mem_compl.mpr b.property)).2
      simpa [Pauli.relabel, Pauli.rightPart, physicalAccessWires] using h
  have hc : (wireBasisEquiv (physicalAccessWires A)).trans (sumBasisEquiv (Selected A) (Unselected A)) =
      physicalSelectionChart A := by
    apply Equiv.ext
    intro w
    rfl
  rw [← hc, ← relocate_trans, ← Pauli.relabel_matrix, Pauli.split_matrix, rightPauli_identity _ ht]
  rfl

variable {D F Z : Type*} [Fintype D] [DecidableEq D]
  [Fintype F] [DecidableEq F] [Fintype Z] [DecidableEq Z]

def blankLabels : Submodule (ZMod 2) (BinaryLabel (ClassicalWires D F Z)) where
  carrier := {p | (∀ w, p.1 w = 0) ∧ (∀ d : D, p.2 (.inl d) = 0) ∧
    (∀ f : F, p.2 (.inr (.inl f)) = 0)}
  zero_mem' := by simp
  add_mem' hp hq := by
    refine ⟨fun w => ?_, (fun d => ?_), fun f => ?_⟩ <;> simp [hp.1, hq.1, hp.2.1, hq.2.1, hp.2.2, hq.2.2]
  smul_mem' c p hp := by
    refine ⟨fun w => ?_, (fun d => ?_), fun f => ?_⟩ <;> simp [hp.1, hp.2.1, hp.2.2]

def blankPauli (v : BinaryLabel (ClassicalWires D F Z)) : Pauli (ClassicalWires D F Z) :=
  zPauli (coefficientEquiv _ v.2)

theorem blankPauli_binary (v : BinaryLabel (ClassicalWires D F Z)) (hv : v ∈ blankLabels) :
    (blankPauli v).binary = v := by
  apply Prod.ext
  · funext w
    simp [blankPauli, zPauli, Pauli.binary, bitValue, hv.1]
  · funext w
    exact bitValue_finTwo _

theorem blank_orthogonal_iff (p : BinaryLabel (ClassicalWires D F Z)) :
    p ∈ labelPairing.orthogonal blankLabels ↔ ∀ z : Z, p.1 (.inr (.inr z)) = 0 := by
  constructor
  · intro h z
    have hz : zLabel (.inr (.inr z)) ∈ (blankLabels (D:=D) (F:=F) (Z:=Z)) := by
      refine ⟨by simp [zLabel], ?_, ?_⟩ <;> intro w <;> simp [zLabel, Pi.single_apply]
    have hh : labelPairing (zLabel (.inr (.inr z))) p = 0 := h _ hz
    rwa [pairing_symm, pairing_z_right] at hh
  · intro h s hs
    change labelPairing s p = 0
    simp [labelPairing_apply, dotProduct, Fintype.sum_sum_type,
      hs.1, hs.2.1, hs.2.2, h]

variable {n : ℕ} {order : ClassicalWires D F Z ≃ Fin n}

theorem successful_input_complement_diary_zero (S : LegalSchedule order)
    (c : EvaporationClock n) (J : Finset (ClassicalWires D F Z))
    (hs : CoherentSuccess S c J) (v : BinaryLabel (ClassicalWires D F Z))
    (hv : v ∈ inputComplement (S.compiled c.val) (accessSet (order:=order) c J))
    (hb : v ∈ labelPairing.orthogonal blankLabels) :
    ∀ d : D, v.1 (.inl d) = 0 ∧ v.2 (.inl d) = 0 := by
  let p := labelPauli v
  have hp : p.binary = v := labelPauli_binary v
  have hr : rawPauli p = p := rfl
  have hafter : (pauliAfter (S.compiled c.val) (rawPauli p)).binary = wordBinary (S.compiled c.val) v := by
    rw [hr, ← wordBinary_actual, hp]
  have hblank : ∀ z : Z, p.x (.inr (.inr z)) = false := by
    intro z
    apply (bitValue_zero _).mp
    have hz := (blank_orthogonal_iff v).mp hb z
    simpa only [← hp, Pauli.binary] using hz
  have haccess : ∀ a ∈ accessSet (order:=order) c J,
      (pauliAfter (S.compiled c.val) (rawPauli p)).x a = false ∧
      (pauliAfter (S.compiled c.val) (rawPauli p)).z a = false := by
    intro a ha
    have hv' := hv a ha
    constructor
    · apply (bitValue_zero _).mp
      have he := congrFun (congrArg Prod.fst hafter) a
      exact he.trans hv'.1
    · apply (bitValue_zero _).mp
      have he := congrFun (congrArg Prod.snd hafter) a
      exact he.trans hv'.2
  have hd := successful_source_kernel_diary_trivial S c J hs p hblank haccess
  intro d
  have hx := congrFun (congrArg Prod.fst hp) (.inl d)
  have hz := congrFun (congrArg Prod.snd hp) (.inl d)
  constructor
  · rw [← hx]
    exact (bitValue_zero _).mpr (hd d).1
  · rw [← hz]
    exact (bitValue_zero _).mpr (hd d).2

/-- Actual source success supplies all applicability hypotheses of the
independent cleaning law; no cleanability or transport record is assumed. -/
theorem successful_diary_cleanable (S : LegalSchedule order)
    (c : EvaporationClock n) (J : Finset (ClassicalWires D F Z))
    (hs : CoherentSuccess S c J) (d : D) :
    xLabel (.inl d) ∈ inputAccess (S.compiled c.val) (accessSet (order:=order) c J) ⊔ blankLabels ∧
    zLabel (.inl d) ∈ inputAccess (S.compiled c.val) (accessSet (order:=order) c J) ⊔ blankLabels := by
  have hdual := cleanable_iff_annihilates_complement labelPairing pairing_nondegenerate pairing_refl
    (inputAccess (S.compiled c.val) (accessSet (order:=order) c J))
    (inputComplement (S.compiled c.val) (accessSet (order:=order) c J)) blankLabels
    (input_access_orthogonal _ _)
  constructor
  · apply (hdual (xLabel (.inl d))).mpr
    intro b hb
    exact (pairing_x_right b (.inl d)).trans
      ((successful_input_complement_diary_zero S c J hs b hb.1 hb.2 d).2)
  · apply (hdual (zLabel (.inl d))).mpr
    intro b hb
    exact (pairing_z_right b (.inl d)).trans
      ((successful_input_complement_diary_zero S c J hs b hb.1 hb.2 d).1)

theorem signed_cleaning_witness (word : List (CliffordGate (ClassicalWires D F Z)))
    (A : Finset (ClassicalWires D F Z)) (v : BinaryLabel (ClassicalWires D F Z))
    (hv : v ∈ inputAccess word A ⊔ blankLabels) :
    ∃ s ∈ (blankLabels (D:=D) (F:=F) (Z:=Z)),
      (pauliAfter word ((labelPauli v).multiply (blankPauli s))).binary ∈ supportedOn A := by
  obtain ⟨a, ha, s, hs, has⟩ := Submodule.mem_sup.mp hv
  have he : v + s = a := by
    rw [← has]
    apply Prod.ext <;> funext w <;>
      simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, CharTwo.add_cancel_right]
  refine ⟨s, hs, ?_⟩
  rw [← wordBinary_actual, Pauli.binary_multiply, labelPauli_binary, blankPauli_binary s hs, he]
  exact ha

/-- Actual signed logical representatives: each is the native physical
image of the original diary Pauli times an explicit blank-Z product. No
formation-Z or arbitrary sign is supplied by a cleanability record. -/
theorem successful_signed_logical_representatives (S : LegalSchedule order)
    (c : EvaporationClock n) (J : Finset (ClassicalWires D F Z))
    (hs : CoherentSuccess S c J) (d : D) :
    ∃ sx ∈ (blankLabels (D:=D) (F:=F) (Z:=Z)),
    ∃ sz ∈ (blankLabels (D:=D) (F:=F) (Z:=Z)),
      (pauliAfter (S.compiled c.val) ((labelPauli (xLabel (.inl d))).multiply (blankPauli sx))).binary ∈
        supportedOn (accessSet (order:=order) c J) ∧
      (pauliAfter (S.compiled c.val) ((labelPauli (zLabel (.inl d))).multiply (blankPauli sz))).binary ∈
        supportedOn (accessSet (order:=order) c J) := by
  have hd := successful_diary_cleanable S c J hs d
  obtain ⟨sx, hsx, hx⟩ := signed_cleaning_witness _ _ _ hd.1
  obtain ⟨sz, hsz, hz⟩ := signed_cleaning_witness _ _ _ hd.2
  exact ⟨sx, hsx, sz, hsz, hx, hz⟩

end SixBirdsBH.Decoding.PartialCut

#print axioms SixBirdsBH.Decoding.PartialCut.supported_orthogonal
#print axioms SixBirdsBH.Decoding.PartialCut.input_access_orthogonal
#print axioms SixBirdsBH.Decoding.PartialCut.successful_input_complement_diary_zero
#print axioms SixBirdsBH.Decoding.PartialCut.successful_diary_cleanable
#print axioms SixBirdsBH.Decoding.PartialCut.successful_signed_logical_representatives
#print axioms SixBirdsBH.Decoding.PartialCut.supported_pauli_matrix_return
