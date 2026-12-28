import SixBirdsBH.Recovery.PetzComponents.PauliCoset

noncomputable section
open scoped BigOperators Matrix Kronecker
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Prediction
open P2OriginalPauliCoset

namespace P2OriginalFiberCard

variable {D F Z : Type*} [Fintype D] [DecidableEq D]
  [Fintype F] [DecidableEq F] [Fintype Z] [DecidableEq Z]

def labelXor (s t : Z → Bool) : Z → Bool := fun z => s z ^^ t z

theorem labelXor_involution (s t : Z → Bool) : labelXor s (labelXor s t) = t := by
  funext z
  change (s z ^^ (s z ^^ t z)) = t z
  cases s z <;> cases t z <;> rfl

theorem labelXor_self (s : Z → Bool) : labelXor s s = fun _ => false := by
  funext z
  change (s z ^^ s z) = false
  cases s z <;> rfl

private theorem pauli_ext {W : Type*} (p q : Pauli W)
    (hr : p.phaseIndex = q.phaseIndex) (hx : p.x = q.x) (hz : p.z = q.z) : p = q := by
  cases p
  cases q
  simp_all

-- The phase equality is checked in the actual signed multiplication law.
-- The spectator-only right factor has zero X bits, so its crossing phase is 0.
theorem sourcePauli_multiply (p : Pauli D) (s t : Z → Bool) :
    (sourcePauli (F := F) p s).multiply (sourcePauli (F := F) (identityPauli D) t) =
      sourcePauli (F := F) p (labelXor s t) := by
  have hx : (sourcePauli (F := F) (identityPauli D) t).x = fun _ => false := by
    funext w
    rcases w with d | (f | z) <;> rfl
  have hf : (Finset.univ.filter (fun w =>
      (sourcePauli (F := F) p s).z w &&
        (sourcePauli (F := F) (identityPauli D) t).x w)) = ∅ := by
    ext w
    simp [hx]
  apply pauli_ext
  · apply Fin.ext
    simp only [Pauli.multiply, hf, Finset.card_empty, mul_zero, add_zero]
    simp [sourcePauli, Pauli.join, identityPauli, zPauli, phaseAdd]
  · funext w
    rcases w with d | (f | z) <;>
      simp [Pauli.multiply, sourcePauli, Pauli.join, identityPauli, zPauli, labelXor]
  · funext w
    rcases w with d | (f | z) <;>
      simp [Pauli.multiply, sourcePauli, Pauli.join, identityPauli, zPauli, labelXor]

theorem sourcePauli_matrix_product (p : Pauli D) (s t : Z → Bool) :
    (sourcePauli (F := F) p (labelXor s t)).matrix =
      (sourcePauli (F := F) p s).matrix *
        (sourcePauli (F := F) (identityPauli D) t).matrix := by
  rw [← Pauli.multiply_matrix, sourcePauli_multiply]

theorem source_identity_zero :
    (sourcePauli (F := F) (identityPauli D) (fun _ : Z => false)).matrix = 1 := by
  have hp : sourcePauli (F := F) (identityPauli D) (fun _ : Z => false) =
      identityPauli (ClassicalWires D F Z) := by
    apply pauli_ext
    · rfl
    · funext w
      rcases w with d | (f | z) <;> rfl
    · funext w
      rcases w with d | (f | z) <;> rfl
  rw [hp, identityPauli_matrix]

variable {n : ℕ} {order : ClassicalWires D F Z ≃ Fin n}

-- Exact matrix equality, including every sign, BEFORE taking binary labels.
theorem evolved_matrix_product (S : LegalSchedule order) (u : ℕ) (p : Pauli D)
    (s t : Z → Bool) :
    (evolvedPauli S u p (labelXor s t)).matrix =
      (evolvedPauli S u p s).matrix * (evolvedPauli S u (identityPauli D) t).matrix := by
  rw [← evolvedPauli_conjugation, ← evolvedPauli_conjugation, ← evolvedPauli_conjugation,
    sourcePauli_matrix_product]
  let U := S.cumulative u
  let A := (sourcePauli (F := F) p s).matrix
  let B := (sourcePauli (F := F) (identityPauli D) t).matrix
  have hu : Uᴴ * U = 1 := (S.cumulative_isClifford u).1
  change U * (A * B) * Uᴴ = (U * A * Uᴴ) * (U * B * Uᴴ)
  calc
    _ = U * A * (Uᴴ * U) * B * Uᴴ := by rw [hu]; noncomm_ring
    _ = _ := by noncomm_ring

theorem cut_matrix_product (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (p : Pauli D) (s t : Z → Bool) :
    (cutPauli S c J p (labelXor s t)).matrix =
      (cutPauli S c J p s).matrix * (cutPauli S c J (identityPauli D) t).matrix := by
  simp only [cutPauli, Pauli.relabel_matrix, ← relocate_mul]
  rw [evolved_matrix_product]

theorem cut_bits_xor (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (p : Pauli D) (s t : Z → Bool)
    (w : Selected (accessSet (order := order) c J) ⊕ Unselected (accessSet (order := order) c J)) :
    (cutPauli S c J p (labelXor s t)).x w =
        ((cutPauli S c J p s).x w ^^ (cutPauli S c J (identityPauli D) t).x w) ∧
      (cutPauli S c J p (labelXor s t)).z w =
        ((cutPauli S c J p s).z w ^^ (cutPauli S c J (identityPauli D) t).z w) := by
  have he : (cutPauli S c J p (labelXor s t)).matrix =
      ((cutPauli S c J p s).multiply (cutPauli S c J (identityPauli D) t)).matrix := by
    rw [Pauli.multiply_matrix, cut_matrix_product]
  obtain ⟨hx, hz⟩ := Pauli.bits_of_matrix_eq _ _ he
  exact ⟨congrFun hx w, congrFun hz w⟩

-- Once s0 survives, its inaccessible bits vanish; no group/linearity axiom is assumed.
theorem survival_translation (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (p : Pauli D) (s0 t : Z → Bool)
    (hs0 : (cutPauli S c J p s0).rightPart.TrivialBits) :
    (cutPauli S c J p (labelXor s0 t)).rightPart.TrivialBits ↔
      (cutPauli S c J (identityPauli D) t).rightPart.TrivialBits := by
  have hx : (cutPauli S c J p (labelXor s0 t)).rightPart.x =
      (cutPauli S c J (identityPauli D) t).rightPart.x := by
    funext b
    have he := (cut_bits_xor S c J p s0 t (.inr b)).1
    have hb : (cutPauli S c J p s0).x (.inr b) = false := hs0.1 b
    simpa only [hb, Bool.false_xor] using he
  have hz : (cutPauli S c J p (labelXor s0 t)).rightPart.z =
      (cutPauli S c J (identityPauli D) t).rightPart.z := by
    funext b
    have he := (cut_bits_xor S c J p s0 t (.inr b)).2
    have hb : (cutPauli S c J p s0).z (.inr b) = false := hs0.2 b
    simpa only [hb, Bool.false_xor] using he
  simp only [Pauli.TrivialBits, hx, hz]

def Survivor (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (p : Pauli D) :=
  {s : Z → Bool // (cutPauli S c J p s).rightPart.TrivialBits}

instance survivorFintype (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (p : Pauli D) : Fintype (Survivor S c J p) := by
  unfold Survivor
  infer_instance

-- The same XOR translation is an explicit inverse, not merely a cardinal claim.
def survivorEquiv (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (p : Pauli D)
    (s0 : Z → Bool) (hs0 : (cutPauli S c J p s0).rightPart.TrivialBits) :
    Survivor S c J (identityPauli D) ≃ Survivor S c J p where
  toFun t := ⟨labelXor s0 t.val, (survival_translation S c J p s0 t.val hs0).mpr t.property⟩
  invFun s := ⟨labelXor s0 s.val, (survival_translation S c J p s0 (labelXor s0 s.val) hs0).mp
    (by simpa only [labelXor_involution] using s.property)⟩
  left_inv t := by apply Subtype.ext; exact labelXor_involution s0 t.val
  right_inv s := by apply Subtype.ext; exact labelXor_involution s0 s.val

theorem nonempty_fiber_card (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (p : Pauli D)
    (s0 : Z → Bool) (hs0 : (cutPauli S c J p s0).rightPart.TrivialBits) :
    Fintype.card (Survivor S c J p) = Fintype.card (Survivor S c J (identityPauli D)) :=
  (Fintype.card_congr (survivorEquiv S c J p s0 hs0)).symm

theorem cut_identity_zero_matrix (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) :
    (cutPauli S c J (identityPauli D) (fun _ : Z => false)).matrix = 1 := by
  rw [cutPauli, Pauli.relabel_matrix, ← evolvedPauli_conjugation, source_identity_zero,
    Matrix.mul_one]
  have hu : S.cumulative c.val * (S.cumulative c.val)ᴴ = 1 :=
    mul_eq_one_comm.mp (S.cumulative_isClifford c.val).1
  rw [hu, relocate_one]

theorem zero_survives (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) :
    (cutPauli S c J (identityPauli D) (fun _ : Z => false)).rightPart.TrivialBits := by
  have he : (cutPauli S c J (identityPauli D) (fun _ : Z => false)).matrix =
      (identityPauli (Selected (accessSet (order := order) c J) ⊕
        Unselected (accessSet (order := order) c J))).matrix := by
    rw [cut_identity_zero_matrix, identityPauli_matrix]
  obtain ⟨hx, hz⟩ := Pauli.bits_of_matrix_eq _ _ he
  exact ⟨fun b => congrFun hx (.inr b), fun b => congrFun hz (.inr b)⟩

theorem identity_fiber_card_pos (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) :
    0 < Fintype.card (Survivor S c J (identityPauli D)) := by
  exact Fintype.card_pos_iff.mpr ⟨⟨fun _ => false, zero_survives S c J⟩⟩

-- Actual signed accessible multiplication, with all three discarded factors I.
theorem accessible_matrix_product (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (p : Pauli D) (s t : Z → Bool)
    (hs : (cutPauli S c J p s).rightPart.TrivialBits)
    (ht : (cutPauli S c J (identityPauli D) t).rightPart.TrivialBits) :
    (cutPauli S c J p (labelXor s t)).leftPart.matrix =
      (cutPauli S c J p s).leftPart.matrix * (cutPauli S c J (identityPauli D) t).leftPart.matrix := by
  have hst := (survival_translation S c J p s t hs).mpr ht
  have he := congrArg (relocate (sumBasisEquiv
    (Selected (accessSet (order := order) c J)) (Unselected (accessSet (order := order) c J))))
    (cut_matrix_product S c J p s t)
  rw [relocate_mul, Pauli.split_matrix, Pauli.split_matrix, Pauli.split_matrix,
    rightPauli_identity _ hst, rightPauli_identity _ hs, rightPauli_identity _ ht,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul] at he
  ext a b
  let z := zeroWord (Unselected (accessSet (order := order) c J))
  have hv := congrArg (fun M => M (a, z) (b, z)) he
  simpa only [Matrix.kronecker_apply, Matrix.one_apply, if_pos rfl, ite_true, mul_one] using hv

end P2OriginalFiberCard

#print axioms P2OriginalFiberCard.labelXor
#print axioms P2OriginalFiberCard.labelXor_involution
#print axioms P2OriginalFiberCard.labelXor_self
#print axioms P2OriginalFiberCard.sourcePauli_multiply
#print axioms P2OriginalFiberCard.sourcePauli_matrix_product
#print axioms P2OriginalFiberCard.source_identity_zero
#print axioms P2OriginalFiberCard.evolved_matrix_product
#print axioms P2OriginalFiberCard.cut_matrix_product
#print axioms P2OriginalFiberCard.cut_bits_xor
#print axioms P2OriginalFiberCard.survival_translation
#print axioms P2OriginalFiberCard.Survivor
#print axioms P2OriginalFiberCard.survivorFintype
#print axioms P2OriginalFiberCard.survivorEquiv
#print axioms P2OriginalFiberCard.nonempty_fiber_card
#print axioms P2OriginalFiberCard.cut_identity_zero_matrix
#print axioms P2OriginalFiberCard.zero_survives
#print axioms P2OriginalFiberCard.identity_fiber_card_pos
#print axioms P2OriginalFiberCard.accessible_matrix_product
