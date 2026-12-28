import SixBirdsBH.Certificates.ExactNativeMatrix.Vacuum

noncomputable section
open scoped BigOperators Matrix Kronecker
namespace SixBirdsBH.Certificates.ExactNativeMatrix
open SixBirdsQGGR SixBirdsQGGR.Certificate SixBirdsBH.Evaporation SixBirdsBH.Decoding
open SixBirdsBH.Decoding.LiteralNative SixBirdsBH.Decoding.LiteralChart SixBirdsBH.Certificates.NativeVacuum
set_option maxHeartbeats 2600000

/-- Structural gate data, with the CX typing proof erased only by proof
irrelevance. No matrix equivalence or source response is compared here. -/
def gateCode {W : Type*} : CliffordGate W → (SingleClifford × W) ⊕ (W × W)
  | .single g q => .inl (g,q)
  | .cx c t _ => .inr (c,t)

theorem gate_code_injective {W : Type*} : Function.Injective (@gateCode W) := by
  intro g h he
  cases g <;> cases h <;> simp_all [gateCode]

def literalWordCheck {W : Type*} [DecidableEq W]
    (word expected : List (CliffordGate W)) : Bool :=
  decide (word.map gateCode=expected.map gateCode)

theorem literal_word_check_sound {W : Type*} [DecidableEq W]
    (word expected : List (CliffordGate W)) (h : literalWordCheck word expected=true) : word=expected := by
  exact (List.map_injective_iff.mpr gate_code_injective) (of_decide_eq_true h)

abbrev NumericWord (a : ℕ) := List (CliffordGate (Fin (a+1)))

def numericKickbackWord {a : ℕ} (p : Pauli (Fin a)) : NumericWord a :=
  (orderedKickback p (List.finRange a)).map (CliffordGate.map (localNumericChart a).toEmbedding)
def numericSwapWord {a : ℕ} (p q : Pauli (Fin a)) : NumericWord a :=
  (orderedSwap p q (List.finRange a)).map (CliffordGate.map (localNumericChart a).toEmbedding)

/-- The supplied NUMERIC word itself, with its physical LOW/fresh HIGH vacuum
input. A checker must identify this word, not another equivalent ideal gate. -/
def suppliedNumericVacuumMatrix {a : ℕ} (word : NumericWord a) :
    CMatrix (Fin (2^(a+1))) (Fin (2^a)) :=
  fun i j => cliffordCircuitMatrix word (lowBasis (a+1) i)
    (wireBasisEquiv (localNumericChart a) (vacuumInput (lowBasis a j)))

def interpretedSparse {m n : ℕ} (data : SparseData) : ExactMatrix m n :=
  fun i j => entryLookup data.entries i.val j.val

/-- Ordinary typed SparseData.matrix in the independently checked dimensions. -/
def shapedSparseMatrix {m n : ℕ} (data : SparseData) (hr : data.rows=m) (hc : data.columns=n) :
    CMatrix (Fin m) (Fin n) :=
  fun i j => data.matrix ⟨i.val,by rw [hr];exact i.isLt⟩ ⟨j.val,by rw [hc];exact j.isLt⟩

theorem interpreted_sparse_value {m n : ℕ} (data : SparseData) (hr : data.rows=m) (hc : data.columns=n) :
    (interpretedSparse (m:=m) (n:=n) data).value=shapedSparseMatrix data hr hc := rfl

/-- All four rational coordinates are compared at EVERY typed coordinate;
entryLookup supplies exact ZERO at every omitted sparse coordinate. -/
def sparseKickbackCheck {a : ℕ} (data : SparseData) (word : NumericWord a) (p : Pauli (Fin a)) : Bool :=
  decide (data.rows=2^(a+1) ∧ data.columns=2^a ∧ data.Valid) &&
    literalWordCheck word (numericKickbackWord p) &&
    ExactMatrix.equal? (interpretedSparse data) (kickbackExact p)

def sparseSwapCheck {a : ℕ} (data : SparseData) (word : NumericWord a) (p q : Pauli (Fin a)) : Bool :=
  decide (data.rows=2^(a+1) ∧ data.columns=2^a ∧ data.Valid) &&
    literalWordCheck word (numericSwapWord p q) &&
    ExactMatrix.equal? (interpretedSparse data) (swapExact p q)

/-- Full matrix equality to the SAME actual supplied circuit. The premise is
an executable finite coefficient/word/shape check, not the desired equation. -/
theorem sparse_kickback_sound {a : ℕ} (data : SparseData) (word : NumericWord a) (p : Pauli (Fin a))
    (h : sparseKickbackCheck data word p=true) :
    ∃ (hr : data.rows=2^(a+1)) (hc : data.columns=2^a),data.Valid ∧
      shapedSparseMatrix data hr hc=suppliedNumericVacuumMatrix word := by
  have hh : decide (data.rows=2^(a+1) ∧ data.columns=2^a ∧ data.Valid)=true ∧
      literalWordCheck word (numericKickbackWord p)=true ∧
      ExactMatrix.equal? (interpretedSparse data) (kickbackExact p)=true := by
    simpa only [sparseKickbackCheck,Bool.and_eq_true,and_assoc] using h
  obtain ⟨hd,hw,he⟩:=hh
  obtain ⟨hr,hc,hv⟩:=of_decide_eq_true hd
  have hm:=ExactMatrix.equal_sound he
  rw [interpreted_sparse_value data hr hc] at hm
  have hl : (kickbackExact p).value=suppliedNumericVacuumMatrix (numericKickbackWord p) := by
    exact kickback_exact_value p (List.finRange a) (List.nodup_finRange _) (by ext q;simp)
  have hw':=literal_word_check_sound _ _ hw
  exact ⟨hr,hc,hv,hm.trans (hl.trans (congrArg suppliedNumericVacuumMatrix hw').symm)⟩

theorem sparse_swap_sound {a : ℕ} (data : SparseData) (word : NumericWord a) (p q : Pauli (Fin a))
    (h : sparseSwapCheck data word p q=true) :
    ∃ (hr : data.rows=2^(a+1)) (hc : data.columns=2^a),data.Valid ∧
      shapedSparseMatrix data hr hc=suppliedNumericVacuumMatrix word := by
  have hh : decide (data.rows=2^(a+1) ∧ data.columns=2^a ∧ data.Valid)=true ∧
      literalWordCheck word (numericSwapWord p q)=true ∧
      ExactMatrix.equal? (interpretedSparse data) (swapExact p q)=true := by
    simpa only [sparseSwapCheck,Bool.and_eq_true,and_assoc] using h
  obtain ⟨hd,hw,he⟩:=hh
  obtain ⟨hr,hc,hv⟩:=of_decide_eq_true hd
  have hm:=ExactMatrix.equal_sound he
  rw [interpreted_sparse_value data hr hc] at hm
  have hl : (swapExact p q).value=suppliedNumericVacuumMatrix (numericSwapWord p q) := by
    exact swap_exact_value p q (List.finRange a) (List.nodup_finRange _) (by ext i;simp)
  have hw':=literal_word_check_sound _ _ hw
  exact ⟨hr,hc,hv,hm.trans (hl.trans (congrArg suppliedNumericVacuumMatrix hw').symm)⟩

/-- Omitted coordinates of the claimed sparse field must REALLY be zero in
the actual literal word; successful listed entries alone do not suffice. -/
theorem sparse_swap_missing_zero {a : ℕ} (data : SparseData) (word : NumericWord a)
    (p q : Pauli (Fin a)) (h : sparseSwapCheck data word p q=true)
    (i : Fin (2^(a+1))) (j : Fin (2^a))
    (hmissing : ∀ e∈data.entries,¬(e.row=i.val ∧ e.column=j.val)) :
    suppliedNumericVacuumMatrix word i j=0 := by
  obtain ⟨hr,hc,hv,he⟩:=sparse_swap_sound data word p q h
  have hm:=data.matrix_missing ⟨i.val,by rw [hr];exact i.isLt⟩
    ⟨j.val,by rw [hc];exact j.isLt⟩ hmissing
  change shapedSparseMatrix data hr hc i j=0 at hm
  rw [he] at hm
  exact hm

#print axioms gate_code_injective
#print axioms literal_word_check_sound
#print axioms interpreted_sparse_value
#print axioms sparse_kickback_sound
#print axioms sparse_swap_sound
#print axioms sparse_swap_missing_zero
end SixBirdsBH.Certificates.ExactNativeMatrix
