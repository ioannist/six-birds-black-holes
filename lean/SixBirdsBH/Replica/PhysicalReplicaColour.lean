import SixBirdsBH.Replica.PhysicalSYKSource
import SixBirdsBH.Replica.PhysicalCycles

/-! The two physical endpoint labels are retained by a replica fold.
The relabelling acts on the observed bank and leaves the complementary
bank at its original copy label. -/
noncomputable section
open Matrix Finset SixBirdsQGGR SixBirdsBH.Evaporation
open scoped BigOperators Matrix Kronecker

namespace SixBirdsBH.Replica

def physicalBankPlaced {A : Type*} [DecidableEq A] {r : ℕ} (a : Fin r) (M : Matrix A A ℂ) :
    Matrix (Fin r → A) (Fin r → A) ℂ :=
  fun x y => ∏ i : Fin r, (if i = a then M else 1) (x i) (y i)

theorem physical_bank_placed_permute {A : Type*} [DecidableEq A] {r : ℕ}
    (γ : Equiv.Perm (Fin r)) (a : Fin r) (M : Matrix A A ℂ) (x y : Fin r → A) :
    physicalBankPlaced a M (x ∘ γ) (y ∘ γ) = physicalBankPlaced (γ a) M x y := by
  unfold physicalBankPlaced
  calc
    _ = ∏ i : Fin r, (if γ i = γ a then M else 1) (x (γ i)) (y (γ i)) := by
      simp
    _ = _ := Equiv.prod_comp γ (fun i => (if i = γ a then M else 1) (x i) (y i))

def physicalColouredPlacement {A B : Type*} [DecidableEq A] [DecidableEq B] {r : ℕ}
    (a b : Fin r) (M : Matrix A A ℂ) (N : Matrix B B ℂ) :
    Matrix (Fin r → A × B) (Fin r → A × B) ℂ :=
  fun x y => physicalBankPlaced a M (fun i => (x i).1) (fun i => (y i).1) *
    physicalBankPlaced b N (fun i => (x i).2) (fun i => (y i).2)

theorem physical_colour_fold {A B : Type*} [DecidableEq A] [DecidableEq B] {r : ℕ}
    (a b : Fin r) (M : Matrix A A ℂ) (N : Matrix B B ℂ) :
    (physicalColouredPlacement a b M N).submatrix (physicalPartialCycle A B r) (physicalPartialCycle A B r) =
      physicalColouredPlacement (finRotate r a) b M N := by
  ext x y
  unfold physicalColouredPlacement
  change (physicalBankPlaced a M ((fun i => (x i).1) ∘ finRotate r) ((fun i => (y i).1) ∘ finRotate r)) *
    physicalBankPlaced b N (fun i => (x i).2) (fun i => (y i).2) = _
  rw [physical_bank_placed_permute]

private theorem physical_bank_one {A : Type*} [DecidableEq A] {r : ℕ} (a : Fin r) (x y : Fin r → A) :
    physicalBankPlaced a (1 : Matrix A A ℂ) x y = if x = y then 1 else 0 := by
  unfold physicalBankPlaced
  simp only [ite_self, Matrix.one_apply]
  by_cases h : x = y
  · simp [h]
  · obtain ⟨i,hi⟩ : ∃ i, x i ≠ y i := Function.ne_iff.mp h
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi), if_neg h]

theorem physical_colour_left_independent_of_complement_slot {A B : Type*}
    [DecidableEq A] [DecidableEq B] {r : ℕ} (a b c : Fin r) (M : Matrix A A ℂ) :
    physicalColouredPlacement a b M (1 : Matrix B B ℂ) = physicalColouredPlacement a c M 1 := by
  ext x y
  simp only [physicalColouredPlacement, physical_bank_one]

theorem physical_colour_right_independent_of_observed_slot {A B : Type*}
    [DecidableEq A] [DecidableEq B] {r : ℕ} (a b c : Fin r) (N : Matrix B B ℂ) :
    physicalColouredPlacement a c (1 : Matrix A A ℂ) N = physicalColouredPlacement b c 1 N := by
  ext x y
  simp only [physicalColouredPlacement, physical_bank_one]

#print axioms physical_colour_fold
#print axioms physical_colour_left_independent_of_complement_slot
#print axioms physical_colour_right_independent_of_observed_slot

variable {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] {r : ℕ}

private theorem physical_colour_tensor (a b : Fin r) (M : Matrix A A ℂ) (N : Matrix B B ℂ) :
    physicalColouredPlacement a b M N = FiniteTensor.matrix
      (ι := fun _ => A × B) (κ := fun _ => A × B)
      (fun i => (if i=a then M else 1) ⊗ₖ (if i=b then N else 1)) := by
  ext x y
  simp only [physicalColouredPlacement, physicalBankPlaced, FiniteTensor.matrix_apply]
  rw [← Finset.prod_mul_distrib]
  rfl

private abbrev PhysicalColourFactor (A B : Type*) (r : ℕ) :=
  (Fin r × Matrix A A ℂ) × (Fin r × Matrix B B ℂ)

def physicalColourWord (l : List (PhysicalColourFactor A B r)) :
    Matrix (Fin r → A × B) (Fin r → A × B) ℂ :=
  (l.map (fun p => physicalColouredPlacement p.1.1 p.2.1 p.1.2 p.2.2)).prod

private theorem physical_colour_word_tensor (l : List (PhysicalColourFactor A B r)) :
    physicalColourWord l = FiniteTensor.matrix
      (ι := fun _ : Fin r => A × B) (κ := fun _ => A × B)
      (fun i => (l.map (fun p => if i=p.1.1 then p.1.2 else 1)).prod ⊗ₖ
        (l.map (fun p => if i=p.2.1 then p.2.2 else 1)).prod) := by
  induction l with
  | nil => simp [physicalColourWord, Matrix.one_kronecker_one, FiniteTensor.matrix_one]
  | cons p l ih =>
    change physicalColouredPlacement p.1.1 p.2.1 p.1.2 p.2.2 * physicalColourWord l = _
    rw [physical_colour_tensor, ih, ← FiniteTensor.matrix_mul]
    congr 1
    funext i
    simp only [List.map_cons, List.prod_cons, Matrix.mul_kronecker_mul]

/-- Every word of physical coloured placements reduces its full trace
to the product of the original ordered local traces in the actual bank
and copy slots. This keeps the closure test at each separate endpoint. -/
theorem physical_colour_word_trace (l : List (PhysicalColourFactor A B r)) :
    (physicalColourWord l).trace = ∏ i : Fin r,
      (l.map (fun p : PhysicalColourFactor A B r => if i=p.1.1 then p.1.2 else 1)).prod.trace *
        (l.map (fun p : PhysicalColourFactor A B r => if i=p.2.1 then p.2.2 else 1)).prod.trace := by
  rw [physical_colour_word_tensor, FiniteTensor.trace_matrix]
  simp_rw [Matrix.trace_kronecker]

theorem physical_colour_placements_commute (a b c d : Fin r)
    (M M' : Matrix A A ℂ) (N N' : Matrix B B ℂ)
    (hM : a=c → Commute M M') (hN : b=d → Commute N N') :
    Commute (physicalColouredPlacement a b M N) (physicalColouredPlacement c d M' N') := by
  show physicalColouredPlacement a b M N * physicalColouredPlacement c d M' N' =
    physicalColouredPlacement c d M' N' * physicalColouredPlacement a b M N
  simp only [physical_colour_tensor, ← FiniteTensor.matrix_mul, ← Matrix.mul_kronecker_mul]
  congr 1
  funext i
  have hl : (if i=a then M else 1) * (if i=c then M' else 1) =
      (if i=c then M' else 1) * (if i=a then M else 1) := by
    by_cases ha : i=a
    · by_cases hc : i=c
      · simpa only [if_pos ha, if_pos hc] using (hM (ha.symm.trans hc)).eq
      · rw [if_pos ha, if_neg hc, mul_one, one_mul]
    · by_cases hc : i=c
      · rw [if_neg ha, if_pos hc, one_mul, mul_one]
      · rw [if_neg ha, if_neg hc]
  have hr : (if i=b then N else 1) * (if i=d then N' else 1) =
      (if i=d then N' else 1) * (if i=b then N else 1) := by
    by_cases hb : i=b
    · by_cases hd : i=d
      · simpa only [if_pos hb, if_pos hd] using (hN (hb.symm.trans hd)).eq
      · rw [if_pos hb, if_neg hd, mul_one, one_mul]
    · by_cases hd : i=d
      · rw [if_neg hb, if_pos hd, one_mul, mul_one]
      · rw [if_neg hb, if_neg hd]
  rw [hl, hr]

#print axioms physical_colour_word_trace
#print axioms physical_colour_placements_commute

abbrev PhysicalSYKPlacement (n m r : ℕ) := Fin r × Fin r × physicalSYKLabels n m

def physicalSYKPlacementFactor {n m r : ℕ} :
    PhysicalSYKPlacement n m r → PhysicalColourFactor (Basis (Fin n)) (Basis (Fin m)) r
  | (a,b,.inl s) => ((a,majoranaSupportMatrix s),(b,1))
  | (a,b,.inr (.inl t)) => ((a,1),(b,majoranaSupportMatrix t))
  | (a,b,.inr (.inr (s,t))) => ((a,majoranaSupportMatrix s),(b,majoranaSupportMatrix t))

def physicalSYKObservedLetters {n m r : ℕ} (i : Fin r) :
    PhysicalSYKPlacement n m r → List (MajoranaLabel n)
  | (a,_,.inl s) => if i=a then majoranaSupportWord s else []
  | (_,_,.inr (.inl _)) => []
  | (a,_,.inr (.inr (s,_))) => if i=a then majoranaSupportWord s else []

def physicalSYKComplementaryLetters {n m r : ℕ} (i : Fin r) :
    PhysicalSYKPlacement n m r → List (MajoranaLabel m)
  | (_,_,.inl _) => []
  | (_,b,.inr (.inl t)) => if i=b then majoranaSupportWord t else []
  | (_,b,.inr (.inr (_,t))) => if i=b then majoranaSupportWord t else []

private theorem physical_syk_observed_word {n m r : ℕ} (i : Fin r) (l : List (PhysicalSYKPlacement n m r)) :
    (l.map (fun p => let q := physicalSYKPlacementFactor p; if i=q.1.1 then q.1.2 else 1)).prod =
      majoranaWord (l.flatMap (physicalSYKObservedLetters i)) := by
  induction l with
  | nil => simp [majoranaWord]
  | cons p l ih =>
    simp only [List.map_cons, List.prod_cons, List.flatMap_cons, majorana_word_append, ih]
    congr 1
    have hnil : majoranaWord ([] : List (MajoranaLabel n)) = 1 := rfl
    rcases p with ⟨a,b,s | s | ⟨s,t⟩⟩ <;>
      by_cases h : i=a <;> simp [physicalSYKPlacementFactor, physicalSYKObservedLetters, majoranaSupportMatrix,
        h, hnil]

private theorem physical_syk_complementary_word {n m r : ℕ} (i : Fin r) (l : List (PhysicalSYKPlacement n m r)) :
    (l.map (fun p => let q := physicalSYKPlacementFactor p; if i=q.2.1 then q.2.2 else 1)).prod =
      majoranaWord (l.flatMap (physicalSYKComplementaryLetters i)) := by
  induction l with
  | nil => simp [majoranaWord]
  | cons p l ih =>
    simp only [List.map_cons, List.prod_cons, List.flatMap_cons, majorana_word_append, ih]
    congr 1
    have hnil : majoranaWord ([] : List (MajoranaLabel m)) = 1 := rfl
    rcases p with ⟨a,b,s | s | ⟨s,t⟩⟩ <;>
      by_cases h : i=b <;> simp [physicalSYKPlacementFactor, physicalSYKComplementaryLetters, majoranaSupportMatrix,
        h, hnil]

theorem physical_syk_coloured_word_trace {n m r : ℕ} (l : List (PhysicalSYKPlacement n m r)) :
    (physicalColourWord (l.map physicalSYKPlacementFactor)).trace =
      ∏ i : Fin r, (majoranaWord (l.flatMap (physicalSYKObservedLetters i))).trace *
        (majoranaWord (l.flatMap (physicalSYKComplementaryLetters i))).trace := by
  rw [physical_colour_word_trace]
  simp only [List.map_map]
  apply Finset.prod_congr rfl
  intro i _
  change ((l.map (fun p => let q := physicalSYKPlacementFactor p; if i=q.1.1 then q.1.2 else 1)).prod.trace *
    (l.map (fun p => let q := physicalSYKPlacementFactor p; if i=q.2.1 then q.2.2 else 1)).prod.trace) = _
  rw [physical_syk_observed_word, physical_syk_complementary_word]

private theorem physical_syk_observed_letters_even {n m r : ℕ} (i : Fin r)
    (l : List (PhysicalSYKPlacement n m r)) : Even (l.flatMap (physicalSYKObservedLetters i)).length := by
  induction l with
  | nil => simp
  | cons p l ih =>
    simp only [List.flatMap_cons, List.length_append]
    apply Even.add _ ih
    rcases p with ⟨a,b,s | s | ⟨s,t⟩⟩ <;>
      by_cases h : i=a <;> simp [physicalSYKObservedLetters, h, majorana_support_word_length] <;> decide

private theorem physical_syk_complementary_letters_even {n m r : ℕ} (i : Fin r)
    (l : List (PhysicalSYKPlacement n m r)) : Even (l.flatMap (physicalSYKComplementaryLetters i)).length := by
  induction l with
  | nil => simp
  | cons p l ih =>
    simp only [List.flatMap_cons, List.length_append]
    apply Even.add _ ih
    rcases p with ⟨a,b,s | s | ⟨s,t⟩⟩ <;>
      by_cases h : i=b <;> simp [physicalSYKComplementaryLetters, h, majorana_support_word_length] <;> decide

/-- Failure of either endpoint's Clifford support closure makes the
actual full sewn trace zero. The test allows repeated supports. -/
theorem physical_syk_coloured_trace_zero {n m r : ℕ} (l : List (PhysicalSYKPlacement n m r)) (i : Fin r)
    (h : (∃ a, Odd ((l.flatMap (physicalSYKObservedLetters i)).count a)) ∨
      (∃ a, Odd ((l.flatMap (physicalSYKComplementaryLetters i)).count a))) :
    (physicalColourWord (l.map physicalSYKPlacementFactor)).trace = 0 := by
  rw [physical_syk_coloured_word_trace]
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  rcases h with ⟨a,ha⟩ | ⟨a,ha⟩
  · rw [majorana_even_word_trace_zero_of_odd_count _ a (physical_syk_observed_letters_even i l) ha, zero_mul]
  · rw [majorana_even_word_trace_zero_of_odd_count _ a (physical_syk_complementary_letters_even i l) ha, mul_zero]

#print axioms physical_syk_coloured_word_trace
#print axioms physical_syk_coloured_trace_zero

private theorem physical_colour_isometry (a b : Fin r) (M : Matrix A A ℂ) (N : Matrix B B ℂ)
    (hM : Mᴴ*M = 1) (hN : Nᴴ*N = 1) :
    (physicalColouredPlacement a b M N)ᴴ * physicalColouredPlacement a b M N = 1 := by
  have hl (i : Fin r) : (if i=a then M else 1)ᴴ * (if i=a then M else 1) = 1 := by
    split_ifs <;> simp [hM]
  have hr (i : Fin r) : (if i=b then N else 1)ᴴ * (if i=b then N else 1) = 1 := by
    split_ifs <;> simp [hN]
  simp only [physical_colour_tensor, ← FiniteTensor.matrix_conjTranspose, ← FiniteTensor.matrix_mul,
    Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hl, hr, Matrix.one_kronecker_one]
  exact FiniteTensor.matrix_one

private theorem physical_colour_adjoint (a b : Fin r) (M : Matrix A A ℂ) (N : Matrix B B ℂ) :
    (physicalColouredPlacement a b M N)ᴴ = physicalColouredPlacement a b Mᴴ Nᴴ := by
  simp only [physical_colour_tensor, ← FiniteTensor.matrix_conjTranspose, Matrix.conjTranspose_kronecker]
  congr 1
  funext i
  have hM : (if i=a then M else 1)ᴴ = if i=a then Mᴴ else 1 := by split <;> simp
  have hN : (if i=b then N else 1)ᴴ = if i=b then Nᴴ else 1 := by split <;> simp
  rw [hM,hN]

private theorem physical_bank_neg (a : Fin r) (M : Matrix A A ℂ) (x y : Fin r → A) :
    physicalBankPlaced a (-M) x y = -(physicalBankPlaced a M x y) := by
  unfold physicalBankPlaced
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ a), ← Finset.prod_erase_mul _ _ (Finset.mem_univ a)]
  rw [if_pos rfl, if_pos rfl, Matrix.neg_apply, mul_neg]
  congr 2
  apply Finset.prod_congr rfl
  intro i hi
  simp [(Finset.mem_erase.mp hi).1]

private theorem physical_colour_neg_neg (a b : Fin r) (M : Matrix A A ℂ) (N : Matrix B B ℂ) :
    physicalColouredPlacement a b (-M) (-N) = physicalColouredPlacement a b M N := by
  ext x y
  simp only [physicalColouredPlacement, physical_bank_neg, neg_mul_neg]

def physicalSYKPlacedOperator {n m r : ℕ} (p : PhysicalSYKPlacement n m r) :
    Matrix (Fin r → PhysicalSYKBasis n m) (Fin r → PhysicalSYKBasis n m) ℂ :=
  let q := physicalSYKPlacementFactor p
  physicalColouredPlacement q.1.1 q.2.1 q.1.2 q.2.2

theorem physical_syk_placed_isometry {n m r : ℕ} (p : PhysicalSYKPlacement n m r) :
    (physicalSYKPlacedOperator p)ᴴ * physicalSYKPlacedOperator p = 1 := by
  have hi {n k : ℕ} (s : MajoranaSupport n k) :
      (majoranaSupportMatrix s)ᴴ * majoranaSupportMatrix s = 1 := majorana_word_isometry _
  rcases p with ⟨a,b,s | s | ⟨s,t⟩⟩ <;> simp only [physicalSYKPlacedOperator, physicalSYKPlacementFactor]
  · exact physical_colour_isometry a b (majoranaSupportMatrix s) _ (hi s) (by simp)
  · exact physical_colour_isometry a b _ (majoranaSupportMatrix s) (by simp) (hi s)
  · exact physical_colour_isometry a b (majoranaSupportMatrix s) (majoranaSupportMatrix t) (hi s) (hi t)

set_option maxHeartbeats 1000000 in
theorem physical_syk_placed_square {n m r : ℕ} (p : PhysicalSYKPlacement n m r) :
    physicalSYKPlacedOperator p * physicalSYKPlacedOperator p = 1 := by
  have hfour {n : ℕ} (s : MajoranaSupport n 4) :
      (majoranaSupportMatrix s)ᴴ = majoranaSupportMatrix s :=
    majorana_quartic_hermitian _ (majorana_support_word_nodup s) (majorana_support_word_length s)
  have htwo {n : ℕ} (s : MajoranaSupport n 2) :
      (majoranaSupportMatrix s)ᴴ = -majoranaSupportMatrix s :=
    majorana_bilinear_skew _ (majorana_support_word_nodup s) (majorana_support_word_length s)
  have hself : (physicalSYKPlacedOperator p)ᴴ = physicalSYKPlacedOperator p := by
    rcases p with ⟨a,b,s | s | ⟨s,t⟩⟩ <;>
      simp only [physicalSYKPlacedOperator, physicalSYKPlacementFactor, physical_colour_adjoint,
        hfour, htwo, Matrix.conjTranspose_one, physical_colour_neg_neg]
  nth_rw 1 [← hself]
  exact physical_syk_placed_isometry p

/-- In the matched-colour part of the Gaussian pairing expansion,
commuting occurrences can be brought together in their actual paired
order. The monomial in each pair is a physical involution. -/
theorem physical_syk_matched_commuting_trace {n m r : ℕ} (l pairs : List (PhysicalSYKPlacement n m r))
    (hp : List.Perm l (pairs.flatMap fun p => [p,p]))
    (hc : (l.map physicalSYKPlacedOperator).Pairwise Commute) :
    (physicalColourWord (l.map physicalSYKPlacementFactor)).trace =
      Fintype.card (Fin r → PhysicalSYKBasis n m) := by
  unfold physicalColourWord
  rw [List.map_map]
  change ((l.map physicalSYKPlacedOperator).prod).trace = _
  rw [(hp.map physicalSYKPlacedOperator).prod_eq' hc]
  have he : (((pairs.flatMap fun p => [p,p]).map physicalSYKPlacedOperator).prod) = 1 := by
    clear hp hc l
    induction pairs with
    | nil => simp
    | cons p l ih =>
      simp only [List.flatMap_cons, List.map_append, List.map_cons, List.map_nil, List.prod_append,
        List.prod_cons, List.prod_nil, mul_one]
      rw [physical_syk_placed_square, ih, one_mul]
  rw [he, Matrix.trace_one]

#print axioms physical_syk_placed_square
#print axioms physical_syk_matched_commuting_trace

/-- Two source words whose active local supports are disjoint at every
occupied endpoint commute as full placed operators. -/
theorem physical_syk_placed_disjoint_commute {n m r : ℕ} (p q : PhysicalSYKPlacement n m r)
    (hA : ∀ i j, j ∈ physicalSYKObservedLetters i p → j ∉ physicalSYKObservedLetters i q)
    (hB : ∀ i j, j ∈ physicalSYKComplementaryLetters i p → j ∉ physicalSYKComplementaryLetters i q) :
    Commute (physicalSYKPlacedOperator p) (physicalSYKPlacedOperator q) := by
  let u := physicalSYKPlacementFactor p
  let v := physicalSYKPlacementFactor q
  change Commute (physicalColouredPlacement u.1.1 u.2.1 u.1.2 u.2.2)
    (physicalColouredPlacement v.1.1 v.2.1 v.1.2 v.2.2)
  apply physical_colour_placements_commute
  · intro h
    let i := u.1.1
    have hp := physical_syk_observed_word i [p]
    have hq := physical_syk_observed_word i [q]
    have he := physical_syk_observed_letters_even i [q]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      List.flatMap_cons, List.flatMap_nil, List.append_nil] at hp hq he
    change (if i=u.1.1 then u.1.2 else 1) = _ at hp
    change (if i=v.1.1 then v.1.2 else 1) = _ at hq
    rw [if_pos rfl] at hp
    rw [if_pos h] at hq
    rw [hp,hq]
    exact majorana_disjoint_even_commute _ _ (hA i) he
  · intro h
    let i := u.2.1
    have hp := physical_syk_complementary_word i [p]
    have hq := physical_syk_complementary_word i [q]
    have he := physical_syk_complementary_letters_even i [q]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      List.flatMap_cons, List.flatMap_nil, List.append_nil] at hp hq he
    change (if i=u.2.1 then u.2.2 else 1) = _ at hp
    change (if i=v.2.1 then v.2.2 else 1) = _ at hq
    rw [if_pos rfl] at hp
    rw [if_pos h] at hq
    rw [hp,hq]
    exact majorana_disjoint_even_commute _ _ (hB i) he

#print axioms physical_syk_placed_disjoint_commute

private theorem physical_colour_mul_same (a b : Fin r)
    (M P : Matrix A A ℂ) (N Q : Matrix B B ℂ) :
    physicalColouredPlacement a b M N * physicalColouredPlacement a b P Q =
      physicalColouredPlacement a b (M*P) (N*Q) := by
  simp only [physical_colour_tensor, ← FiniteTensor.matrix_mul, ← Matrix.mul_kronecker_mul]
  congr 1
  funext i
  by_cases ha : i=a
  · by_cases hb : i=b
    · simp only [if_pos ha, if_pos hb]
    · simp only [if_pos ha, if_neg hb, mul_one]
  · by_cases hb : i=b
    · simp only [if_neg ha, if_pos hb, mul_one]
    · simp only [if_neg ha, if_neg hb, mul_one]

private theorem physical_colour_trace (a b : Fin r) (M : Matrix A A ℂ) (N : Matrix B B ℂ) :
    (physicalColouredPlacement a b M N).trace =
      M.trace * N.trace * (Fintype.card A : ℂ)^(r-1) * (Fintype.card B : ℂ)^(r-1) := by
  rw [physical_colour_tensor, FiniteTensor.trace_matrix]
  simp only [Matrix.trace_kronecker, Finset.prod_mul_distrib]
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ a), ← Finset.prod_erase_mul _ _ (Finset.mem_univ b)]
  simp only [if_true]
  have hl : (∏ i ∈ Finset.univ.erase a, (if i=a then M else 1).trace) =
      (Fintype.card A : ℂ)^(r-1) := by
    have hc : (Finset.univ.erase a).card = r-1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]
    rw [← hc, ← Finset.prod_const]
    apply Finset.prod_congr rfl
    intro i hi
    rw [if_neg (Finset.mem_erase.mp hi).1, Matrix.trace_one]
  have hr : (∏ i ∈ Finset.univ.erase b, (if i=b then N else 1).trace) =
      (Fintype.card B : ℂ)^(r-1) := by
    have hc : (Finset.univ.erase b).card = r-1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ b), Finset.card_univ, Fintype.card_fin]
    rw [← hc, ← Finset.prod_const]
    apply Finset.prod_congr rfl
    intro i hi
    rw [if_neg (Finset.mem_erase.mp hi).1, Matrix.trace_one]
  rw [hl,hr]
  ring

set_option maxHeartbeats 1000000 in
/-- The source monomials are trace-orthogonal at each fixed placement.
The source labels may be summed before comparing different placements. -/
theorem physical_syk_placed_trace_pair {n m r : ℕ} [DecidableEq (physicalSYKLabels n m)]
    (a b : Fin r) (u v : physicalSYKLabels n m) :
    (physicalSYKPlacedOperator (n := n) (m := m) (a,b,u) *
      physicalSYKPlacedOperator (n := n) (m := m) (a,b,v)).trace =
      if u=v then (Fintype.card (Fin r → PhysicalSYKBasis n m) : ℂ) else 0 := by
  classical
  let factors (w : physicalSYKLabels n m) := physicalSYKPlacementFactor (n := n) (m := m) (a,b,w)
  let M (w : physicalSYKLabels n m) := (factors w).1.2
  let N (w : physicalSYKLabels n m) := (factors w).2.2
  have hplace (w) : physicalSYKPlacedOperator (n := n) (m := m) (a,b,w) =
      physicalColouredPlacement a b (M w) (N w) := by
    rcases w with w | w | ⟨s,t⟩ <;> rfl
  have hsplit (w) : physicalSYKOperator (n := n) (m := m) w = M w ⊗ₖ N w := by
    rcases w with w | w | ⟨s,t⟩ <;> rfl
  rw [hplace, hplace, physical_colour_mul_same, physical_colour_trace]
  have ht := physical_syk_operator_trace_pair u v
  rw [hsplit, hsplit, ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker] at ht
  rw [ht]
  by_cases h : u=v
  · have hD : Fintype.card (PhysicalSYKBasis n m) =
        Fintype.card (Basis (Fin n)) * Fintype.card (Basis (Fin m)) := Fintype.card_prod _ _
    have hcard : (Fintype.card (Fin r → PhysicalSYKBasis n m) : ℂ) =
        (Fintype.card (Basis (Fin n)) : ℂ)^r * (Fintype.card (Basis (Fin m)) : ℂ)^r := by
      rw [Fintype.card_fun, Fintype.card_fin r, hD]
      push_cast
      exact mul_pow _ _ _
    rw [if_pos h, if_pos h, hcard, hD, Nat.cast_mul]
    have hr : r-1+1=r := by have := a.isLt; omega
    have hpow (z : ℂ) : z^(r-1) * z = z^r := by rw [← pow_succ, hr]
    calc
      _ = ((Fintype.card (Basis (Fin n)) : ℂ)^(r-1) * Fintype.card (Basis (Fin n))) *
          ((Fintype.card (Basis (Fin m)) : ℂ)^(r-1) * Fintype.card (Basis (Fin m))) := by ring
      _ = _ := by rw [hpow, hpow]
  · rw [if_neg h, if_neg h, zero_mul, zero_mul]

#print axioms physical_syk_placed_trace_pair

end SixBirdsBH.Replica
