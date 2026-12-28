import SixBirdsBH.Evaporation.PauliArithmetic

/-! Finite signed spin fields for the synchronized mixed-colour Wick
law. Every choice of pair signs lives on one positive matrix carrier. -/
noncomputable section
open Matrix Finset SixBirdsBH.Evaporation
open scoped BigOperators Matrix

namespace SixBirdsBH.Replica

def synchronizedSpinPauli {n : ℕ} (s : Fin n → Fin n → Bool) (a : Fin n) : Pauli (Fin n) where
  phaseIndex := 0
  x w := decide (w=a)
  z w := decide (w<a) && s w a

def synchronizedSpinMatrix {n : ℕ} (s : Fin n → Fin n → Bool) (a : Fin n) :
    Matrix (Basis (Fin n)) (Basis (Fin n)) ℂ := (synchronizedSpinPauli s a).matrix

private theorem synchronized_spin_cross_count {n : ℕ} (s : Fin n → Fin n → Bool) (a b : Fin n) :
    (Finset.univ.filter (fun w => (synchronizedSpinPauli s a).z w && (synchronizedSpinPauli s b).x w)).card =
      if (synchronizedSpinPauli s a).z b then 1 else 0 := by
  have h : Finset.univ.filter (fun w => (synchronizedSpinPauli s a).z w && (synchronizedSpinPauli s b).x w) =
      if (synchronizedSpinPauli s a).z b then {b} else ∅ := by
    ext w
    by_cases hw : w=b
    · subst w
      have hx : (synchronizedSpinPauli s b).x b = true := by simp [synchronizedSpinPauli]
      cases hz : (synchronizedSpinPauli s a).z b <;> simp [hx,hz]
    · simp [synchronizedSpinPauli, hw]
      split <;> simp [hw]
  rw [h]
  split <;> simp

theorem synchronized_spin_square {n : ℕ} (s : Fin n → Fin n → Bool) (a : Fin n) :
    synchronizedSpinMatrix s a * synchronizedSpinMatrix s a = 1 := by
  rw [synchronizedSpinMatrix, ← Pauli.multiply_matrix, Pauli.matrix_of_trivial]
  · have h := Pauli.multiply_phase (synchronizedSpinPauli s a) (synchronizedSpinPauli s a)
    rw [synchronized_spin_cross_count] at h
    have hp : phase ((synchronizedSpinPauli s a).multiply (synchronizedSpinPauli s a)).phaseIndex = 1 := by
      simpa [synchronizedSpinPauli,phase] using h
    rw [hp,one_smul]
  · constructor <;> intro i <;> simp [Pauli.multiply]

theorem synchronized_spin_hermitian {n : ℕ} (s : Fin n → Fin n → Bool) (a : Fin n) :
    (synchronizedSpinMatrix s a).IsHermitian := by
  have h : (synchronizedSpinMatrix s a)ᴴ * synchronizedSpinMatrix s a = 1 :=
    (synchronizedSpinPauli s a).isometry
  unfold Matrix.IsHermitian
  calc
    _ = ((synchronizedSpinMatrix s a)ᴴ * synchronizedSpinMatrix s a) * synchronizedSpinMatrix s a := by
      rw [mul_assoc, synchronized_spin_square, mul_one]
    _ = _ := by rw [h,one_mul]

/-- This sign can be prescribed for each unordered pair independently.
The three physical source colours can therefore use one common carrier. -/
theorem synchronized_spin_pair_sign {n : ℕ} (s : Fin n → Fin n → Bool) (a b : Fin n) (hab : a<b) :
    synchronizedSpinMatrix s a * synchronizedSpinMatrix s b =
      (if s a b then (-1 : ℂ) else 1) • (synchronizedSpinMatrix s b * synchronizedSpinMatrix s a) := by
  simp only [synchronizedSpinMatrix, ← Pauli.multiply_matrix]
  have h₀ := Pauli.multiply_phase (synchronizedSpinPauli s a) (synchronizedSpinPauli s b)
  have h₁ := Pauli.multiply_phase (synchronizedSpinPauli s b) (synchronizedSpinPauli s a)
  rw [synchronized_spin_cross_count] at h₀ h₁
  have h₀' : phase ((synchronizedSpinPauli s a).multiply (synchronizedSpinPauli s b)).phaseIndex = 1 := by
    simpa [synchronizedSpinPauli, not_lt.mpr hab.le, phase] using h₀
  have h₁' : phase ((synchronizedSpinPauli s b).multiply (synchronizedSpinPauli s a)).phaseIndex =
      if s a b then (-1 : ℂ) else 1 := by
    cases hs : s a b <;> simpa [synchronizedSpinPauli,hab,hs,phase] using h₁
  unfold Pauli.matrix
  rw [h₀',h₁',smul_smul]
  have hsign : (if s a b then (-1 : ℂ) else 1) * (if s a b then -1 else 1) = 1 := by
    cases s a b <;> norm_num
  rw [hsign]
  congr 1
  funext i
  simp only [Pauli.multiply,Bool.xor_comm]

def synchronizedSpinSign {n : ℕ} (s : Fin n → Fin n → Bool) (a b : Fin n) : ℂ :=
  if a=b then 1 else if a<b then (if s a b then -1 else 1) else if s b a then -1 else 1

theorem synchronized_spin_sign_square {n : ℕ} (s : Fin n → Fin n → Bool) (a b : Fin n) :
    synchronizedSpinSign s a b * synchronizedSpinSign s a b = 1 := by
  unfold synchronizedSpinSign
  split_ifs <;> norm_num

theorem synchronized_spin_commute {n : ℕ} (s : Fin n → Fin n → Bool) (a b : Fin n) :
    synchronizedSpinMatrix s a * synchronizedSpinMatrix s b =
      synchronizedSpinSign s a b • (synchronizedSpinMatrix s b * synchronizedSpinMatrix s a) := by
  rcases lt_trichotomy a b with h | rfl | h
  · simpa only [synchronizedSpinSign,if_neg h.ne,if_pos h] using synchronized_spin_pair_sign s a b h
  · simp [synchronizedSpinSign]
  · have hb := synchronized_spin_pair_sign s b a h
    rw [hb]
    rw [synchronizedSpinSign,if_neg h.ne',if_neg (not_lt_of_ge h.le),smul_smul]
    split <;> simp

def synchronizedSpinWord {n : ℕ} (s : Fin n → Fin n → Bool) (l : List (Fin n)) :
    Matrix (Basis (Fin n)) (Basis (Fin n)) ℂ := (l.map (synchronizedSpinMatrix s)).prod

theorem synchronized_spin_move_to_end {n : ℕ} (s : Fin n → Fin n → Bool) (a : Fin n)
    (l : List (Fin n)) :
    synchronizedSpinMatrix s a * synchronizedSpinWord s l =
      (l.map (synchronizedSpinSign s a)).prod • (synchronizedSpinWord s l * synchronizedSpinMatrix s a) := by
  induction l with
  | nil => simp [synchronizedSpinWord]
  | cons b l ih =>
    simp only [synchronizedSpinWord,List.map_cons,List.prod_cons] at ih ⊢
    rw [← mul_assoc, synchronized_spin_commute s a b, smul_mul_assoc, mul_assoc,
      ih, mul_smul_comm, smul_smul, mul_assoc]

/-- Removing an equal pair charges the sign once for each letter
between its endpoints. This is the ordered source-word reduction. -/
theorem synchronized_spin_remove_pair {n : ℕ} (s : Fin n → Fin n → Bool) (a : Fin n)
    (l k : List (Fin n)) :
    synchronizedSpinWord s (a :: (l ++ a :: k)) =
      (l.map (synchronizedSpinSign s a)).prod • synchronizedSpinWord s (l++k) := by
  simp only [synchronizedSpinWord,List.map_cons,List.map_append,List.prod_cons,List.prod_append]
  rw [← mul_assoc]
  change (synchronizedSpinMatrix s a * synchronizedSpinWord s l) *
    (synchronizedSpinMatrix s a * synchronizedSpinWord s k) = _
  rw [synchronized_spin_move_to_end, smul_mul_assoc, mul_assoc,
    ← mul_assoc (synchronizedSpinMatrix s a), synchronized_spin_square, one_mul]
  rfl

private def synchronizedSpinPauliWord {n : ℕ} (s : Fin n → Fin n → Bool) :
    List (Fin n) → Pauli (Fin n)
  | [] => ⟨0,fun _ => false,fun _ => false⟩
  | a::l => (synchronizedSpinPauli s a).multiply (synchronizedSpinPauliWord s l)

private theorem synchronized_spin_pauli_word_matrix {n : ℕ} (s : Fin n → Fin n → Bool)
    (l : List (Fin n)) :
    (synchronizedSpinPauliWord s l).matrix = synchronizedSpinWord s l := by
  induction l with
  | nil =>
    change (synchronizedSpinPauliWord s []).matrix = 1
    rw [Pauli.matrix_of_trivial _ ⟨fun _ => rfl,fun _ => rfl⟩]
    norm_num [synchronizedSpinPauliWord,phase]
  | cons a l ih =>
    simp only [synchronizedSpinPauliWord, Pauli.multiply_matrix, ih, synchronizedSpinWord,
      synchronizedSpinMatrix,List.map_cons,List.prod_cons]

private theorem synchronized_spin_pauli_word_parity {n : ℕ} (s : Fin n → Fin n → Bool) (a : Fin n)
    (l : List (Fin n)) :
    (synchronizedSpinPauliWord s l).x a = decide (l.count a % 2 = 1) := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    simp only [synchronizedSpinPauliWord, Pauli.multiply, synchronizedSpinPauli, ih]
    by_cases hab : a=b
    · subst b
      simp only [decide_true,List.count_cons_self]
      by_cases hp : l.count a % 2 = 1
      · have he : ¬(l.count a+1)%2=1 := by omega
        simp [hp,he]
      · have he : (l.count a+1)%2=1 := by omega
        simp [hp,he]
    · simp [hab,List.count_cons_of_ne (Ne.symm hab)]

/-- Every allocation with an odd source multiplicity has zero trace,
before averaging the pair signs. -/
theorem synchronized_spin_odd_trace_zero {n : ℕ} (s : Fin n → Fin n → Bool) (l : List (Fin n))
    (a : Fin n) (ha : Odd (l.count a)) :
    (synchronizedSpinWord s l).trace = 0 := by
  rw [← synchronized_spin_pauli_word_matrix,Pauli.trace]
  have ho : l.count a % 2 = 1 := by obtain ⟨k,hk⟩ := ha; omega
  have h : ¬(synchronizedSpinPauliWord s l).TrivialBits := by
    intro hb
    have hx := hb.1 a
    rw [synchronized_spin_pauli_word_parity,decide_eq_true ho] at hx
    contradiction
  rw [if_neg h]

theorem synchronized_spin_trace_bound {n : ℕ} (s : Fin n → Fin n → Bool) (l : List (Fin n)) :
    ‖(synchronizedSpinWord s l).trace‖ ≤ (Fintype.card (Basis (Fin n)) : ℝ) := by
  rw [← synchronized_spin_pauli_word_matrix,Pauli.trace]
  split
  · rw [norm_mul,Complex.norm_natCast]
    simp [phase,norm_pow,Complex.norm_I]
  · rw [norm_zero]
    positivity

private def synchronizedAlternates {n : ℕ} (l : List (Fin n)) (a b : Fin n) : Prop :=
  let w := l.filter fun x => decide (x=a ∨ x=b)
  w = [a,b,a,b] ∨ w = [b,a,b,a]

private instance {n : ℕ} (l : List (Fin n)) (a b : Fin n) :
    Decidable (synchronizedAlternates l a b) := by
  unfold synchronizedAlternates
  infer_instance

/-- Two source labels cross exactly when their occurrences alternate.
Keys are stored in increasing order. -/
def synchronizedCrossings {n : ℕ} (l : List (Fin n)) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p => p.1 < p.2 ∧ synchronizedAlternates l p.1 p.2

private theorem synchronized_alternates_comm {n : ℕ} (l : List (Fin n)) (a b : Fin n) :
    synchronizedAlternates l a b ↔ synchronizedAlternates l b a := by
  unfold synchronizedAlternates
  simp only [or_comm (a := (_ = a)) (b := (_ = b))]
  exact or_comm

private theorem synchronized_two_label_filter {n : ℕ} (l : List (Fin n)) (a b : Fin n)
    (ha : a ∉ l) :
    (l.filter fun x => decide (x=a ∨ x=b)) = List.replicate (l.count b) b := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have hxa : x ≠ a := fun h => ha (h ▸ List.mem_cons_self)
    have hla : a ∉ l := fun h => ha (List.mem_cons_of_mem _ h)
    have hf := ih hla
    simp only [Bool.decide_or] at hf
    by_cases hxb : x=b
    · subst x
      simp [hf,List.replicate_succ]
    · simp [hxa,hxb,List.count_cons_of_ne hxb,hf]

private theorem synchronized_alternates_remove {n : ℕ} (a i j : Fin n)
    (u v : List (Fin n)) (hai : a ≠ i) (haj : a ≠ j) :
    synchronizedAlternates (a :: (u ++ a :: v)) i j ↔
      synchronizedAlternates (u++v) i j := by
  simp [synchronizedAlternates, List.filter_append, hai, haj]

private theorem synchronized_alternates_first_pair {n : ℕ} (a b : Fin n) (u v : List (Fin n))
    (hab : a ≠ b) (hu : a ∉ u) (hv : a ∉ v)
    (hcount : (u++v).count b = 0 ∨ (u++v).count b = 2) :
    synchronizedAlternates (a :: (u ++ a :: v)) a b ↔ u.count b = 1 := by
  simp only [synchronizedAlternates,List.filter_cons,List.filter_append,
    synchronized_two_label_filter u a b hu,
    synchronized_two_label_filter v a b hv]
  rw [List.count_append] at hcount
  have hm : u.count b = 0 ∨ u.count b = 1 ∨ u.count b = 2 := by omega
  rcases hm with hm | hm | hm
  · rcases hcount with ht | ht
    · have h := show v.count b = 0 by omega
      simp [hm,h,hab]
    · have h := show v.count b = 2 by omega
      simp [hm,h,hab,hab.symm]
  · have h := show v.count b = 1 by omega
    simp [hm,h,hab,hab.symm]
  · have h := show v.count b = 0 by omega
    simp [hm,h,hab,hab.symm]

private theorem synchronized_alternates_absent {n : ℕ} (l : List (Fin n)) (a b : Fin n)
    (ha : a ∉ l) : ¬ synchronizedAlternates l a b := by
  intro h
  have hm : a ∈ l.filter (fun x => decide (x=a ∨ x=b)) := by
    rcases h with h | h <;> rw [h] <;> simp
  exact ha (List.mem_filter.mp hm).1

private def synchronizedCrossingKey {n : ℕ} (a b : Fin n) : Fin n × Fin n :=
  (min a b,max a b)

private theorem synchronized_crossing_key_lt {n : ℕ} (a b : Fin n) (hab : a ≠ b) :
    (synchronizedCrossingKey a b).1 < (synchronizedCrossingKey a b).2 := by
  rcases lt_or_gt_of_ne hab with h | h
  · simpa [synchronizedCrossingKey,min_eq_left h.le,max_eq_right h.le] using h
  · simpa [synchronizedCrossingKey,min_eq_right h.le,max_eq_left h.le] using h

private theorem synchronized_crossing_key_other {n : ℕ} (a b i j : Fin n)
    (h : synchronizedCrossingKey a b = (i,j)) :
    (i=a ∧ j=b) ∨ (i=b ∧ j=a) := by
  rcases le_total a b with hab | hba
  · left
    simpa [synchronizedCrossingKey,min_eq_left hab,max_eq_right hab] using h.symm
  · right
    simpa [synchronizedCrossingKey,min_eq_right hba,max_eq_left hba] using h.symm

private theorem synchronized_crossings_of_pair {n : ℕ} (a : Fin n) (u v : List (Fin n))
    (hu : a ∉ u) (hv : a ∉ v)
    (hcount : ∀ b, (u++v).count b = 0 ∨ (u++v).count b = 2) :
    synchronizedCrossings (a :: (u ++ a :: v)) =
      ((Finset.univ.filter fun b => u.count b = 1).image (synchronizedCrossingKey a)) ∪
        synchronizedCrossings (u++v) := by
  classical
  ext ⟨i,j⟩
  have hno : a ∉ u++v := by simp [hu,hv]
  simp only [synchronizedCrossings,Finset.mem_union,Finset.mem_image,Finset.mem_filter,
    Finset.mem_univ,true_and]
  constructor
  · rintro ⟨hij,hp⟩
    by_cases hi : i=a
    · subst i
      left
      exact ⟨j,(synchronized_alternates_first_pair a j u v hij.ne hu hv (hcount j)).1 hp,
        by simp [synchronizedCrossingKey,min_eq_left hij.le,max_eq_right hij.le]⟩
    · by_cases hj : j=a
      · subst j
        left
        refine ⟨i,?_,by simp [synchronizedCrossingKey,min_eq_right hij.le,max_eq_left hij.le]⟩
        exact (synchronized_alternates_first_pair a i u v hij.ne' hu hv (hcount i)).1
          ((synchronized_alternates_comm _ i a).1 hp)
      · exact Or.inr ⟨hij,(synchronized_alternates_remove a i j u v (Ne.symm hi) (Ne.symm hj)).1 hp⟩
  · rintro (⟨b,hb,hkey⟩ | ⟨hij,hp⟩)
    · have hab : a ≠ b := by
        rintro rfl
        simp [List.count_eq_zero_of_not_mem hu] at hb
      have hlt := synchronized_crossing_key_lt a b hab
      rw [hkey] at hlt
      refine ⟨hlt,?_⟩
      rcases synchronized_crossing_key_other a b i j hkey with ⟨hi,hj⟩ | ⟨hi,hj⟩
      · subst i j
        exact (synchronized_alternates_first_pair a b u v hab hu hv (hcount b)).2 hb
      · subst i j
        exact (synchronized_alternates_comm _ a b).1
          ((synchronized_alternates_first_pair a b u v hab hu hv (hcount b)).2 hb)
    · have hi : a ≠ i := by
        rintro rfl
        exact synchronized_alternates_absent _ _ _ hno hp
      have hj : a ≠ j := by
        rintro rfl
        exact synchronized_alternates_absent _ _ _ hno ((synchronized_alternates_comm _ i a).1 hp)
      exact ⟨hij,(synchronized_alternates_remove a i j u v hi hj).2 hp⟩

private theorem synchronized_crossing_key_injective {n : ℕ} (a : Fin n) :
    Function.Injective (synchronizedCrossingKey a) := by
  intro b c h
  have hsum (d : Fin n) :
      ((synchronizedCrossingKey a d).1 : ℕ) + ((synchronizedCrossingKey a d).2 : ℕ) =
        (a : ℕ) + (d : ℕ) := by
    rcases le_total a d with had | hda
    · simp [synchronizedCrossingKey,min_eq_left had,max_eq_right had]
    · simp [synchronizedCrossingKey,min_eq_right hda,max_eq_left hda,Nat.add_comm]
  apply Fin.ext
  have he := congrArg (fun p : Fin n × Fin n => (p.1 : ℕ) + (p.2 : ℕ)) h
  change ((synchronizedCrossingKey a b).1 : ℕ) + ((synchronizedCrossingKey a b).2 : ℕ) =
    ((synchronizedCrossingKey a c).1 : ℕ) + ((synchronizedCrossingKey a c).2 : ℕ) at he
  rw [hsum,hsum] at he
  exact Nat.add_left_cancel he

private theorem synchronized_spin_between_product {n : ℕ} (s : Fin n → Fin n → Bool)
    (a : Fin n) (u v : List (Fin n)) (hu : a ∉ u)
    (hcount : ∀ b, (u++v).count b = 0 ∨ (u++v).count b = 2) :
    (u.map (synchronizedSpinSign s a)).prod =
      ∏ p ∈ (Finset.univ.filter fun b => u.count b = 1).image (synchronizedCrossingKey a),
        (if s p.1 p.2 then (-1 : ℂ) else 1) := by
  classical
  have hmain : (u.map (synchronizedSpinSign s a)).prod =
      ∏ b : Fin n, synchronizedSpinSign s a b ^ u.count b := by
    rw [Finset.prod_list_map_count]
    refine Finset.prod_subset (Finset.subset_univ _) ?_
    intro b _ hb
    rw [List.count_eq_zero_of_not_mem (by simpa using hb),pow_zero]
  rw [hmain, Finset.prod_image (synchronized_crossing_key_injective a).injOn,
    Finset.prod_filter (s := Finset.univ) (fun b : Fin n => u.count b = 1)]
  apply Finset.prod_congr rfl
  intro b _
  have h := hcount b
  rw [List.count_append] at h
  have hb : u.count b = 0 ∨ u.count b = 1 ∨ u.count b = 2 := by omega
  rcases hb with hb | hb | hb
  · simp [hb]
  · have hab : a ≠ b := by rintro rfl; simp [List.count_eq_zero_of_not_mem hu] at hb
    rcases lt_or_gt_of_ne hab with hlt | hlt
    · simp [hb,synchronizedSpinSign,synchronizedCrossingKey,hab,hlt,
        min_eq_left hlt.le,max_eq_right hlt.le]
    · simp [hb,synchronizedSpinSign,synchronizedCrossingKey,hab,not_lt_of_ge hlt.le,
        min_eq_right hlt.le,max_eq_left hlt.le]
  · simp [hb,pow_two,synchronized_spin_sign_square]

/-- Every paired source word with distinct labels evaluates to one sign
per crossing, on the original common finite spin carrier. -/
theorem synchronized_spin_paired_word {n : ℕ} (s : Fin n → Fin n → Bool)
    (l : List (Fin n)) (hcount : ∀ a, l.count a = 0 ∨ l.count a = 2) :
    synchronizedSpinWord s l =
      (∏ p ∈ synchronizedCrossings l, (if s p.1 p.2 then (-1 : ℂ) else 1)) • 1 := by
  classical
  generalize he : l.length = k
  induction k using Nat.strong_induction_on generalizing l with
  | h k ih =>
    cases l with
    | nil =>
      simp [synchronizedSpinWord,synchronizedCrossings,synchronizedAlternates]
    | cons a l =>
      have ha : l.count a = 1 := by
        have h := hcount a
        rw [List.count_cons_self] at h
        omega
      have hm : a ∈ l := List.count_pos_iff.mp (by omega)
      obtain ⟨u,v,rfl⟩ := List.append_of_mem hm
      rw [List.count_append,List.count_cons_self] at ha
      have hu : a ∉ u := List.count_eq_zero.mp (by omega)
      have hv : a ∉ v := List.count_eq_zero.mp (by omega)
      have hrem (b : Fin n) : (u++v).count b = 0 ∨ (u++v).count b = 2 := by
        by_cases hba : a=b
        · subst b
          simp [List.count_append,List.count_eq_zero_of_not_mem hu,List.count_eq_zero_of_not_mem hv]
        · simpa only [List.count_cons_of_ne hba,List.count_append] using hcount b
      have hd : Disjoint ((Finset.univ.filter fun b => u.count b = 1).image
          (synchronizedCrossingKey a)) (synchronizedCrossings (u++v)) := by
        apply Finset.disjoint_left.mpr
        intro p hp hq
        obtain ⟨b,_,hkey⟩ := Finset.mem_image.mp hp
        rcases p with ⟨i,j⟩
        have hn : a ∉ u++v := by simp [hu,hv]
        have hp' := (Finset.mem_filter.mp hq).2.2
        rcases synchronized_crossing_key_other a b i j hkey with ⟨hi,hj⟩ | ⟨hi,hj⟩
        · subst i j
          exact synchronized_alternates_absent _ _ _ hn hp'
        · subst i j
          exact synchronized_alternates_absent _ _ _ hn ((synchronized_alternates_comm _ b a).1 hp')
      have hlt : (u++v).length < k := by
        simp only [List.length_cons,List.length_append] at he ⊢
        omega
      rw [synchronized_spin_remove_pair, synchronized_spin_between_product s a u v hu hrem,
        ih (u++v).length hlt (u++v) hrem rfl, smul_smul,
        synchronized_crossings_of_pair a u v hu hv hrem, Finset.prod_union hd]

def synchronizedSignWeight (q : ℝ) (b : Bool) : ℝ :=
  if b then (1-q)/2 else (1+q)/2

theorem synchronized_sign_weight_nonneg (q : ℝ) (hq : q ∈ Set.Icc (-1 : ℝ) 1) (b : Bool) :
    0 ≤ synchronizedSignWeight q b := by
  have hlo := hq.1
  have hhi := hq.2
  cases b <;> simp [synchronizedSignWeight] <;> linarith

/-- Averaging any set of distinct crossing signs gives exactly the
product of their prescribed means. The empty set normalizes the law. -/
theorem synchronized_sign_product_expectation {I : Type*} [Fintype I] [DecidableEq I] (q : I → ℝ)
    (crossings : Finset I) :
    (∑ s : I → Bool, (∏ i, synchronizedSignWeight (q i) (s i)) *
      (∏ i ∈ crossings, (if s i then (-1 : ℝ) else 1))) =
        ∏ i ∈ crossings, q i := by
  classical
  let F (i : I) (b : Bool) :=
    synchronizedSignWeight (q i) b * (if i ∈ crossings then (if b then (-1 : ℝ) else 1) else 1)
  have hterm (s : I → Bool) :
      (∏ i, synchronizedSignWeight (q i) (s i)) * (∏ i ∈ crossings, if s i then (-1 : ℝ) else 1) =
        ∏ i, F i (s i) := by
    have hc : (∏ i : I, if i ∈ crossings then (if s i then (-1 : ℝ) else 1) else 1) =
        ∏ i ∈ crossings, if s i then (-1 : ℝ) else 1 := by
      rw [← Finset.prod_filter]
      simp
    rw [← hc, ← Finset.prod_mul_distrib]
  simp_rw [hterm]
  have hsum (i : I) : (∑ b, F i b) = if i ∈ crossings then q i else 1 := by
    rw [Fintype.sum_bool]
    by_cases hi : i ∈ crossings <;> simp [F,synchronizedSignWeight,hi] <;> ring
  rw [← Fintype.prod_sum]
  simp_rw [hsum]
  rw [← Finset.prod_filter]
  simp

/-- The averaged normalized trace of a word with distinct paired
labels is the joint mixed-colour crossing product. -/
theorem synchronized_spin_paired_trace_expectation {n : ℕ} (q : Fin n × Fin n → ℝ)
    (l : List (Fin n)) (hcount : ∀ a, l.count a = 0 ∨ l.count a = 2) :
    (∑ e : Fin n × Fin n → Bool, (∏ p, synchronizedSignWeight (q p) (e p)) *
      (synchronizedSpinWord (fun a b => e (a,b)) l).trace.re /
        (Fintype.card (Basis (Fin n)) : ℝ)) = ∏ p ∈ synchronizedCrossings l, q p := by
  classical
  have hD : (Fintype.card (Basis (Fin n)) : ℝ) ≠ 0 := by
    letI : Nonempty (Basis (Fin n)) := ⟨fun _ => 0⟩
    exact_mod_cast Fintype.card_ne_zero
  have hf (e : Fin n × Fin n → Bool) :
      (synchronizedSpinWord (fun a b => e (a,b)) l).trace.re =
        (∏ p ∈ synchronizedCrossings l, (if e p then (-1 : ℝ) else 1)) *
          (Fintype.card (Basis (Fin n)) : ℝ) := by
    rw [synchronized_spin_paired_word _ l hcount, Matrix.trace_smul, trace_one]
    change ((∏ p ∈ synchronizedCrossings l, (if e p then (-1 : ℂ) else 1)) *
        (Fintype.card (Basis (Fin n)) : ℂ)).re = _
    have hc (p : Fin n × Fin n) : (if e p then (-1 : ℂ) else 1) =
        Complex.ofReal (if e p then (-1 : ℝ) else 1) := by cases e p <;> norm_num
    have hp : (∏ p ∈ synchronizedCrossings l, (if e p then (-1 : ℂ) else 1)) =
        Complex.ofReal (∏ p ∈ synchronizedCrossings l, (if e p then (-1 : ℝ) else 1)) :=
      (Finset.prod_congr rfl fun p _ => hc p).trans (Complex.ofReal_prod _ _).symm
    rw [hp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.natCast_re]
  simp_rw [hf, ← mul_assoc, mul_div_cancel_right₀ _ hD]
  exact synchronized_sign_product_expectation q (synchronizedCrossings l)

private theorem synchronized_alternates_map {m n : ℕ} (f : Fin m → Fin n)
    (hf : Function.Injective f) (l : List (Fin m)) (a b : Fin m) :
    synchronizedAlternates (l.map f) (f a) (f b) ↔ synchronizedAlternates l a b := by
  have hmap : Function.Injective (List.map f) := List.map_injective_iff.mpr hf
  simp only [synchronizedAlternates, List.filter_map, Function.comp_def, hf.eq_iff]
  change (List.map f _ = List.map f [a,b,a,b] ∨ List.map f _ = List.map f [b,a,b,a]) ↔ _
  simp only [hmap.eq_iff]

/-- Relabelling the two endpoints of every pair injectively preserves
the product of all of its crossing weights. The weight is symmetric. -/
theorem synchronized_crossing_product_map {m n : ℕ} (f : Fin m → Fin n)
    (hf : Function.Injective f) (l : List (Fin m)) (Q : Fin n → Fin n → ℝ)
    (hQ : ∀ a b, Q a b = Q b a) :
    (∏ p ∈ synchronizedCrossings (l.map f), Q p.1 p.2) =
      ∏ p ∈ synchronizedCrossings l, Q (f p.1) (f p.2) := by
  classical
  have hmem {j : ℕ} (u : List (Fin j)) (a b : Fin j) :
      (a,b) ∈ synchronizedCrossings u ↔ a<b ∧ synchronizedAlternates u a b := by
    simp [synchronizedCrossings]
  have hkey (a b : Fin m) (hab : a<b) (hp : synchronizedAlternates l a b) :
      synchronizedCrossingKey (f a) (f b) ∈ synchronizedCrossings (l.map f) := by
    have hne : f a ≠ f b := fun h => hab.ne (hf h)
    rcases lt_or_gt_of_ne hne with h | h
    · simpa only [synchronizedCrossingKey,min_eq_left h.le,max_eq_right h.le,hmem] using
        ⟨h,(synchronized_alternates_map f hf l a b).2 hp⟩
    · simpa only [synchronizedCrossingKey,min_eq_right h.le,max_eq_left h.le,hmem] using
        ⟨h,(synchronized_alternates_map f hf l b a).2 ((synchronized_alternates_comm l a b).1 hp)⟩
  symm
  refine Finset.prod_nbij (fun p => synchronizedCrossingKey (f p.1) (f p.2)) ?_ ?_ ?_ ?_
  · rintro ⟨a,b⟩ hp
    exact hkey a b ((hmem l a b).1 hp).1 ((hmem l a b).1 hp).2
  · rintro ⟨a,b⟩ hp ⟨c,d⟩ hq h
    have hab := ((hmem l a b).1 hp).1
    have hcd := ((hmem l c d).1 hq).1
    obtain ⟨i,j⟩ := synchronizedCrossingKey (f a) (f b)
    have ha := synchronized_crossing_key_other (f a) (f b) _ _ rfl
    have hc := synchronized_crossing_key_other (f c) (f d) _ _ h.symm
    rcases ha with ⟨ha,hb⟩ | ⟨ha,hb⟩ <;> rcases hc with ⟨hc,hd⟩ | ⟨hc,hd⟩
    · exact Prod.ext (hf (ha.symm.trans hc)) (hf (hb.symm.trans hd))
    · have h₁ := hf (ha.symm.trans hc)
      have h₂ := hf (hb.symm.trans hd)
      subst d c
      exact (lt_asymm hab hcd).elim
    · have h₁ := hf (ha.symm.trans hc)
      have h₂ := hf (hb.symm.trans hd)
      subst c d
      exact (lt_asymm hab hcd).elim
    · exact Prod.ext (hf (hb.symm.trans hd)) (hf (ha.symm.trans hc))
  · rintro ⟨i,j⟩ hp
    obtain ⟨hij,hp⟩ := (hmem (l.map f) i j).1 hp
    have hi : i ∈ l.map f := by
      by_contra hn
      exact synchronized_alternates_absent _ _ _ hn hp
    have hj : j ∈ l.map f := by
      by_contra hn
      exact synchronized_alternates_absent _ _ _ hn ((synchronized_alternates_comm _ i j).1 hp)
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hi
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hj
    have ha := (synchronized_alternates_map f hf l a b).1 hp
    rcases lt_or_gt_of_ne (fun h => hij.ne (congrArg f h)) with h | h
    · exact ⟨(a,b),(hmem l a b).2 ⟨h,ha⟩,
        by simp [synchronizedCrossingKey,min_eq_left hij.le,max_eq_right hij.le]⟩
    · exact ⟨(b,a),(hmem l b a).2 ⟨h,(synchronized_alternates_comm _ a b).1 ha⟩,
        by simp [synchronizedCrossingKey,min_eq_right hij.le,max_eq_left hij.le]⟩
  · rintro ⟨a,b⟩ _
    rcases le_total (f a) (f b) with h | h
    · simp [synchronizedCrossingKey,min_eq_left h,max_eq_right h]
    · simp [synchronizedCrossingKey,min_eq_right h,max_eq_left h,hQ (f a) (f b)]

#print axioms synchronized_spin_square
#print axioms synchronized_spin_hermitian
#print axioms synchronized_spin_pair_sign
#print axioms synchronized_spin_remove_pair
#print axioms synchronized_spin_odd_trace_zero
#print axioms synchronized_spin_trace_bound
#print axioms synchronized_spin_paired_word
#print axioms synchronized_sign_product_expectation
#print axioms synchronized_spin_paired_trace_expectation
#print axioms synchronized_crossing_product_map

end SixBirdsBH.Replica
