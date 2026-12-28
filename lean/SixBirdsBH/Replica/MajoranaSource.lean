import SixBirdsBH.Evaporation.PauliArithmetic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Choose.Basic

/-! Jordan–Wigner matrices in the original full computational basis.
The (Y) generator retains its phase. No parity restriction is used. -/
noncomputable section
open Matrix Finset SixBirdsQGGR SixBirdsBH.Evaporation
open scoped BigOperators Matrix

namespace SixBirdsBH.Replica

abbrev MajoranaLabel (n : ℕ) := Fin n × Bool

def majoranaPauli {n : ℕ} (a : MajoranaLabel n) : Pauli (Fin n) where
  phaseIndex := if a.2 then 1 else 0
  x w := decide (w = a.1)
  z w := decide (w < a.1) || (decide (w = a.1) && a.2)

def majoranaMatrix {n : ℕ} (a : MajoranaLabel n) :
    Matrix (Basis (Fin n)) (Basis (Fin n)) ℂ := (majoranaPauli a).matrix

private theorem majorana_cross_count {n : ℕ} (a b : MajoranaLabel n) :
    (Finset.univ.filter (fun w => (majoranaPauli a).z w && (majoranaPauli b).x w)).card =
      if (majoranaPauli a).z b.1 then 1 else 0 := by
  have h : Finset.univ.filter (fun w => (majoranaPauli a).z w && (majoranaPauli b).x w) =
      if (majoranaPauli a).z b.1 then {b.1} else ∅ := by
    ext w
    by_cases hw : w = b.1
    · subst w
      have hx : (majoranaPauli b).x b.1 = true := by simp [majoranaPauli]
      cases hz : (majoranaPauli a).z b.1 <;> simp [hx, hz]
    · simp [majoranaPauli, hw]
      split <;> simp [hw]
  rw [h]
  split <;> simp

theorem majorana_square {n : ℕ} (a : MajoranaLabel n) :
    majoranaMatrix a * majoranaMatrix a = 1 := by
  rw [majoranaMatrix, ← Pauli.multiply_matrix, Pauli.matrix_of_trivial]
  · have hp := Pauli.multiply_phase (majoranaPauli a) (majoranaPauli a)
    rw [majorana_cross_count] at hp
    have hz : (majoranaPauli a).z a.1 = a.2 := by simp [majoranaPauli]
    rw [hp, hz]
    rcases a with ⟨j,b⟩
    cases b <;> norm_num [majoranaPauli, phase, Complex.I_mul_I]
  · constructor <;> intro w <;> simp [Pauli.multiply]

theorem majorana_hermitian {n : ℕ} (a : MajoranaLabel n) :
    (majoranaMatrix a).IsHermitian := by
  have h : (majoranaMatrix a)ᴴ * majoranaMatrix a = 1 := (majoranaPauli a).isometry
  unfold Matrix.IsHermitian
  calc
    _ = ((majoranaMatrix a)ᴴ * majoranaMatrix a) * majoranaMatrix a := by
      rw [mul_assoc, majorana_square, mul_one]
    _ = _ := by rw [h, one_mul]

private theorem majorana_cross_complement {n : ℕ} (a b : MajoranaLabel n) (hab : a ≠ b) :
    (majoranaPauli a).z b.1 = !((majoranaPauli b).z a.1) := by
  rcases a with ⟨i,x⟩
  rcases b with ⟨j,y⟩
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp [majoranaPauli, hij, hij.ne, hij.ne', not_lt.mpr hij.le]
  · have hxy : x ≠ y := fun h => hab (by rw [h])
    cases x <;> cases y <;> simp_all [majoranaPauli]
  · simp [majoranaPauli, hji, hji.ne, hji.ne', not_lt.mpr hji.le]

theorem majorana_anticommute {n : ℕ} (a b : MajoranaLabel n) (hab : a ≠ b) :
    majoranaMatrix a * majoranaMatrix b = -(majoranaMatrix b * majoranaMatrix a) := by
  simp only [majoranaMatrix, ← Pauli.multiply_matrix]
  have hp := Pauli.multiply_phase (majoranaPauli a) (majoranaPauli b)
  have hq := Pauli.multiply_phase (majoranaPauli b) (majoranaPauli a)
  rw [majorana_cross_count, majorana_cross_complement a b hab] at hp
  rw [majorana_cross_count] at hq
  unfold Pauli.matrix
  rw [hp, hq, ← neg_smul]
  have hb (w : Fin n) : qubitPauli (((majoranaPauli a).multiply (majoranaPauli b)).x w)
      (((majoranaPauli a).multiply (majoranaPauli b)).z w) =
      qubitPauli (((majoranaPauli b).multiply (majoranaPauli a)).x w)
        (((majoranaPauli b).multiply (majoranaPauli a)).z w) := by
    simp only [Pauli.multiply, Bool.xor_comm]
  rw [funext hb]
  congr 1
  cases (majoranaPauli b).z a.1 <;> simp <;> ring

#print axioms majorana_square
#print axioms majorana_hermitian
#print axioms majorana_anticommute

def majoranaWord {n : ℕ} (l : List (MajoranaLabel n)) :
    Matrix (Basis (Fin n)) (Basis (Fin n)) ℂ := (l.map majoranaMatrix).prod

private theorem majorana_conjugates_generator {n : ℕ} (a b : MajoranaLabel n) :
    majoranaMatrix a * majoranaMatrix b * majoranaMatrix a =
      (if b = a then (1 : ℂ) else -1) • majoranaMatrix b := by
  by_cases hab : b = a
  · subst b
    rw [majorana_square, one_mul, if_pos rfl, one_smul]
  · rw [majorana_anticommute a b (Ne.symm hab), neg_mul, mul_assoc,
      majorana_square, mul_one, if_neg hab, neg_one_smul]

private theorem majorana_conjugates_word {n : ℕ} (a : MajoranaLabel n)
    (l : List (MajoranaLabel n)) :
    majoranaMatrix a * majoranaWord l * majoranaMatrix a =
      (-1 : ℂ)^((l.filter (fun b => decide (b ≠ a))).length) • majoranaWord l := by
  induction l with
  | nil => simp [majoranaWord, majorana_square]
  | cons b l ih =>
    have he : majoranaMatrix a * majoranaWord (b :: l) * majoranaMatrix a =
        (majoranaMatrix a * majoranaMatrix b * majoranaMatrix a) *
          (majoranaMatrix a * majoranaWord l * majoranaMatrix a) := by
      simp only [majoranaWord, List.map_cons, List.prod_cons]
      conv_rhs => rw [← mul_assoc, ← mul_assoc, mul_assoc (_ * _)]
      simp only [mul_assoc]
      rw [← mul_assoc (majoranaMatrix a) (majoranaMatrix a), majorana_square, one_mul]
    rw [he, majorana_conjugates_generator, ih]
    simp only [majoranaWord, List.map_cons, List.prod_cons, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    by_cases h : b = a
    · simp [h]
    · simp [h, pow_succ, mul_comm]

private theorem majorana_filter_length_of_mem {n : ℕ} (a : MajoranaLabel n)
    {l : List (MajoranaLabel n)} (hd : l.Nodup) (ha : a ∈ l) :
    (l.filter (fun b => decide (b ≠ a))).length + 1 = l.length := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    have hh := List.nodup_cons.mp hd
    by_cases h : b = a
    · subst b
      have hAll : l.filter (fun b => decide (b ≠ a)) = l :=
        List.filter_eq_self.mpr fun b hb => decide_eq_true (fun h => hh.1 (h ▸ hb))
      rw [List.filter_cons, if_neg (by simp), hAll, List.length_cons]
    · have ha' : a ∈ l := (List.mem_cons.mp ha).resolve_left (Ne.symm h)
      rw [List.filter_cons, if_pos (decide_eq_true h), List.length_cons, List.length_cons, ih hh.2 ha']

/-- Every nonempty distinct even word has zero trace in the original full
Majorana carrier. Conjugation by one of its own labels reverses its sign. -/
theorem majorana_distinct_even_trace_zero {n : ℕ} (l : List (MajoranaLabel n))
    (hd : l.Nodup) (hn : l ≠ []) (he : Even l.length) : (majoranaWord l).trace = 0 := by
  obtain ⟨a, ha⟩ : ∃ a, a ∈ l := by cases l with | nil => contradiction | cons a l => exact ⟨a, by simp⟩
  have hl := majorana_filter_length_of_mem a hd ha
  obtain ⟨k, hk⟩ := he
  have hv : ((l.filter (fun b => decide (b ≠ a))).length) = 2 * (k-1) + 1 := by omega
  have hs : (-1 : ℂ)^((l.filter (fun b => decide (b ≠ a))).length) = -1 := by
    rw [hv, pow_succ, pow_mul]
    norm_num
  have ht := congrArg Matrix.trace (majorana_conjugates_word a l)
  rw [hs, Matrix.trace_smul, smul_eq_mul, Matrix.trace_mul_comm,
    ← mul_assoc, majorana_square, one_mul] at ht
  linear_combination ht / 2

#print axioms majorana_distinct_even_trace_zero

theorem majorana_word_isometry {n : ℕ} (l : List (MajoranaLabel n)) :
    (majoranaWord l)ᴴ * majoranaWord l = 1 := by
  induction l with
  | nil => simp [majoranaWord]
  | cons a l ih =>
    change (majoranaMatrix a * majoranaWord l)ᴴ * (majoranaMatrix a * majoranaWord l) = _
    rw [Matrix.conjTranspose_mul, majorana_hermitian a, ← mul_assoc,
      mul_assoc (majoranaWord l)ᴴ, majorana_square, mul_one, ih]

theorem majorana_distinct_word_adjoint {n : ℕ} (l : List (MajoranaLabel n)) (hd : l.Nodup) :
    (majoranaWord l)ᴴ = (-1 : ℂ)^(l.length.choose 2) • majoranaWord l := by
  induction l with
  | nil => simp [majoranaWord]
  | cons a l ih =>
    have ha := List.nodup_cons.mp hd
    have hf : l.filter (fun b => decide (b ≠ a)) = l :=
      List.filter_eq_self.mpr fun b hb => decide_eq_true (fun h => ha.1 (h ▸ hb))
    have hc := majorana_conjugates_word a l
    rw [hf] at hc
    have hm : majoranaWord l * majoranaMatrix a =
        (-1 : ℂ)^l.length • (majoranaMatrix a * majoranaWord l) := by
      have h := congrArg (majoranaMatrix a * ·) hc
      dsimp only at h
      rw [Matrix.mul_smul, mul_assoc (majoranaMatrix a) (majoranaWord l),
        ← mul_assoc (majoranaMatrix a) (majoranaMatrix a), majorana_square, one_mul] at h
      exact h
    change (majoranaMatrix a * majoranaWord l)ᴴ =
      (-1 : ℂ)^((l.length + 1).choose 2) • (majoranaMatrix a * majoranaWord l)
    rw [Matrix.conjTranspose_mul, majorana_hermitian a, ih ha.2,
      Matrix.smul_mul, hm, smul_smul, Nat.choose_succ_succ', Nat.choose_one_right, pow_add, mul_comm]

/-- Local quartic words are Hermitian. Local bilinear words carry
the opposite adjoint sign until the two banks are multiplied. -/
theorem majorana_quartic_hermitian {n : ℕ} (l : List (MajoranaLabel n))
    (hd : l.Nodup) (hl : l.length = 4) : (majoranaWord l).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [majorana_distinct_word_adjoint l hd, hl]
  norm_num [show Nat.choose 4 2 = 6 by decide]

theorem majorana_bilinear_skew {n : ℕ} (l : List (MajoranaLabel n))
    (hd : l.Nodup) (hl : l.length = 2) : (majoranaWord l)ᴴ = -(majoranaWord l) := by
  rw [majorana_distinct_word_adjoint l hd, hl]
  norm_num

#print axioms majorana_word_isometry
#print axioms majorana_distinct_word_adjoint
#print axioms majorana_quartic_hermitian
#print axioms majorana_bilinear_skew

theorem majorana_word_append {n : ℕ} (a b : List (MajoranaLabel n)) :
    majoranaWord (a ++ b) = majoranaWord a * majoranaWord b := by
  simp [majoranaWord]

/-- Every closed-support test applies to a whole even word, including
repeated labels. If one label occurs an odd number of times, conjugation
by its generator reverses the complete product. -/
theorem majorana_even_word_trace_zero_of_odd_count {n : ℕ} (l : List (MajoranaLabel n))
    (a : MajoranaLabel n) (hl : Even l.length) (ha : Odd (l.count a)) :
    (majoranaWord l).trace = 0 := by
  have he := List.length_eq_length_filter_add (l := l) (fun b => decide (b ≠ a))
  have hh : (l.filter (fun b => !decide (b ≠ a))).length = l.count a := by
    rw [List.count_eq_countP, List.countP_eq_length_filter]
    congr 2
    funext b
    by_cases h : b = a <;> simp [h]
  rw [hh] at he
  obtain ⟨j, hj⟩ := hl
  obtain ⟨k, hk⟩ := ha
  have hv : (l.filter (fun b => decide (b ≠ a))).length = 2 * (j-k-1) + 1 := by omega
  have hs : (-1 : ℂ)^((l.filter (fun b => decide (b ≠ a))).length) = -1 := by
    rw [hv, pow_succ, pow_mul]
    norm_num
  have ht := congrArg Matrix.trace (majorana_conjugates_word a l)
  rw [hs, Matrix.trace_smul, smul_eq_mul, Matrix.trace_mul_comm,
    ← mul_assoc, majorana_square, one_mul] at ht
  linear_combination ht / 2

#print axioms majorana_even_word_trace_zero_of_odd_count

private theorem majorana_disjoint_generator_commute {n : ℕ} (a : MajoranaLabel n)
    (l : List (MajoranaLabel n)) (ha : a ∉ l) (hl : Even l.length) :
    Commute (majoranaMatrix a) (majoranaWord l) := by
  have hf : l.filter (fun b => decide (b ≠ a)) = l :=
    List.filter_eq_self.mpr fun b hb => decide_eq_true (fun h => ha (h ▸ hb))
  have hc := majorana_conjugates_word a l
  rw [hf, hl.neg_one_pow, one_smul] at hc
  show majoranaMatrix a * majoranaWord l = majoranaWord l * majoranaMatrix a
  calc
    _ = (majoranaMatrix a * majoranaWord l * majoranaMatrix a) * majoranaMatrix a := by
      rw [mul_assoc (majoranaMatrix a * majoranaWord l), majorana_square, mul_one]
    _ = _ := by rw [hc]

/-- In the disjoint-support part of the Gaussian pairing expansion,
even words on disjoint label supports commute as actual matrices. -/
theorem majorana_disjoint_even_commute {n : ℕ} (l r : List (MajoranaLabel n))
    (h : ∀ a ∈ l, a ∉ r) (hr : Even r.length) :
    Commute (majoranaWord l) (majoranaWord r) := by
  induction l with
  | nil => simp [majoranaWord]
  | cons a l ih =>
    change Commute (majoranaMatrix a * majoranaWord l) (majoranaWord r)
    exact (majorana_disjoint_generator_commute a r (h a (by simp)) hr).mul_left
      (ih (fun b hb => h b (List.mem_cons_of_mem _ hb)))

#print axioms majorana_disjoint_even_commute

end SixBirdsBH.Replica
