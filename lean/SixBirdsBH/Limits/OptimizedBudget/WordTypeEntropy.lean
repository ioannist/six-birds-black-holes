import SixBirdsBH.Limits.OptimizedBudget.WordTypeCounts
import SixBirdsBH.Limits.OptimizedBudget.BinomialEntropy

/-! Finite type entropy bounds in NATS, for actual histogram classes.
Repeated binary splitting earns the multinomial estimate; neither a type
cardinality, a mode, nor an entropy/probability bound is supplied as a field.
Zero counts and the empty word are included explicitly. -/
noncomputable section
open scoped BigOperators
namespace SixBirdsBH.Limits.OptimizedBudget
variable {A T : Type*} [Fintype A] [DecidableEq A] [Fintype T] [DecidableEq T]

def compositionEntropy (c : A→ℕ) (n : ℕ) : ℝ :=
  -(∑a,((c a : ℝ)/n)*Real.log ((c a : ℝ)/n))

private def typeLogWeight (s : Finset A) (c : A→ℕ) : ℝ :=
  ((s.sum c : ℕ) : ℝ)*Real.log ((s.sum c : ℕ) : ℝ)-∑a∈s,(c a : ℝ)*Real.log (c a : ℝ)

private theorem binary_log_chain (x y : ℕ) :
    ((x+y : ℕ) : ℝ)*Real.binEntropy ((x : ℝ)/(x+y : ℕ)) =
      ((x+y : ℕ) : ℝ)*Real.log ((x+y : ℕ) : ℝ)-
        (x : ℝ)*Real.log (x : ℝ)-(y : ℝ)*Real.log (y : ℝ) := by
  by_cases hx : x=0
  · subst x
    simp
  by_cases hy : y=0
  · subst y
    have hn : (x : ℝ)≠0 := by exact_mod_cast hx
    simp [hn]
  have hxp : (0 : ℝ)<x := by exact_mod_cast Nat.pos_of_ne_zero hx
  have hyp : (0 : ℝ)<y := by exact_mod_cast Nat.pos_of_ne_zero hy
  have hn : (0 : ℝ)<((x+y : ℕ) : ℝ) := by positivity
  have hs : 1-(x : ℝ)/(x+y : ℕ)=(y : ℝ)/(x+y : ℕ) := by
    push_cast
    field_simp
    <;> ring
  rw [Real.binEntropy,hs,Real.log_inv,Real.log_inv,
    Real.log_div (ne_of_gt hxp) (ne_of_gt hn),
    Real.log_div (ne_of_gt hyp) (ne_of_gt hn)]
  push_cast
  field_simp
  <;> ring

private theorem type_log_insert (s : Finset A) (c : A→ℕ) (a : A) (ha : a∉s) :
    typeLogWeight (insert a s) c =
      ((c a+s.sum c : ℕ) : ℝ)*Real.binEntropy ((c a : ℝ)/(c a+s.sum c : ℕ))+
        typeLogWeight s c := by
  rw [binary_log_chain]
  simp only [typeLogWeight,Finset.sum_insert ha,Nat.cast_add]
  ring

private theorem zero_sum_entries (s : Finset A) (c : A→ℕ) (hz : s.sum c=0)
    (a : A) (ha : a∈s) : c a=0 := by
  have h : c a≤s.sum c := Finset.single_le_sum (f:=c) (fun _ _=>Nat.zero_le _) ha
  rw [hz] at h
  exact Nat.eq_zero_of_le_zero h

private theorem type_log_zero (s : Finset A) (c : A→ℕ) (hz : s.sum c=0) :
    typeLogWeight s c=0 := by
  unfold typeLogWeight
  rw [hz]
  simp only [Nat.cast_zero,zero_mul,zero_sub,neg_eq_zero]
  apply Finset.sum_eq_zero
  intro a ha
  rw [zero_sum_entries s c hz a ha]
  simp

private theorem multinomial_zero_sum (s : Finset A) (c : A→ℕ) (hz : s.sum c=0) :
    Nat.multinomial s c=1 := by
  calc
    _=Nat.multinomial s (fun _=>0) :=
      Nat.multinomial_congr (fun a ha=>zero_sum_entries s c hz a ha)
    _=1 := by simp [Nat.multinomial]

/-- Iterative binary splits pay at most one factor (n+1) per letter. -/
private theorem multinomial_log_bounds (s : Finset A) (c : A→ℕ) :
    Real.exp (typeLogWeight s c)/(((s.sum c : ℕ) : ℝ)+1)^s.card ≤ (Nat.multinomial s c : ℝ) ∧
      (Nat.multinomial s c : ℝ) ≤ Real.exp (typeLogWeight s c) := by
  induction s using Finset.induction with
  | empty => simp [typeLogWeight]
  | @insert a s ha ih =>
    let m := s.sum c
    let n := c a+m
    have hnSum : (insert a s).sum c=n := by rw [Finset.sum_insert ha]
    by_cases hn : n=0
    · have hz : (insert a s).sum c=0 := hnSum.trans hn
      rw [type_log_zero _ _ hz,multinomial_zero_sum _ _ hz,hz]
      simp
    have hp : 0<n := Nat.pos_of_ne_zero hn
    have hc := choose_entropy_bounds n (c a) hp (by dsimp [n]; omega)
    let E := Real.exp ((n : ℝ)*Real.binEntropy ((c a : ℝ)/n))
    let F := Real.exp (typeLogWeight s c)
    have hexp : Real.exp (typeLogWeight (insert a s) c)=E*F := by
      rw [type_log_insert s c a ha,Real.exp_add]
    have hmn : m≤n := by dsimp [n]; omega
    have hpow : ((m : ℝ)+1)^s.card ≤ ((n : ℝ)+1)^s.card :=
      pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.succ_le_succ hmn) _
    have hf : F/((n : ℝ)+1)^s.card ≤ (Nat.multinomial s c : ℝ) := by
      have hdiv : F/((n : ℝ)+1)^s.card ≤ F/((m : ℝ)+1)^s.card :=
        div_le_div_of_nonneg_left (Real.exp_nonneg _) (by positivity) hpow
      exact hdiv.trans ih.1
    have hprod : (E/((n : ℝ)+1))*(F/((n : ℝ)+1)^s.card) ≤
        (n.choose (c a) : ℝ)*(Nat.multinomial s c : ℝ) :=
      mul_le_mul hc.1 hf (by positivity) (Nat.cast_nonneg _)
    constructor
    · calc
        Real.exp (typeLogWeight (insert a s) c)/
            ((((insert a s).sum c : ℕ) : ℝ)+1)^(insert a s).card =
            (E/((n : ℝ)+1))*(F/((n : ℝ)+1)^s.card) := by
          rw [hexp,hnSum,Finset.card_insert_of_notMem ha,pow_succ]
          field_simp
          <;> ring
        _ ≤ (n.choose (c a) : ℝ)*(Nat.multinomial s c : ℝ) := hprod
        _ = (Nat.multinomial (insert a s) c : ℝ) := by
          rw [Nat.multinomial_insert ha,Nat.cast_mul]
          <;> rfl
    · calc
        (Nat.multinomial (insert a s) c : ℝ) =
            (n.choose (c a) : ℝ)*(Nat.multinomial s c : ℝ) := by
          rw [Nat.multinomial_insert ha,Nat.cast_mul]
          <;> rfl
        _ ≤ E*F := mul_le_mul hc.2 ih.2 (Nat.cast_nonneg _) (Real.exp_nonneg _)
        _ = Real.exp (typeLogWeight (insert a s) c) := hexp.symm

/-- The log-weight is the STANDARD entropy of c/n, not a surrogate rate. -/
private theorem type_log_entropy (c : A→ℕ) (n : ℕ) (hsize : (∑a,c a)=n) :
    typeLogWeight Finset.univ c=(n : ℝ)*compositionEntropy c n := by
  by_cases hn : n=0
  · rw [hn] at hsize ⊢
    rw [type_log_zero _ _ hsize]
    simp
  have hnR : (n : ℝ)≠0 := by exact_mod_cast hn
  have hterm (a : A) : (n : ℝ)*(-(((c a : ℝ)/n)*Real.log ((c a : ℝ)/n))) =
      (c a : ℝ)*Real.log n-(c a : ℝ)*Real.log (c a : ℝ) := by
    by_cases ha : c a=0
    · simp [ha]
    have haR : (c a : ℝ)≠0 := by exact_mod_cast ha
    rw [Real.log_div haR hnR]
    field_simp
    <;> ring
  symm
  calc
    (n : ℝ)*compositionEntropy c n =
        ∑a,(n : ℝ)*(-(((c a : ℝ)/n)*Real.log ((c a : ℝ)/n))) := by
      simp only [compositionEntropy,Finset.mul_sum,Finset.sum_neg_distrib,mul_neg]
    _ = ∑a,((c a : ℝ)*Real.log n-(c a : ℝ)*Real.log (c a : ℝ)) :=
      Finset.sum_congr rfl (fun a _=>hterm a)
    _ = typeLogWeight Finset.univ c := by
      rw [Finset.sum_sub_distrib,←Finset.sum_mul,←Nat.cast_sum,hsize]
      simp only [typeLogWeight,hsize]

theorem multinomial_entropy_bounds (c : A→ℕ) :
    Real.exp (((∑a,c a : ℕ) : ℝ)*compositionEntropy c (∑a,c a)) /
        (((∑a,c a : ℕ) : ℝ)+1)^Fintype.card A ≤ (Nat.multinomial Finset.univ c : ℝ) ∧
      (Nat.multinomial Finset.univ c : ℝ) ≤
        Real.exp (((∑a,c a : ℕ) : ℝ)*compositionEntropy c (∑a,c a)) := by
  have h := multinomial_log_bounds Finset.univ c
  rw [type_log_entropy c _ rfl] at h
  simpa only [Finset.card_univ] using h

/-- Actual finite word-type sandwich, including n=0 and every zero count. -/
theorem word_type_entropy_bounds (c : A→ℕ) (hsize : (∑a,c a)=Fintype.card T) :
    Real.exp ((Fintype.card T : ℝ)*compositionEntropy c (Fintype.card T)) /
        ((Fintype.card T : ℝ)+1)^Fintype.card A ≤ (Fintype.card (WordType T c) : ℝ) ∧
      (Fintype.card (WordType T c) : ℝ) ≤
        Real.exp ((Fintype.card T : ℝ)*compositionEntropy c (Fintype.card T)) := by
  rw [word_type_card c hsize]
  simpa only [hsize] using multinomial_entropy_bounds c

end SixBirdsBH.Limits.OptimizedBudget
