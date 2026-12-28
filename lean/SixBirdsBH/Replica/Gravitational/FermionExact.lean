import SixBirdsBH.Replica.Gravitational.FermionReduce

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.Fermion
open SixBirdsBH.Evaporation Matrix Filter MeasureTheory
open scoped BigOperators Matrix Topology ComplexConjugate
set_option maxHeartbeats 580000
variable {n m k d : ℕ}


variable {S U V : Finset (MajoranaLabel n)} {X Y : Mat n}
variable {l r : List (MajoranaLabel n)} {a b : MajoranaLabel n}

variable {s : Fin m → Fin m → Bool} {i j : Fin m}
variable {e : Fin m × Fin d ↪ MajoranaLabel n}
variable {h : m ≤ d} {u v : Fin d}

variable {f : Fin m → ℕ}

variable (e : Fin m × Fin d ↪ MajoranaLabel n) (s : Fin m → Fin m → Bool)
  (h : m ≤ d) (hf : Fits m d f)

def tr (X : Mat n) := X.trace / (Fintype.card (Basis (Fin n)) : ℂ)

theorem real_trace (X : Mat n) : τ X = (tr X).re := by
  rw [τ,tr,←Complex.ofReal_natCast,Complex.div_ofReal_re]

include hf in
theorem exact_spin (w : List (Fin m)) :
    tr (word (site e s h f) w) = tr (synchronizedSpinWord s w) ∧
    (¬Even w.length → tr (word (site e s h f) w) = 0) := by
  induction w using (measure (fun w : List (Fin m) => w.length)).wf.induction with
  | h w ih =>
    cases w with
    | nil =>
      simp only [word_nil,synchronizedSpinWord,List.map_nil,List.prod_nil,tr,
        Matrix.trace_one,List.length_nil,Even.zero,not_true_eq_false,IsEmpty.forall_iff,and_true]
      rw [div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero),div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
    | cons i w =>
      by_cases hi : i ∈ w
      · obtain ⟨l,r,rfl⟩ := List.append_of_mem hi
        have hrec := ih (l++r) (by change (l++r).length < (i::(l++i::r)).length; simp)
        rw [reduce e s h hf,synchronized_spin_remove_pair]
        have he (c : ℂ) {k : ℕ} (X : Mat k) : tr (c • X) = c * tr X :=
          by rw [tr,tr,trace_smul,smul_eq_mul,mul_div_assoc]
        rw [he,he]
        refine ⟨congrArg (_ * ·) hrec.1,fun ho => ?_⟩
        have hw : ¬ Even (l++r).length := by
          simp only [List.length_cons,List.length_append,Nat.even_iff] at ho ⊢
          omega
        rw [hrec.2 hw,mul_zero]
      have hcnt : Odd ((i :: w).count i) := by
        rw [List.count_cons_self,List.count_eq_zero_of_not_mem hi];decide
      simp only [tr,isolated e s h hf hi,synchronized_spin_odd_trace_zero s _ i hcnt,zero_div,
        implies_true,and_self]

#print axioms real_trace
#print axioms exact_spin
end SixBirdsBH.Replica.Gravitational.Fermion
