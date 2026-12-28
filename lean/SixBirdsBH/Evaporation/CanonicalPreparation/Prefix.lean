import SixBirdsBH.Evaporation.CanonicalPreparation.Production
import SixBirdsBH.Evaporation.ScheduleWireBridge

/-! The actual legal suffix acts on numeric q<n and is identity on the
separately tagged Ref/E_F block. The operator theorem is for arbitrary states;
it cannot be discharged merely by symmetry of a Bell source. Radiation masks
are constructed from the original order/cut, not supplied by a desired readout.
-/
noncomputable section
namespace SixBirdsBH.Evaporation.CanonicalPreparation
open SixBirdsBH.Evaporation SixBirdsBH.Certificates SixBirdsQGGR
open scoped Matrix Kronecker

def physicalEmbedding (n N : ℕ) (h : n ≤ N) : Fin n ↪ Fin N where
  toFun q := ⟨q.val, by omega⟩
  inj' x y hxy := by
    apply Fin.ext
    exact congrArg (fun q : Fin N => q.val) hxy

def physicalEnvironmentChart (n e N : ℕ) (h : n+e=N) : (Fin n ⊕ Fin e) ≃ Fin N :=
  finSumFinEquiv.trans (resizeFin h)

/-- Full physical block action, not an identity only on the prepared state. -/
theorem physicalWord_matrix {n e N : ℕ} (h : n+e=N) (word : List (CliffordGate (Fin n))) :
    cliffordCircuitMatrix (word.map (CliffordGate.map (physicalEmbedding n N (by omega)))) =
      relocate (wireBasisEquiv (physicalEnvironmentChart n e N h))
        (tensorOnSum (cliffordCircuitMatrix word) (1 : CMatrix (Basis (Fin e)) _)) := by
  have hg (g : CliffordGate (Fin n)) :
      g.map (physicalEmbedding n N (by omega)) =
        (g.map (Function.Embedding.inl : Fin n ↪ Fin n ⊕ Fin e)).map
          (physicalEnvironmentChart n e N h).toEmbedding := by
    cases g <;> rfl
  have hw : word.map (CliffordGate.map (physicalEmbedding n N (by omega))) =
      (word.map (CliffordGate.map Function.Embedding.inl)).map
        (CliffordGate.map (physicalEnvironmentChart n e N h).toEmbedding) := by
    rw [List.map_map]
    congr 1
    funext g
    exact hg g
  rw [hw,cliffordWord_map_equiv,cliffordWord_map_inl]

def legalPrefix {n N : ℕ} {order : Fin n ≃ Fin n} (S : LegalSchedule order)
    (t : ℕ) (hN : n ≤ N) : List (CliffordGate (Fin N)) :=
  (S.compiled t).map (CliffordGate.map (physicalEmbedding n N hN))

theorem legalPrefix_matrix {n e N : ℕ} {order : Fin n ≃ Fin n}
    (S : LegalSchedule order) (t : ℕ) (h : n+e=N) :
    cliffordCircuitMatrix (legalPrefix S t (show n ≤ N by omega)) =
      relocate (wireBasisEquiv (physicalEnvironmentChart n e N h))
        (tensorOnSum (S.cumulative t) (1 : CMatrix (Basis (Fin e)) _)) := by
  rw [legalPrefix,physicalWord_matrix h,S.compiled_matrix]

theorem physicalEmbedding_support {n N : ℕ} (h : n ≤ N)
    (g : CliffordGate (Fin n)) (q : Fin N) (hq : q ∈ (g.map (physicalEmbedding n N h)).support) :
    q.val < n := by
  cases g with
  | single sg p =>
    simp only [CliffordGate.map,CliffordGate.support,Finset.mem_singleton] at hq
    subst q
    exact p.isLt
  | cx c t hct =>
    simp only [CliffordGate.map,CliffordGate.support,Finset.mem_insert,Finset.mem_singleton] at hq
    rcases hq with rfl | rfl
    · exact c.isLt
    · exact t.isLt

/-- Physical diary is FIRST D summand. The second D summand is Ref. -/
theorem quantumChart_physical_diary (n m k : ℕ) (h : m+k ≤ n) (q : Fin m) :
    (quantumChart n m k h (.inl (.inl q))).val = q.val := rfl

theorem quantumChart_physical_formation (n m k : ℕ) (h : m+k ≤ n) (q : Fin k) :
    (quantumChart n m k h (.inr (.inl q))).val = m+q.val := rfl

def maskList {n : ℕ} (flags : Fin n → Bool) : List (Fin n) → ℕ
  | [] => 0
  | q::qs => (if flags q then 2^q.val else 0) ||| maskList flags qs

theorem maskList_bits {n : ℕ} (flags : Fin n → Bool) (wires : List (Fin n)) (j : Fin n) :
    (maskList flags wires).testBit j.val = wires.any (fun q => flags q && decide (q=j)) := by
  induction wires with
  | nil => simp [maskList]
  | cons q qs ih =>
    rw [maskList,Nat.testBit_or,ih,List.any_cons]
    by_cases hq : q=j
    · subst q
      cases hf : flags j <;> simp [hf,Nat.testBit_two_pow]
    · have hv : q.val ≠ j.val := fun he => hq (Fin.ext he)
      cases hf : flags q <;> simp [hf,hq,hv,Nat.testBit_two_pow]

theorem maskList_bound {n : ℕ} (flags : Fin n → Bool) (wires : List (Fin n)) :
    maskList flags wires < 2^n := by
  induction wires with
  | nil => exact Nat.two_pow_pos n
  | cons q qs ih =>
    apply Nat.or_lt_two_pow _ ih
    cases hf : flags q
    · simp [hf]
    · simpa [hf] using Nat.pow_lt_pow_right (by decide : 1 < 2) q.isLt

theorem maskList_all_bits {n : ℕ} (flags : Fin n → Bool) (j : Fin n) :
    (maskList flags (List.finRange n)).testBit j.val = flags j := by
  have he : ((maskList flags (List.finRange n)).testBit j.val = true) ↔ flags j = true := by
    rw [maskList_bits]
    simp [List.any_eq_true,Bool.and_eq_true]
  cases ha : (maskList flags (List.finRange n)).testBit j.val <;>
    cases hb : flags j <;> simp_all

/-- Actual original emitted subset under order, including absorbing t≥n. -/
def radiationMask {n : ℕ} (order : Fin n ≃ Fin n) (t : ℕ) : ℕ :=
  maskList (fun q => decide ((order q).val < t)) (List.finRange n)

theorem radiationMask_bits {n : ℕ} (order : Fin n ≃ Fin n) (t : ℕ) (q : Fin n) :
    (radiationMask order t).testBit q.val = decide ((order q).val < t) :=
  maskList_all_bits _ q

theorem radiationMask_bound {n : ℕ} (order : Fin n ≃ Fin n) (t : ℕ) :
    radiationMask order t < 2^n := maskList_bound _ _

/-- Every Ref/E_F index is ≥n; the actual original cut excludes all of them,
regardless of Bell symmetry and including arbitrary formation purification. -/
theorem radiationMask_environment {n : ℕ} (order : Fin n ≃ Fin n) (t i : ℕ) (hi : n ≤ i) :
    (radiationMask order t).testBit i = false := by
  apply Nat.testBit_eq_false_of_lt
  exact (radiationMask_bound order t).trans_le (Nat.pow_le_pow_right (by decide) hi)

/-- Exact production API fences. The total mathematical constructions above
also have n=0/high-label extensions; this predicate does not accept them. -/
def ProductionValid (n m k diary formation : ℕ) (quantum purify : Bool) : Prop :=
  1 ≤ n ∧ m+k ≤ n ∧ diary < 2^m ∧ formation < 2^k ∧
    (quantum = true → diary=0) ∧ (purify = true → formation=0)

#print axioms physicalWord_matrix
#print axioms legalPrefix_matrix
#print axioms physicalEmbedding_support
#print axioms quantumChart_physical_diary
#print axioms radiationMask_bits
#print axioms radiationMask_bound
#print axioms radiationMask_environment
end SixBirdsBH.Evaporation.CanonicalPreparation
