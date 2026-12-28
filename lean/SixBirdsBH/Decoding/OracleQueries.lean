import SixBirdsBH.Decoding.OracleSource.Oracle.DecisionTree
import SixBirdsBH.Decoding.OracleSource.Search.OR

/-! Exact deterministic classical oracle queries only. The hidden mask is not
an ordinary input: Empty excludes every inputQuery constructor. A total finite
Tree may query adaptively and repeat coordinates. Its actual source evaluator
and trace determine every answer and query bill below. -/
namespace SixBirdsBH.Decoding.OracleQueries
open SixBirdsBH.Decoding.OracleSource.Oracle.DecisionTree
open SixBirdsBH.Decoding.OracleSource.Search.OR

abbrev OTree (n : Nat) (O : Type) := Tree Empty (Fin n) O

def emptyRead (v : Empty) : Bool := nomatch v

def run {n : Nat} {O : Type} (t : OTree n O) (x : BoolVector n) : O :=
  Tree.eval emptyRead x t

def queries {n : Nat} {O : Type} : OTree n O → BoolVector n → List (Fin n)
  | .leaf _, _ => []
  | .inputQuery v _ _, _ => nomatch v
  | .oracleQuery q l r, x => q :: if x q then queries r x else queries l x

/-- Query cost is the actual upstream evaluator's charged oracle-event count. -/
theorem actual_trace_queries {n : Nat} {O : Type} (t : OTree n O) (x : BoolVector n) :
    Tree.oracleCount (Tree.trace emptyRead x t) = (queries t x).length := by
  induction t with
  | leaf v => rfl
  | inputQuery v l r il ir => exact nomatch v
  | oracleQuery q l r il ir =>
    cases h : x q <;> simp [Tree.trace,Tree.oracleCount,queries,h,il,ir,Nat.add_comm]

/-- Actual evaluator information flow: agreement on this run's coordinates
forces the same result. The transcript is earned from the syntax. -/
theorem transcript_agreement {n : Nat} {O : Type} (t : OTree n O)
    (x y : BoolVector n) (h : ∀ i ∈ queries t x, x i=y i) : run t x=run t y := by
  induction t with
  | leaf v => rfl
  | inputQuery v l r il ir => exact nomatch v
  | oracleQuery q l r il ir =>
    have hq : x q=y q := h q (by simp [queries])
    cases hx : x q with
    | false =>
      have hy : y q=false := hq.symm.trans hx
      have ht : ∀ i ∈ queries l x, x i=y i := by
        intro i hi
        exact h i (by simp [queries,hx,hi])
      simpa [run,Tree.eval,hx,hy] using il ht
    | true =>
      have hy : y q=true := hq.symm.trans hx
      have ht : ∀ i ∈ queries r x, x i=y i := by
        intro i hi
        exact h i (by simp [queries,hx,hi])
      simpa [run,Tree.eval,hx,hy] using ir ht

/-- If coordinate i was not queried on zero, the actual zero and one-hot
runs cannot be distinguished, independently of behavior at other masks. -/
theorem missing_coordinate_collision {n : Nat} {O : Type} (t : OTree n O) (i : Fin n)
    (hm : i ∉ queries t (allFalse n)) : run t (allFalse n)=run t (oneHot i) := by
  apply transcript_agreement
  intro j hj
  have hji : j≠i := by
    intro he
    subst j
    exact hm hj
  simp [allFalse,oneHot,hji]

/-- The source-supported promise is only zero plus every one-hot, with no
assumption about unrepresented masks. This stronger information-flow form
will be used for the actual three-source adapter at n=2. -/
theorem zero_onehot_covers {n : Nat} (t : OTree n Bool)
    (hz : run t (allFalse n)=false) (hh : ∀ i, run t (oneHot i)=true) :
    ∀ i, i∈queries t (allFalse n) := by
  intro i
  by_contra hm
  have he := missing_coordinate_collision t i hm
  rw [hz,hh i] at he
  cases he

theorem zero_onehot_lower {n : Nat} (t : OTree n Bool)
    (hz : run t (allFalse n)=false) (hh : ∀ i, run t (oneHot i)=true) :
    n ≤ Tree.oracleCount (Tree.trace emptyRead (allFalse n) t) := by
  rw [actual_trace_queries]
  have hall : (queries t (allFalse n)).toFinset=Finset.univ := by
    ext i
    simp [zero_onehot_covers t hz hh i]
  calc n=(Finset.univ : Finset (Fin n)).card := by simp
       _=(queries t (allFalse n)).toFinset.card := by rw [hall]
       _ ≤ (queries t (allFalse n)).length := List.toFinset_card_le _

abbrev DecisionCorrect {n : Nat} (t : OTree n Bool) : Prop :=
  ∀ x, run t x=decide (∃ i, x i=true)

/-- Only the correctness specification is supplied; the crucial all-false
information-flow hypothesis of the imported endpoint is derived. -/
def actualDecider {n : Nat} (t : OTree n Bool) (hc : DecisionCorrect t) : ExactORDecider n where
  decide := run t
  zeroTrace := queries t (allFalse n)
  zeroTrace_sound := by
    intro x hx
    apply (transcript_agreement t (allFalse n) x ?_).symm
    intro i hi
    exact (hx i hi).symm
  accepts_positive := by intro x hp; simp [hc x,hp]
  rejects_zero := by
    intro x hz
    have hn : ¬∃ i, x i=true := by
      rintro ⟨i,hi⟩
      simpa [hz i] using hi
    simp [hc x,hn]

/-- Literal generic all-n OR lower bound, with repeated queries charged. -/
theorem decide_all_false_covers {n : Nat} (t : OTree n Bool) (hc : DecisionCorrect t) :
    ∀ i, i ∈ queries t (allFalse n) := exactOR_zeroTrace_covers (actualDecider t hc)

theorem decide_all_false_lower {n : Nat} (t : OTree n Bool) (hc : DecisionCorrect t) :
    n  ≤  Tree.oracleCount (Tree.trace emptyRead (allFalse n) t) := by
  rw [actual_trace_queries]
  exact exactOR_zeroTrace_length_ge (actualDecider t hc)

def mapOutput {n : Nat} {O P : Type} (f : O → P) : OTree n O → OTree n P
  | .leaf v => .leaf (f v)
  | .inputQuery v _ _ => nomatch v
  | .oracleQuery q l r => .oracleQuery q (mapOutput f l) (mapOutput f r)

theorem mapped_run {n : Nat} {O P : Type} (f : O → P) (t : OTree n O) (x : BoolVector n) :
    run (mapOutput f t) x=f (run t x) := by
  induction t with
  | leaf v => rfl
  | inputQuery v l r il ir => exact nomatch v
  | oracleQuery q l r il ir =>
    cases h : x q with
    | false => simpa [run,Tree.eval,mapOutput,h] using il
    | true => simpa [run,Tree.eval,mapOutput,h] using ir

theorem mapped_queries {n : Nat} {O P : Type} (f : O → P) (t : OTree n O) (x : BoolVector n) :
    queries (mapOutput f t) x=queries t x := by
  induction t with
  | leaf v => rfl
  | inputQuery v l r il ir => exact nomatch v
  | oracleQuery q l r il ir => cases h : x q <;> simp [queries,mapOutput,h,il,ir]

/-- The output is a genuinely correct member, or a genuine covered null. -/
def FinderCorrect {n : Nat} (t : OTree n (Option (Fin n))) : Prop :=
  (∀ x i, run t x=some i → x i=true) ∧
  (∀ x, run t x=none → ∀ i, x i=false)

theorem finder_decides {n : Nat} (t : OTree n (Option (Fin n))) (hc : FinderCorrect t) :
    DecisionCorrect (mapOutput Option.isSome t) := by
  intro x
  rw [mapped_run]
  cases h : run t x with
  | none =>
    have hn : ¬∃ i, x i=true := by
      rintro ⟨i,hi⟩
      simpa [hc.2 x h i] using hi
    simp [hn]
  | some i => simp [show ∃ j, x j=true from ⟨i,hc.1 x i h⟩]

theorem find_or_none_all_false_lower {n : Nat} (t : OTree n (Option (Fin n))) (hc : FinderCorrect t) :
    n  ≤  Tree.oracleCount (Tree.trace emptyRead (allFalse n) t) := by
  have h := decide_all_false_lower (mapOutput Option.isSome t) (finder_decides t hc)
  simpa only [actual_trace_queries,mapped_queries] using h

/-- Checking an externally supplied positive certificate is literally one
whole-membership query, with no claim about implementing that oracle. -/
def checkPositive {n : Nat} (i : Fin n) : OTree n Bool :=
  .oracleQuery i (.leaf false) (.leaf true)

theorem positive_check_return {n : Nat} (i : Fin n) (x : BoolVector n) :
    run (checkPositive i) x=x i := by cases h : x i <;> simp [checkPositive,run,Tree.eval,h]

theorem positive_check_one_query {n : Nat} (i : Fin n) (x : BoolVector n) :
    Tree.oracleCount (Tree.trace emptyRead x (checkPositive i))=1 := by
  cases h : x i <;> simp [checkPositive,Tree.trace,Tree.oracleCount,h]

theorem positive_certificate_sound {n : Nat} (i : Fin n) (x : BoolVector n)
    (h : run (checkPositive i) x=true) : ∃ j, x j=true := by
  exact ⟨i,(positive_check_return i x).symm.trans h⟩

/-- With a genuine certificate index, no uniformly correct checker for its
membership bit can use zero queries on all-false. No Fin 0 index exists. -/
theorem positive_check_optimal {n : Nat} (i : Fin n) (t : OTree n Bool)
    (hc : ∀ x, run t x=x i) :
    1 ≤ Tree.oracleCount (Tree.trace emptyRead (allFalse n) t) := by
  have hm : i∈queries t (allFalse n) := by
    by_contra hnot
    have he := missing_coordinate_collision t i hnot
    rw [hc,hc] at he
    simp [allFalse,oneHot] at he
  rw [actual_trace_queries]
  exact List.length_pos_of_mem hm

/-- Constructive sharp upper bound in the same literal tree language. -/
def scan {n : Nat} : List (Fin n) → OTree n (Option (Fin n))
  | [] => .leaf none
  | i :: rest => .oracleQuery i (scan rest) (.leaf (some i))

theorem scan_some_sound {n : Nat} (is : List (Fin n)) (x : BoolVector n) (i : Fin n)
    (h : run (scan is) x=some i) : x i=true := by
  induction is with
  | nil => simp [scan,run,Tree.eval] at h
  | cons j rest ih =>
    cases hj : x j with
    | false => apply ih; simpa [scan,run,Tree.eval,hj] using h
    | true =>
      have he : j=i := by simpa [scan,run,Tree.eval,hj] using h
      exact he ▸ hj

theorem scan_none_iff {n : Nat} (is : List (Fin n)) (x : BoolVector n) :
    run (scan is) x=none ↔ ∀ i ∈ is, x i=false := by
  induction is with
  | nil => simp [scan,run,Tree.eval]
  | cons j rest ih =>
    cases hj : x j with
    | false => simpa [scan,run,Tree.eval,hj] using ih
    | true => simp [scan,run,Tree.eval,hj]

theorem scan_queries_zero {n : Nat} (is : List (Fin n)) :
    queries (scan is) (allFalse n)=is := by
  induction is with
  | nil => rfl
  | cons j rest ih => simp [scan,queries,allFalse,ih]

theorem scan_queries_bound {n : Nat} (is : List (Fin n)) (x : BoolVector n) :
    (queries (scan is) x).length ≤ is.length := by
  induction is with
  | nil => simp [scan,queries]
  | cons j rest ih => cases h : x j <;> simp [scan,queries,h] <;> omega

def fullScan (n : Nat) : OTree n (Option (Fin n)) := scan (List.ofFn id)

theorem full_scan_correct (n : Nat) : FinderCorrect (fullScan n) := by
  constructor
  · intro x i hi; exact scan_some_sound _ x i hi
  · intro x hx i
    exact (scan_none_iff (List.ofFn id) x).mp hx i (by simp)

theorem full_scan_sharp (n : Nat) :
    (∀ x, Tree.oracleCount (Tree.trace emptyRead x (fullScan n)) ≤ n) ∧
    Tree.oracleCount (Tree.trace emptyRead (allFalse n) (fullScan n))=n := by
  constructor
  · intro x; rw [actual_trace_queries]; simpa [fullScan] using scan_queries_bound (List.ofFn (fun i : Fin n => i)) x
  · rw [actual_trace_queries]; simp [fullScan,scan_queries_zero]

/-- Empty catalog: no positive certificate index; exact covered null is free. -/
theorem empty_catalog_control : run (fullScan 0) (allFalse 0)=none ∧
    Tree.oracleCount (Tree.trace emptyRead (allFalse 0) (fullScan 0))=0 := by
  simp [fullScan,scan,run,Tree.eval,Tree.trace,Tree.oracleCount]

#print axioms actual_trace_queries
#print axioms transcript_agreement
#print axioms missing_coordinate_collision
#print axioms zero_onehot_covers
#print axioms zero_onehot_lower
#print axioms actualDecider
#print axioms decide_all_false_covers
#print axioms decide_all_false_lower
#print axioms finder_decides
#print axioms find_or_none_all_false_lower
#print axioms positive_check_return
#print axioms positive_check_one_query
#print axioms positive_certificate_sound
#print axioms positive_check_optimal
#print axioms full_scan_correct
#print axioms full_scan_sharp
#print axioms empty_catalog_control
end SixBirdsBH.Decoding.OracleQueries
