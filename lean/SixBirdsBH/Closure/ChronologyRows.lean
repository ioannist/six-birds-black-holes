import SixBirdsBH.Closure.TemporalProgram
import SixBirdsBH.Closure.HistoryRows

/-! Earned retained prefixes of an ACTUAL complete instrument chronology.
Only its visible chronological outcomes are encoded. The action tags are the
known fixed program syntax, not latent source labels; private Kraus indices
remain summed by the actual instrument. Prefix coherence, initial constancy
and final faithfulness are proved from lists, then the checked finite
disintegration theorem returns the actual instrument outcome law. There is
no current-view Markov assumption or supplied target/chain-law field. -/
noncomputable section
open scoped BigOperators

namespace SixBirdsBH.Closure.ChronologyRows

open SixBirdsQGGR SixBirdsBH.Instruments
open SixBirdsBH.Closure.TemporalProgram
attribute [local instance] Classical.propDecidable

variable {A : Type} [Fintype A] [DecidableEq A]
  {Ω : A → Type} [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)]

/-- A finite tagged list of the measured chronology, with no private index
or source label inserted into a claimed faithful record. -/
def encodeHistory : (w : List A) → History (Ω:=Ω) w → List (Sigma Ω)
  | [],_ => []
  | i::w,h => ⟨i,h.1⟩ :: encodeHistory w h.2

theorem encodeHistory_length (w : List A) (h : History (Ω:=Ω) w) :
    (encodeHistory w h).length = w.length := by
  induction w with
  | nil => rfl
  | cons i w ih => simpa only [encodeHistory,List.length_cons] using congrArg Nat.succ (ih h.2)

theorem encodeHistory_injective (w : List A) : Function.Injective (encodeHistory (Ω:=Ω) w) := by
  induction w with
  | nil =>
    intro h g _
    cases h
    cases g
    rfl
  | cons i w ih =>
    intro h g he
    have hp := List.cons.inj he
    have hh : h.1 = g.1 := sigma_mk_injective hp.1
    have ht : h.2 = g.2 := ih hp.2
    exact Prod.ext hh ht

theorem encodeHistory_append (u v : List A) (h : History (Ω:=Ω) u) (g : History (Ω:=Ω) v) :
    encodeHistory (u++v) (historyAppend u v (h,g)) = encodeHistory u h ++ encodeHistory v g := by
  induction u with
  | nil => rfl
  | cons i u ih =>
    change ⟨i,h.1⟩ :: encodeHistory (u++v) (historyAppend u v (h.2,g)) =
      ⟨i,h.1⟩ :: (encodeHistory u h.2 ++ encodeHistory v g)
    rw [ih]

theorem encodeHistory_prefix_append (u v : List A)
    (h : History (Ω:=Ω) u) (g : History (Ω:=Ω) v) :
    (encodeHistory (u++v) (historyAppend u v (h,g))).take u.length = encodeHistory u h := by
  rw [encodeHistory_append,← encodeHistory_length u h,List.take_left]

/-- A fixed finite prefix carrier for the whole word; prefixes at different
times share its type, so coherence needs no dependent casts. -/
abbrev Prefix (w : List A) :=
  {v : List (Sigma Ω) // v ∈ boundedWords w.length}

instance prefixFintype (w : List A) : Fintype (Prefix (Ω:=Ω) w) := inferInstance
instance prefixDecidable (w : List A) : DecidableEq (Prefix (Ω:=Ω) w) := Classical.decEq _

def project (w : List A) (t : ℕ) (h : History (Ω:=Ω) w) : Prefix (Ω:=Ω) w :=
  ⟨(encodeHistory w h).take t, by
    apply (mem_boundedWords _ _).mpr
    simp only [List.length_take,encodeHistory_length]
    exact Nat.min_le_right _ _⟩

def truncate (w : List A) (t : ℕ) (v : Prefix (Ω:=Ω) w) : Prefix (Ω:=Ω) w :=
  ⟨v.val.take t, by
    apply (mem_boundedWords _ _).mpr
    have hv := (mem_boundedWords v.val w.length).mp v.property
    simp only [List.length_take]
    exact (Nat.min_le_right _ _).trans hv⟩

theorem project_coherent (w : List A) (t : ℕ) (h : History (Ω:=Ω) w) :
    project w t h = truncate w t (project w (t+1) h) := by
  apply Subtype.ext
  simp [project,truncate,List.take_take,Nat.min_eq_left (Nat.le_succ t)]

theorem project_initial_constant (w : List A) (h g : History (Ω:=Ω) w) :
    project w 0 h = project w 0 g := by
  apply Subtype.ext
  simp [project]

theorem project_final_value (w : List A) (h : History (Ω:=Ω) w) :
    (project w w.length h).val = encodeHistory w h := by
  change (encodeHistory w h).take w.length = encodeHistory w h
  exact List.take_of_length_le (by rw [encodeHistory_length])

theorem project_final_faithful (w : List A) :
    Function.Injective (project (Ω:=Ω) w w.length) := by
  intro h g he
  apply encodeHistory_injective w
  have hv := congrArg Subtype.val he
  simpa only [project_final_value] using hv

variable {I : Type} [Fintype I] [DecidableEq I]
  {K : A → Type} [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)]

/-- A true prefix event in the complete outcome law is the original
prefix instrument probability. This earns its physical chronology meaning,
including inserted-operation backaction and zero-probability prefixes. -/
theorem actual_prefix_mass (M : ∀ i : A, Instrument I I (Ω i) (K i))
    (u v : List A) (rho : Density I) (h : History (Ω:=Ω) u) :
    (∑ z : History (Ω:=Ω) (u++v),
      if (encodeHistory (u++v) z).take u.length = encodeHistory u h then
        (chronology M (u++v)).probability z rho else 0) =
      (chronology M u).probability h rho := by
  rw [← (historyAppend (Ω:=Ω) u v).sum_comp]
  simp only [Fintype.sum_prod_type,encodeHistory_prefix_append,
    (encodeHistory_injective u).eq_iff]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true]
  exact chronology_prefix_probability M u v h rho

/-- Total rows are BUILT from the actual complete instrument law. Every
private Kraus alternative is already summed in that law, never encoded as
a purported measured prefix. Null rows keep the accepted prior fallback. -/
def chronologyRow (M : ∀ i : A, Instrument I I (Ω i) (K i)) (w : List A)
    (rho : Density I) (t : ℕ) (x : Prefix (Ω:=Ω) w) : FiniteLaw (Prefix (Ω:=Ω) w) :=
  HistoryRows.row ((chronology M w).outcomeLaw rho) (project w) t x

def chronologyChainLaw (M : ∀ i : A, Instrument I I (Ω i) (K i)) (w : List A)
    (rho : Density I) : FiniteLaw (History (Ω:=Ω) w) :=
  HistoryRows.chainLaw ((chronology M w).outcomeLaw rho) (project w) (truncate w)
    (project_coherent w) (project_initial_constant w) w.length (project_final_faithful w)

/-- All coherence/faithfulness premises of chain_return are earned above.
The conclusion is the ACTUAL complete chronology's Born probability,
including histories of zero mass; no positivity premise is present. -/
theorem chronology_chain_mass (M : ∀ i : A, Instrument I I (Ω i) (K i)) (w : List A)
    (rho : Density I) (h : History (Ω:=Ω) w) :
    (∏ t ∈ Finset.range w.length,
      (chronologyRow M w rho t (project w t h)).mass (project w (t+1) h)) =
      (chronology M w).probability h rho :=
  HistoryRows.chain_return ((chronology M w).outcomeLaw rho) (project w) (truncate w)
    (project_coherent w) (project_initial_constant w) w.length (project_final_faithful w) h

/-- Earned original temporal law return, not a generic supplied family of
projection maps or an iterated current-view Bayes table. -/
theorem chronology_chainLaw_eq (M : ∀ i : A, Instrument I I (Ω i) (K i)) (w : List A)
    (rho : Density I) : chronologyChainLaw M w rho = (chronology M w).outcomeLaw rho :=
  HistoryRows.chainLaw_eq ((chronology M w).outcomeLaw rho) (project w) (truncate w)
    (project_coherent w) (project_initial_constant w) w.length (project_final_faithful w)

/-- Every declared free classical handler of the SAME complete visible
chronology returns its actual physical instrument law. -/
theorem chronology_handler_return {B : Type} [Fintype B] [DecidableEq B]
    (M : ∀ i : A, Instrument I I (Ω i) (K i)) (w : List A) (rho : Density I)
    (decode : History (Ω:=Ω) w → B) :
    (chronologyChainLaw M w rho).push decode = ((chronology M w).outcomeLaw rho).push decode := by
  rw [chronology_chainLaw_eq]

#print axioms encodeHistory
#print axioms encodeHistory_length
#print axioms encodeHistory_injective
#print axioms encodeHistory_append
#print axioms encodeHistory_prefix_append
#print axioms Prefix
#print axioms prefixFintype
#print axioms prefixDecidable
#print axioms project
#print axioms truncate
#print axioms project_coherent
#print axioms project_initial_constant
#print axioms project_final_value
#print axioms project_final_faithful
#print axioms actual_prefix_mass
#print axioms chronologyRow
#print axioms chronologyChainLaw
#print axioms chronology_chain_mass
#print axioms chronology_chainLaw_eq
#print axioms chronology_handler_return

end SixBirdsBH.Closure.ChronologyRows
