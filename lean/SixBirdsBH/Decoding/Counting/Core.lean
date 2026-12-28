import Mathlib

/-! Common-carrier counting with multiplicities, followed by an exact finite
relabeling control. No decoder complexity or quantum-language completeness is
installed as a field. No arbitrary distribution on labels is identified with
uniform measure on distinct target functions. -/
noncomputable section
open scoped BigOperators
namespace SixBirdsBH.Decoding.Counting.Core

section Descent
variable {X Q Y : Type*}

def FiberConstant (q : X → Q) (t : X → Y) : Prop :=
  ∀ x z, q x = q z → t x = t z

/-- Q is one fixed reached carrier; the source target may vary. -/
def inducedTarget (q : X → Q) (hq : Function.Surjective q)
    (t : X → Y) : Q → Y := fun a => t (Function.surjInv hq a)

theorem induced_target_pullback (q : X → Q) (hq : Function.Surjective q)
    (t : X → Y) (hf : FiberConstant q t) (x : X) :
    inducedTarget q hq t (q x) = t x := by
  apply hf
  exact Function.rightInverse_surjInv hq (q x)

theorem induced_target_unique (q : X → Q) (hq : Function.Surjective q)
    (t : X → Y) (hf : FiberConstant q t) (f : Q → Y)
    (h : ∀ x, f (q x) = t x) : f = inducedTarget q hq t := by
  funext a
  obtain ⟨x,rfl⟩ := hq a
  exact (h x).trans (induced_target_pullback q hq t hf x).symm

theorem no_target_on_split_fiber (q : X → Q) (t : X → Y)
    (x z : X) (he : q x = q z) (hs : t x ≠ t z) :
    ¬∃ f : Q → Y, ∀ x, f (q x) = t x := by
  rintro ⟨f,hf⟩
  exact hs ((hf x).symm.trans ((congrArg f he).trans (hf z)))
end Descent

section Counting
variable {L T C : Type*} [DecidableEq L] [DecidableEq T] [DecidableEq C]

/-- Distinct target VALUES, not names/encodings of a target. -/
def targets (labels : Finset L) (target : L → T) : Finset T := labels.image target

def decoded (codes : Finset C) (denote : C → T) : Finset T := codes.image denote

def hits (labels : Finset L) (target : L → T) (codes : Finset C) (denote : C → T) :
    Finset T := targets labels target ∩ decoded codes denote

def successfulLabels (labels : Finset L) (target : L → T)
    (codes : Finset C) (denote : C → T) : Finset L :=
  labels.filter (fun l => target l ∈ decoded codes denote)

def multiplicity (labels : Finset L) (target : L → T) (t : T) : Nat :=
  (labels.filter (fun l => target l=t)).card

theorem distinct_target_bound (labels : Finset L) (target : L → T)
    (codes : Finset C) (denote : C → T) :
    (hits labels target codes denote).card ≤ codes.card :=
  (Finset.card_le_card Finset.inter_subset_right).trans Finset.card_image_le

theorem actual_missing_label (labels : Finset L) (target : L → T)
    (codes : Finset C) (denote : C → T)
    (h : codes.card < (targets labels target).card) :
    ∃ l ∈ labels, ∀ c ∈ codes, denote c ≠ target l := by
  have hnot : ¬targets labels target ⊆ decoded codes denote := by
    intro hh
    exact (Nat.not_le_of_lt h) ((Finset.card_le_card hh).trans Finset.card_image_le)
  obtain ⟨t,ht,hn⟩ := Set.not_subset.mp hnot
  obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp ht
  refine ⟨l,hl,?_⟩
  intro c hc he
  exact hn (Finset.mem_image.mpr ⟨c,hc,he⟩)

/-- The correct target fraction denominator is independent of multiplicities. -/
theorem target_fraction_bound (labels : Finset L) (target : L → T)
    (codes : Finset C) (denote : C → T) :
    ((hits labels target codes denote).card : ℚ) / (targets labels target).card ≤
      (codes.card : ℚ) / (targets labels target).card := by
  apply div_le_div_of_nonneg_right
  · exact_mod_cast distinct_target_bound labels target codes denote
  · positivity

/-- Exact pushforward of COUNTING measure on labels; no uniform-fiber premise. -/
theorem successful_labels_sum_multiplicities (labels : Finset L) (target : L → T)
    (codes : Finset C) (denote : C → T) :
    (successfulLabels labels target codes denote).card =
      ∑ t ∈ hits labels target codes denote, multiplicity labels target t := by
  have h := Finset.sum_card_fiberwise_eq_card_filter labels
    (hits labels target codes denote) target
  have hf : labels.filter (fun l => target l ∈ hits labels target codes denote) =
      successfulLabels labels target codes denote := by
    ext l
    simp only [Finset.mem_filter,successfulLabels,hits,Finset.mem_inter,targets]
    constructor
    · exact fun h => ⟨h.1,h.2.2⟩
    · exact fun h => ⟨h.1,Finset.mem_image_of_mem target h.1,h.2⟩
  rw [hf] at h
  exact h.symm

theorem all_labels_sum_multiplicities (labels : Finset L) (target : L → T) :
    labels.card = ∑ t ∈ targets labels target, multiplicity labels target t :=
  Finset.card_eq_sum_card_image target labels

/-- Uniform multiplicity is an earned applicability condition, not automatic
from reversible labelings or from individual targets being factorable. -/
theorem uniform_multiplicity_counts (labels : Finset L) (target : L → T)
    (codes : Finset C) (denote : C → T) (k : Nat)
    (hk : ∀ t ∈ targets labels target, multiplicity labels target t=k) :
    labels.card=(targets labels target).card*k ∧
    (successfulLabels labels target codes denote).card=
      (hits labels target codes denote).card*k := by
  constructor
  · exact (all_labels_sum_multiplicities labels target).trans (Finset.sum_const_nat hk)
  · rw [successful_labels_sum_multiplicities]
    have hh : ∀ t ∈ hits labels target codes denote, multiplicity labels target t=k :=
      fun t ht => hk t (Finset.mem_inter.mp ht).1
    rw [Finset.sum_congr rfl hh]
    simp

/-- Uniform label measure equals uniform target measure ONLY after the fiber
calculation above. Empty families are explicitly excluded for probabilities. -/
theorem uniform_multiplicity_fraction (labels : Finset L) (target : L → T)
    (codes : Finset C) (denote : C → T) (k : Nat)
    (hk : ∀ t ∈ targets labels target, multiplicity labels target t=k)
    (hL : labels.card≠0) :
    ((successfulLabels labels target codes denote).card : ℚ)/labels.card =
      ((hits labels target codes denote).card : ℚ)/(targets labels target).card := by
  obtain ⟨ha,hb⟩ := uniform_multiplicity_counts labels target codes denote k hk
  have hT : (targets labels target).card≠0 := by
    intro hz
    apply hL
    rw [ha,hz,zero_mul]
  have hLq : (labels.card : ℚ)≠0 := by exact_mod_cast hL
  have hTq : ((targets labels target).card : ℚ)≠0 := by exact_mod_cast hT
  apply (div_eq_div_iff hLq hTq).mpr
  rw [ha,hb]
  push_cast
  ring
end Counting

section ActualTwoBitLabels
/-- The first/second bit chart is fixed before the labeling family is counted. -/
def bit0 (x : Fin 4) : Bool := decide (x.val < 2)
def bit1 (x : Fin 4) : Bool := decide (x.val % 2=0)
abbrev Label := Equiv.Perm (Fin 4)
def permTarget (p : Label) : Fin 4 → Bool := fun x => bit0 (p x)
def allLabels : Finset Label := Finset.univ
def allTargets : Finset (Fin 4 → Bool) := targets allLabels permTarget

theorem reversible_labels_count : allLabels.card=24 := by
  norm_num [allLabels,Fintype.card_perm]

theorem actual_distinct_targets_count : allTargets.card=6 := by decide +kernel

theorem actual_uniform_multiplicity :
    ∀ t ∈ allTargets, multiplicity allLabels permTarget t=4 := by decide +kernel

/-- The two wire choices allowed at the zero-gate, zero-ancilla output interface.
This is a finite semantic table; a separate native output-family adapter must
identify it with QuantumCode. It is NOT a restriction of free classical parity. -/
def wireDenote (i : Fin 2) : Fin 4 → Bool := if i=0 then bit0 else bit1

theorem wire_distinct_denotations : (decoded Finset.univ wireDenote).card=2 := by
  decide +kernel

theorem wire_target_hits : (hits allLabels permTarget Finset.univ wireDenote).card=2 := by
  decide +kernel

theorem wire_label_hits : (successfulLabels allLabels permTarget Finset.univ wireDenote).card=8 := by
  decide +kernel

theorem actual_wire_target_fraction :
    ((hits allLabels permTarget Finset.univ wireDenote).card : ℚ)/allTargets.card=1/3 := by
  rw [wire_target_hits,actual_distinct_targets_count]
  norm_num

theorem actual_wire_label_fraction :
    ((successfulLabels allLabels permTarget Finset.univ wireDenote).card : ℚ)/allLabels.card=1/3 := by
  rw [wire_label_hits,reversible_labels_count]
  norm_num

def parity : Fin 4 → Bool := fun x => Bool.xor (bit0 x) (bit1 x)

theorem parity_target_exists : ∃ p : Label, permTarget p=parity := by decide +kernel

theorem parity_not_wire : ∀ i : Fin 2, wireDenote i≠parity := by decide +kernel

/-- On the SAME carrier, arbitrary truth-table processing after reading both
bits realizes every function; the counting bound is then vacuous. This is the
semantic free-postprocessing control, not a native measurement proof. -/
theorem unrestricted_postprocessing_all_targets :
    hits allLabels permTarget (Finset.univ : Finset (Fin 4 → Bool)) id=allTargets := by
  ext t
  simp [hits,allTargets,decoded]

theorem unrestricted_code_bound_vacuous :
    allTargets.card ≤ (Finset.univ : Finset (Fin 4 → Bool)).card := by
  rw [actual_distinct_targets_count]
  norm_num

/-- An intentionally skewed family: one target has three labels and another
one. Uniform label measure is 3/4; uniform distinct-target measure is 1/2. -/
def skewTarget (l : Fin 4) : Bool := decide (l.val < 3)

theorem nonuniform_label_measure_control :
    ((successfulLabels Finset.univ skewTarget ({true} : Finset Bool) id).card : ℚ)/4=3/4 ∧
    ((hits Finset.univ skewTarget ({true} : Finset Bool) id).card : ℚ)/
      (targets Finset.univ skewTarget).card=1/2 := by decide +kernel
end ActualTwoBitLabels

#print axioms induced_target_pullback
#print axioms no_target_on_split_fiber
#print axioms distinct_target_bound
#print axioms actual_missing_label
#print axioms target_fraction_bound
#print axioms successful_labels_sum_multiplicities
#print axioms uniform_multiplicity_fraction
#print axioms reversible_labels_count
#print axioms actual_distinct_targets_count
#print axioms actual_uniform_multiplicity
#print axioms actual_wire_target_fraction
#print axioms actual_wire_label_fraction
#print axioms parity_target_exists
#print axioms parity_not_wire
#print axioms unrestricted_postprocessing_all_targets
#print axioms unrestricted_code_bound_vacuous
#print axioms nonuniform_label_measure_control
end SixBirdsBH.Decoding.Counting.Core
