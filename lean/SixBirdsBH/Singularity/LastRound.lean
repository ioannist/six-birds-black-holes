import SixBirdsBH.Singularity.LifetimeExit

noncomputable section
namespace SixBirdsBH.Singularity
open SelfCarried

/-- An optional last round, computed inside a proved finite time window. -/
def boundedLast (P : Nat → Prop) (cutoff : Nat) : Option Nat := by
  classical
  exact if hs : ((Finset.range cutoff).filter P).Nonempty then
    some (((Finset.range cutoff).filter P).max' hs) else none

theorem boundedLast_none_iff (P : Nat → Prop) (cutoff : Nat)
    (hbound : ∀ t, P t → t < cutoff) :
    boundedLast P cutoff = none ↔ ∀ t, ¬ P t := by
  classical
  unfold boundedLast
  split_ifs with hs
  · constructor
    · intro h; cases h
    · intro h
      obtain ⟨r, hr⟩ := hs
      exact False.elim ((h r) (Finset.mem_filter.mp hr).2)
  · constructor
    · intro _ t hp
      apply hs
      exact ⟨t, by simp [hp, hbound t hp]⟩
    · intro _; rfl

theorem boundedLast_some_spec (P : Nat → Prop) (cutoff : Nat)
    (hbound : ∀ t, P t → t < cutoff) (r : Nat)
    (hr : boundedLast P cutoff = some r) :
    P r ∧ r < cutoff ∧ ∀ t, r < t → ¬ P t := by
  classical
  unfold boundedLast at hr
  split_ifs at hr with hs
  · have he : ((Finset.range cutoff).filter P).max' hs = r := Option.some.inj hr
    have hm := Finset.max'_mem ((Finset.range cutoff).filter P) hs
    have hp : P r := by rw [← he]; exact (Finset.mem_filter.mp hm).2
    have hlt : r < cutoff := by
      rw [← he]
      exact Finset.mem_range.mp (Finset.mem_filter.mp hm).1
    refine ⟨hp, hlt, ?_⟩
    intro t ht hpt
    have hmem : t ∈ (Finset.range cutoff).filter P := by simp [hpt, hbound t hpt]
    have hle := Finset.le_max' ((Finset.range cutoff).filter P) t hmem
    omega

theorem boundedLast_eq_some (P : Nat → Prop) (cutoff : Nat)
    (hbound : ∀ t, P t → t < cutoff) (r : Nat) (hp : P r)
    (hafter : ∀ t, r < t → ¬ P t) : boundedLast P cutoff = some r := by
  cases heq : boundedLast P cutoff with
  | none => exact False.elim (((boundedLast_none_iff P cutoff hbound).mp heq) r hp)
  | some s =>
    have hs := boundedLast_some_spec P cutoff hbound s heq
    have hsr : s ≤ r := by
      by_contra hn
      exact hafter s (by omega) hs.1
    have hrs : r ≤ s := by
      by_contra hn
      exact hs.2.2 r (by omega) hp
    have he : s = r := by omega
    exact congrArg some he

variable {C R : Type} [Fintype C] [Fintype R] [DecidableEq C] [DecidableEq R]

theorem any_target_presence_before_cutoff {O : Operational C R} {B : Finset C}
    (ρ : Run O B (Contract.empty O)) (a : C) (T : Finset C)
    (hno : ∀ r, O.rules.output r ≠ a)
    (hreq : ∀ r, O.rules.output r ∈ T → a ∈ O.rules.realizedPremises r)
    (t : Nat) (hp : (T ∩ O.present (ρ.states t)).Nonempty) :
    t < commonCutoff O B T a := by
  by_contra hn
  have hd := targets_disjoint_after_cutoff ρ a T hno hreq t (by omega)
  obtain ⟨c, hc⟩ := hp
  exact Finset.disjoint_left.mp hd (Finset.mem_inter.mp hc).1 (Finset.mem_inter.mp hc).2

/-- Last presence of any target member, including empty and never-present T. -/
def lastAnyTarget {O : Operational C R} {B : Finset C}
    (ρ : Run O B (Contract.empty O)) (a : C) (T : Finset C) : Option Nat :=
  boundedLast (fun t => (T ∩ O.present (ρ.states t)).Nonempty) (commonCutoff O B T a)

/-- Last simultaneous presence of the whole target; a finite-last theorem
requires T nonempty because the empty target is co-present forever. -/
def lastWholeTarget {O : Operational C R} {B : Finset C}
    (ρ : Run O B (Contract.empty O)) (a : C) (T : Finset C) (_hT : T.Nonempty) : Option Nat :=
  boundedLast (fun t => T ⊆ O.present (ρ.states t)) (commonCutoff O B T a)

theorem lastAnyTarget_none_iff {O : Operational C R} {B : Finset C}
    (ρ : Run O B (Contract.empty O)) (a : C) (T : Finset C)
    (hno : ∀ r, O.rules.output r ≠ a)
    (hreq : ∀ r, O.rules.output r ∈ T → a ∈ O.rules.realizedPremises r) :
    lastAnyTarget ρ a T = none ↔ ∀ t, ¬ (T ∩ O.present (ρ.states t)).Nonempty :=
  boundedLast_none_iff _ _ (any_target_presence_before_cutoff ρ a T hno hreq)

theorem lastAnyTarget_some_spec {O : Operational C R} {B : Finset C}
    (ρ : Run O B (Contract.empty O)) (a : C) (T : Finset C)
    (hno : ∀ r, O.rules.output r ≠ a)
    (hreq : ∀ r, O.rules.output r ∈ T → a ∈ O.rules.realizedPremises r)
    (r : Nat) (hr : lastAnyTarget ρ a T = some r) :
    (T ∩ O.present (ρ.states r)).Nonempty ∧
      r < commonCutoff O B T a ∧
      ∀ t, r < t → ¬ (T ∩ O.present (ρ.states t)).Nonempty :=
  boundedLast_some_spec _ _ (any_target_presence_before_cutoff ρ a T hno hreq) r hr

theorem lastAnyTarget_original_bound {O : Operational C R} {B : Finset C}
    (ρ : Run O B (Contract.empty O)) (a : C) (T : Finset C)
    (hno : ∀ r, O.rules.output r ≠ a)
    (hreq : ∀ r, O.rules.output r ∈ T → a ∈ O.rules.realizedPremises r)
    (r : Nat) (hr : lastAnyTarget ρ a T = some r) :
    r ≤ O.lifetime a + T.sup O.lifetime - 1 := by
  have hlt := (lastAnyTarget_some_spec ρ a T hno hreq r hr).2.1
  have hs : seedLifetime O B a ≤ O.lifetime a := by
    unfold seedLifetime
    split_ifs <;> omega
  unfold commonCutoff at hlt
  omega

theorem whole_target_presence_before_cutoff {O : Operational C R} {B : Finset C}
    (ρ : Run O B (Contract.empty O)) (a : C) (T : Finset C) (hT : T.Nonempty)
    (hno : ∀ r, O.rules.output r ≠ a)
    (hreq : ∀ r, O.rules.output r ∈ T → a ∈ O.rules.realizedPremises r)
    (t : Nat) (hp : T ⊆ O.present (ρ.states t)) :
    t < commonCutoff O B T a := by
  obtain ⟨c, hc⟩ := hT
  exact any_target_presence_before_cutoff ρ a T hno hreq t
    ⟨c, Finset.mem_inter.mpr ⟨hc, hp hc⟩⟩

theorem lastWholeTarget_none_iff {O : Operational C R} {B : Finset C}
    (ρ : Run O B (Contract.empty O)) (a : C) (T : Finset C) (hT : T.Nonempty)
    (hno : ∀ r, O.rules.output r ≠ a)
    (hreq : ∀ r, O.rules.output r ∈ T → a ∈ O.rules.realizedPremises r) :
    lastWholeTarget ρ a T hT = none ↔ ∀ t, ¬ T ⊆ O.present (ρ.states t) :=
  boundedLast_none_iff _ _ (whole_target_presence_before_cutoff ρ a T hT hno hreq)

theorem lastWholeTarget_some_spec {O : Operational C R} {B : Finset C}
    (ρ : Run O B (Contract.empty O)) (a : C) (T : Finset C) (hT : T.Nonempty)
    (hno : ∀ r, O.rules.output r ≠ a)
    (hreq : ∀ r, O.rules.output r ∈ T → a ∈ O.rules.realizedPremises r)
    (r : Nat) (hr : lastWholeTarget ρ a T hT = some r) :
    T ⊆ O.present (ρ.states r) ∧ r < commonCutoff O B T a ∧
      ∀ t, r < t → ¬ T ⊆ O.present (ρ.states t) :=
  boundedLast_some_spec _ _ (whole_target_presence_before_cutoff ρ a T hT hno hreq) r hr

end SixBirdsBH.Singularity
