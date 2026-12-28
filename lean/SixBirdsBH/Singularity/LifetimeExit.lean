import SixBirdsBH.Singularity.Imports

/-!
Finite black-hole lifetime cutoff using byte-identical SelfCarried definitions.
Source provenance: lean/vendor/selfcarried_manifest.json and the reproduced
review/exploration/P36_LIFETIME_STANDALONE archive. New proofs only;
no physical clock, gravity, calibrated limit or F36 claim.
-/
namespace SixBirdsBH.Singularity
open SelfCarried
variable {C R : Type} [Fintype C] [Fintype R] [DecidableEq C] [DecidableEq R]

/-- Exact empty-contract decay over an interval with no output renewal. -/
theorem no_output_decay {O : Operational C R} {B : Finset C}
    (ρ : Run O B (Contract.empty O)) (c : C) (u n : Nat)
    (hno : ∀ j, u ≤ j → j < u+n → c ∉ (ρ.fires j).image O.rules.output) :
    ρ.states (u+n) c = ρ.states u c - n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hno' : ∀ j, u ≤ j → j < u+n → c ∉ (ρ.fires j).image O.rules.output := by
      intro j hj hlt
      exact hno j hj (by omega)
    have hlast := hno (u+n) (by omega) (by omega)
    have hs : ρ.states (u+(n+1)) c = ρ.states (u+n) c - 1 := by
      rw [Nat.add_succ, ρ.successor]
      simp [Operational.step, Contract.empty, hlast]
    rw [hs, ih hno']
    omega

/-- The actual initial bill, including an area seed absent at round zero. -/
def seedLifetime (O : Operational C R) (B : Finset C) (a : C) : Nat :=
  if a ∈ B then O.lifetime a else 0

/-- No rule outputs the area capability, so its age is exact in every run. -/
theorem area_age {O : Operational C R} {B : Finset C}
    (ρ : Run O B (Contract.empty O)) (a : C)
    (hno : ∀ r, O.rules.output r ≠ a) (t : Nat) :
    ρ.states t a = seedLifetime O B a - t := by
  have h := no_output_decay ρ a 0 t (by
    intro j _ _ hm
    obtain ⟨r, _, hr⟩ := Finset.mem_image.mp hm
    exact hno r hr)
  simpa [ρ.initial, Operational.init, seedLifetime] using h

theorem area_absent {O : Operational C R} {B : Finset C}
    (ρ : Run O B (Contract.empty O)) (a : C)
    (hno : ∀ r, O.rules.output r ≠ a) (t : Nat)
    (ht : seedLifetime O B a ≤ t) : ρ.states t a = 0 := by
  rw [area_age ρ a hno t]
  exact Nat.sub_eq_zero_of_le ht

/-- Target producers cannot fire once the required area capability expires.
The firing at index j is read at state j and produces at state j+1. -/
theorem no_target_output_after_area {O : Operational C R} {B : Finset C}
    (ρ : Run O B (Contract.empty O)) (a c : C)
    (hno : ∀ r, O.rules.output r ≠ a)
    (hreq : ∀ r, O.rules.output r = c → a ∈ O.rules.realizedPremises r)
    (j : Nat) (hj : seedLifetime O B a ≤ j) :
    c ∉ (ρ.fires j).image O.rules.output := by
  intro hm
  obtain ⟨r, hr, ho⟩ := Finset.mem_image.mp hm
  have ha := (Finset.mem_filter.mp ((ρ.admissible j).1 hr)).2 (hreq r ho)
  have hp : 0 < ρ.states j a := (Finset.mem_filter.mp ha).2
  rw [area_absent ρ a hno j hj] at hp
  omega

/-- Every target is permanently absent after the seed and its own lifetime.
No unbounded-capacity hypothesis or maximal policy is required. -/
theorem target_absent {O : Operational C R} {B : Finset C}
    (ρ : Run O B (Contract.empty O)) (a c : C)
    (hno : ∀ r, O.rules.output r ≠ a)
    (hreq : ∀ r, O.rules.output r = c → a ∈ O.rules.realizedPremises r)
    (t : Nat) (ht : seedLifetime O B a + O.lifetime c ≤ t) :
    ρ.states t c = 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le
    (by omega : seedLifetime O B a ≤ t)
  have hd := no_output_decay ρ c (seedLifetime O B a) n (by
    intro j hj _
    exact no_target_output_after_area ρ a c hno hreq j hj)
  have hb := ρ.bounded (seedLifetime O B a) c
  rw [hd]
  omega

def commonCutoff (O : Operational C R) (B T : Finset C) (a : C) : Nat :=
  seedLifetime O B a + T.sup O.lifetime

theorem targets_disjoint_after_cutoff {O : Operational C R} {B : Finset C}
    (ρ : Run O B (Contract.empty O)) (a : C) (T : Finset C)
    (hno : ∀ r, O.rules.output r ≠ a)
    (hreq : ∀ r, O.rules.output r ∈ T → a ∈ O.rules.realizedPremises r)
    (t : Nat) (ht : commonCutoff O B T a ≤ t) :
    Disjoint T (O.present (ρ.states t)) := by
  apply Finset.disjoint_left.mpr
  intro c hc hp
  have hL : O.lifetime c ≤ T.sup O.lifetime := Finset.le_sup hc
  have hz := target_absent ρ a c hno (fun r hr => hreq r (hr ▸ hc)) t
    (by unfold commonCutoff at ht; omega)
  have hpos := (Finset.mem_filter.mp hp).2
  omega

/-- A nonempty target cannot be self-carried, under any firing capacity. -/
theorem targets_not_self_carried (O : Operational C R) (B T : Finset C) (a : C)
    (hT : T.Nonempty) (hno : ∀ r, O.rules.output r ≠ a)
    (hreq : ∀ r, O.rules.output r ∈ T → a ∈ O.rules.realizedPremises r) :
    ¬ O.SelfCarried B T := by
  rintro ⟨ρ, t₀, hs⟩
  let t := max t₀ (commonCutoff O B T a)
  have hd := targets_disjoint_after_cutoff ρ a T hno hreq t (le_max_right _ _)
  obtain ⟨c, hc⟩ := hT
  exact Finset.disjoint_left.mp hd hc (hs t (le_max_left _ _) hc)

end SixBirdsBH.Singularity
