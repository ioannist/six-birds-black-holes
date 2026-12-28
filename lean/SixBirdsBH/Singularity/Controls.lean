import SixBirdsBH.Singularity.LastRound

namespace SixBirdsBH.Singularity.Controls
open SelfCarried

inductive Cap where | area | wedge | curvature
  deriving DecidableEq, Fintype
open Cap

def rules : Rules Cap Bool where
  premises _ := {area, wedge}
  output r := if r then curvature else wedge
  realizer _ := wedge

def system : Operational Cap Bool where
  rules := rules
  lifetime c := match c with | area => 1 | wedge => 2 | curvature => 2
  lifetime_pos c := by cases c <;> decide
  capacity := none
  exterior := ∅

def seed : Finset Cap := {area, wedge}
def target : Finset Cap := {wedge, curvature}

def maximal : PositionalPolicy system where
  choose := system.enabled
  admissible s := ⟨Finset.Subset.rfl, by intro k hk; cases hk⟩

def maximalRun := system.runOfPolicy seed (Contract.empty system) maximal

theorem no_area_output : ∀ r, system.rules.output r ≠ area := by
  intro r; cases r <;> decide

theorem needs_area : ∀ r, system.rules.output r ∈ target →
    area ∈ system.rules.realizedPremises r := by
  intro r _; cases r <;> decide

theorem target_nonempty : target.Nonempty := by decide

def stateTriple (t : Nat) : Nat × Nat × Nat :=
  (maximalRun.states t area, maximalRun.states t wedge, maximalRun.states t curvature)

/-- Reset is into the next state, not into the firing state's round. -/
theorem exact_trace : stateTriple 0 = (1,2,0) ∧ stateTriple 1 = (0,2,2) ∧
    stateTriple 2 = (0,1,1) ∧ stateTriple 3 = (0,0,0) := by decide

theorem target_present_two : target ⊆ system.present (maximalRun.states 2) := by decide

theorem target_absent_forever_three (t : Nat) (ht : 3 ≤ t) :
    Disjoint target (system.present (maximalRun.states t)) := by
  apply targets_disjoint_after_cutoff maximalRun area target no_area_output needs_area
  have hc : commonCutoff system seed target area = 3 := by decide
  simpa only [hc] using ht

/-- The original L(area)+max L(target)-1 bound is attained, not just an upper bill. -/
theorem last_any_exact_two : lastAnyTarget maximalRun area target = some 2 := by
  apply boundedLast_eq_some _ _ (any_target_presence_before_cutoff
    maximalRun area target no_area_output needs_area) 2
  · decide
  · intro t ht hp
    have hd := target_absent_forever_three t (by omega)
    obtain ⟨c, hc⟩ := hp
    exact Finset.disjoint_left.mp hd (Finset.mem_inter.mp hc).1 (Finset.mem_inter.mp hc).2

theorem last_whole_exact_two :
    lastWholeTarget maximalRun area target target_nonempty = some 2 := by
  apply boundedLast_eq_some _ _ (whole_target_presence_before_cutoff
    maximalRun area target target_nonempty no_area_output needs_area) 2
  · exact target_present_two
  · intro t ht hp
    have hd := target_absent_forever_three t (by omega)
    exact Finset.disjoint_left.mp hd (by decide : wedge ∈ target) (hp (by decide))

theorem original_bound_sharp :
    system.lifetime area + target.sup system.lifetime - 1 = 2 := by decide

/-- The theorem covers every policy, not only the maximal run. -/
theorem every_run_permanent_exit (ρ : Run system seed (Contract.empty system))
    (t : Nat) (ht : 3 ≤ t) : Disjoint target (system.present (ρ.states t)) := by
  apply targets_disjoint_after_cutoff ρ area target no_area_output needs_area
  have hc : commonCutoff system seed target area = 3 := by decide
  simpa only [hc] using ht

def idle : PositionalPolicy system where
  choose _ := ∅
  admissible _ := ⟨Finset.empty_subset _, by intro k hk; cases hk⟩

def idleRun := system.runOfPolicy seed (Contract.empty system) idle

theorem idle_curvature_never_present (t : Nat) :
    curvature ∉ system.present (idleRun.states t) := by
  have hd := no_output_decay idleRun curvature 0 t (by
    intro j _ _
    simp [idleRun, Operational.runOfPolicy, idle])
  have hz : idleRun.states 0 curvature = 0 := by decide
  simp only [Nat.zero_add, hz, Nat.zero_sub] at hd
  intro hp
  have hh := (Finset.mem_filter.mp hp).2
  omega

theorem never_present_has_none : lastAnyTarget idleRun area {curvature} = none := by
  apply (lastAnyTarget_none_iff idleRun area {curvature} no_area_output (by
    intro r hr; exact needs_area r (by
      have he := Finset.mem_singleton.mp hr
      rw [he]; decide))).mpr
  intro t hp
  obtain ⟨c, hc⟩ := hp
  have he := Finset.mem_singleton.mp (Finset.mem_inter.mp hc).1
  subst c
  exact idle_curvature_never_present t (Finset.mem_inter.mp hc).2

theorem empty_target_no_any_presence (t : Nat) :
    ¬ ((∅ : Finset Cap) ∩ system.present (maximalRun.states t)).Nonempty := by simp

theorem empty_target_has_none : lastAnyTarget maximalRun area ∅ = none := by
  apply (lastAnyTarget_none_iff maximalRun area ∅ no_area_output (by simp)).mpr
  exact empty_target_no_any_presence

/-- Empty-target co-presence is perpetual, so it has no finite last round. -/
theorem empty_whole_target_no_finite_last :
    ∀ r : Nat, ∃ t, r < t ∧ (∅ : Finset Cap) ⊆ system.present (maximalRun.states t) := by
  intro r
  exact ⟨r+1, by omega, Finset.empty_subset _⟩

/-- With the area absent initially, target renewal is impossible already at j=0. -/
theorem absent_area_seed_cutoff (ρ : Run system ({wedge} : Finset Cap) (Contract.empty system))
    (t : Nat) (ht : 2 ≤ t) : Disjoint target (system.present (ρ.states t)) := by
  apply targets_disjoint_after_cutoff ρ area target no_area_output needs_area
  have hc : commonCutoff system ({wedge} : Finset Cap) target area = 2 := by decide
  simpa only [hc] using ht

end SixBirdsBH.Singularity.Controls
