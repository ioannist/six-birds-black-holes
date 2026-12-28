import SixBirdsBH.Singularity.Finite

/-! SOURCE-ONLY / UNCHECKED. Concrete radial-cell budget instance of the actual
SelfCarried transition rule. N is a spatial mesh-cell count, not a desired
focusing time. No compiler/job, new axiom, numerical evaluator or helper run.
Physical recognition as an entire geometric lens is a separate open bridge. -/
namespace SixBirdsBH.Research.RadialExit
open SelfCarried SixBirdsBH.Singularity

inductive Cap where | area | screen
  deriving DecidableEq,Fintype
open Cap

/-- Crossing one radial mesh cell uses the current nonrenewable area budget
and emits a one-round screen receipt. The rule does not replenish that budget. -/
def rules : Rules Cap Unit where
  premises _ := {area}
  output _ := screen
  realizer _ := area

def system (N : ℕ) (hN : 0<N) : Operational Cap Unit where
  rules := rules
  lifetime c := match c with | area=>N | screen=>1
  lifetime_pos c := by cases c <;> simp <;> omega
  capacity := some 1
  exterior := ∅

def seed : Finset Cap := Finset.univ
def geometricTarget : Finset Cap := {area,screen}
def receiptTarget : Finset Cap := {screen}
theorem geometric_target_nonempty : geometricTarget.Nonempty := ⟨area,by simp[geometricTarget]⟩
theorem receipt_target_nonempty : receiptTarget.Nonempty := ⟨screen,by simp[receiptTarget]⟩

def crossingPolicy (N : ℕ) (hN : 0<N) : PositionalPolicy (system N hN) where
  choose := (system N hN).enabled
  admissible s := by
    refine ⟨Finset.Subset.rfl,?_⟩
    intro k hk
    have hk1 : k=1 := by simpa[system]using hk.symm
    subst k
    have hc:=Finset.card_le_card (Finset.subset_univ ((system N hN).enabled s))
    simpa using hc

def run (N : ℕ) (hN : 0<N) :=
  (system N hN).runOfPolicy seed (Contract.empty (system N hN)) (crossingPolicy N hN)

theorem no_area_output (N : ℕ) (hN : 0<N) : ∀ r,(system N hN).rules.output r≠area := by
  intro r;simp[system,rules]
theorem target_rules_need_area (N : ℕ) (hN : 0<N) :
    ∀ r,(system N hN).rules.output r∈geometricTarget →
      area∈(system N hN).rules.realizedPremises r := by
  intro r _;simp[system,rules,Rules.realizedPremises]
theorem receipt_rules_need_area (N : ℕ) (hN : 0<N) :
    ∀ r,(system N hN).rules.output r∈receiptTarget →
      area∈(system N hN).rules.realizedPremises r := by
  intro r _;simp[system,rules,Rules.realizedPremises]

theorem area_remaining (N : ℕ) (hN : 0<N) (t : ℕ) :
    (run N hN).states t area=N-t := by
  have he:=area_age (run N hN) area (no_area_output N hN) t
  simpa[seedLifetime,seed,system]using he

theorem step_screen (N : ℕ) (hN : 0<N) (s : State Cap) :
    (system N hN).step s ((system N hN).enabled s) ∅ screen=
      if 0<s area then 1 else s screen-1 := by
  by_cases hs : 0<s area <;>
    simp [Operational.step,Operational.enabled,Operational.present,
      system,rules,Rules.realizedPremises,hs]

/-- Actual next-state renewal: the receipt survives through state N although
the nonrenewable area capability has already disappeared at state N. -/
theorem screen_remaining (N : ℕ) (hN : 0<N) (t : ℕ) :
    (run N hN).states t screen=if t≤N then 1 else 0 := by
  induction t with
  | zero=>simp[run,Operational.runOfPolicy,Operational.trajectory,Operational.init,seed,system]
  | succ t ih=>
    rw[(run N hN).successor]
    change (system N hN).step ((run N hN).states t)
      ((system N hN).enabled ((run N hN).states t)) ∅ screen=_
    rw[step_screen,area_remaining,ih]
    split_ifs <;> omega

/-- Exact whole-target presence, not a lifetime upper bound installed as an
output field. All these readout rounds will be strictly pre-endpoint. -/
theorem geometric_target_present_iff (N : ℕ) (hN : 0<N) (t : ℕ) :
    geometricTarget⊆(system N hN).present ((run N hN).states t) ↔ t<N := by
  constructor
  · intro hp
    have ha : 0<(run N hN).states t area :=
      (Finset.mem_filter.mp (hp (by simp[geometricTarget]))).2
    rw[area_remaining]at ha
    omega
  · intro ht c _
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ c,?_⟩
    cases c with
    | area=>rw[area_remaining];omega
    | screen=>rw[screen_remaining];simp[Nat.le_of_lt ht]

theorem last_geometric_target (N : ℕ) (hN : 0<N) :
    lastWholeTarget (run N hN) area geometricTarget geometric_target_nonempty=some (N-1) := by
  apply boundedLast_eq_some _ _ (whole_target_presence_before_cutoff (run N hN) area geometricTarget
    geometric_target_nonempty (no_area_output N hN) (target_rules_need_area N hN)) (N-1)
  · exact (geometric_target_present_iff N hN (N-1)).mpr (by omega)
  · intro t ht hp
    have hlt:=(geometric_target_present_iff N hN t).mp hp
    omega

theorem last_screen_receipt (N : ℕ) (hN : 0<N) :
    lastWholeTarget (run N hN) area receiptTarget receipt_target_nonempty=some N := by
  apply boundedLast_eq_some _ _ (whole_target_presence_before_cutoff (run N hN) area receiptTarget
    receipt_target_nonempty (no_area_output N hN) (receipt_rules_need_area N hN)) N
  · simp[receiptTarget,Operational.present,screen_remaining]
  · intro t ht hp
    have hs : (run N hN).states t screen=0 := by rw[screen_remaining];simp[show ¬t≤N by omega]
    have hpos : 0<(run N hN).states t screen :=
      (Finset.mem_filter.mp (hp (by simp[receiptTarget]))).2
    omega

def idlePolicy (N : ℕ) (hN : 0<N) : PositionalPolicy (system N hN) where
  choose _:=∅
  admissible _:=⟨Finset.empty_subset _,by intro k hk;simp⟩
def idleRun (N : ℕ) (hN : 0<N) :=
  (system N hN).runOfPolicy seed (Contract.empty (system N hN)) (idlePolicy N hN)

/-- H9 is an all-policy upper bound, not all-policy convergence. An idle
observer loses the screen receipt at round1 even on an arbitrarily fine mesh. -/
theorem idle_screen_remaining (N : ℕ) (hN : 0<N) (t : ℕ) :
    (idleRun N hN).states t screen=1-t := by
  have he:=no_output_decay (idleRun N hN) screen 0 t (by
    intro j _ _;simp[idleRun,Operational.runOfPolicy,idlePolicy])
  simpa[idleRun,Operational.runOfPolicy,Operational.trajectory,Operational.init,seed,system]using he

#print axioms area_remaining
#print axioms screen_remaining
#print axioms geometric_target_present_iff
#print axioms last_geometric_target
#print axioms last_screen_receipt
#print axioms idle_screen_remaining
end SixBirdsBH.Research.RadialExit
