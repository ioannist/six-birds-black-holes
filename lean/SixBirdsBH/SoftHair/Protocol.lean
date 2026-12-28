import SixBirds.PathObservation

/- New finite instance of the unchanged local Protocol Trap proof closure.
The stochastic mechanism, phase actions, stationary law and path laws below
are actual definitions. No desired reversibility conclusion is an input field.
This module does not assert a physical quantum-control compiler or BMS return. -/
noncomputable section
open Matrix Finset
open scoped ENNReal

namespace SixBirdsBH.SoftHair.Protocol
open SixBirds

abbrev X := Fin 4
abbrev Phase := Bool
abbrev Z := X × Phase

/-- Singleton sector 0 and hidden triplet 1,2,3. -/
def sector (x : X) : Bool := x == 0

def A (x : X) : X := if x=1 then 2 else if x=2 then 1 else x
def B (x : X) : X := if x=2 then 3 else if x=3 then 2 else x

theorem A_involution (x : X) : A (A x)=x := by fin_cases x <;> decide
theorem B_involution (x : X) : B (B x)=x := by fin_cases x <;> decide

theorem phase_preserves_current (x : X) : sector (A x)=sector x ∧ sector (B x)=sector x := by
  fin_cases x <;> decide

def action (p : Phase) : X → X := if p then B else A

def K (p : Phase) : Matrix X X ℝ := fun x y => if action p x=y then 1 else 0

def clock : Matrix Phase Phase ℝ := fun p q => if (!p)=q then 1 else 0

def π : X → ℝ := fun _ => 1/4
def s : Phase → ℝ := fun _ => 1/2
def μ : Z → ℝ := fun z => π z.1*s z.2

/-- A fixed fair coin chooses a clock flip or the current phase's state move.
The source label is read only as the state being transformed, never as an oracle. -/
def scanMove (z : Z) (coin : Bool) : Z :=
  if coin then (z.1,!z.2) else (action z.2 z.1,z.2)

def scanKernel : Matrix Z Z ℝ := fun z w =>
  ∑ coin : Bool, (1/2:ℝ)*(if scanMove z coin=w then 1 else 0)

/-- Actual autonomous random-scan lift, not an external alternating schedule. -/
def chain : Matrix Z Z ℝ := lifted (1/2) clock K

theorem scan_mechanism_return : scanKernel=chain := by
  ext ⟨x,p⟩ ⟨y,q⟩
  fin_cases x <;> cases p <;> fin_cases y <;> cases q <;>
    norm_num [scanKernel,scanMove,chain,lifted,Pphase,Pstate,clock,K,action,A,B,
      Matrix.smul_apply,Fintype.sum_bool]

theorem stochastic_K (p : Phase) : stochastic (K p) := by
  constructor
  · intro x y; unfold K; split <;> norm_num
  · intro x
    simp [K]

theorem stochastic_clock : stochastic clock := by
  constructor
  · intro p q; unfold clock; split <;> norm_num
  · intro p; cases p <;> norm_num [clock,Fintype.sum_bool]

theorem probability_π : probability π := by
  constructor
  · intro x; norm_num [π]
  · norm_num [π,X,Fin.sum_univ_succ]

theorem probability_s : probability s := by
  constructor
  · intro p; norm_num [s]
  · norm_num [s,Fintype.sum_bool]

theorem action_involution (p : Phase) (x : X) : action p (action p x)=x := by
  cases p
  · exact A_involution x
  · exact B_involution x

theorem phase_detailed_balance (p : Phase) : detailedBalance π (K p) := by
  intro x y
  have he : (action p x=y) ↔ (action p y=x) := by
    constructor
    · intro h
      have hh := congrArg (action p) h
      simpa [action_involution] using hh.symm
    · intro h
      have hh := congrArg (action p) h
      simpa [action_involution] using hh.symm
  simp only [π,K,he]

/-- Product kernel calculated from its actual single-move definitions. -/
theorem phase_product_apply (p q : Phase) (x y : X) :
    (K p*K q) x y=if action q (action p x)=y then 1 else 0 := by
  rw [Matrix.mul_apply,Finset.sum_eq_single (action p x)]
  · simp [K]
  · intro b hb hne
    have hne' : action p x ≠ b := Ne.symm hne
    simp [K,hne']
  · simp

theorem clock_detailed_balance : detailedBalance s clock := by
  intro p q; cases p <;> cases q <;> norm_num [s,clock]

/-- All actual hypotheses are proved for the independently defined experiment. -/
theorem autonomous_reversible_stationary :
    stochastic chain ∧ probability μ ∧ stationary μ chain ∧ detailedBalance μ chain := by
  exact protocol_trap (1/2) (by norm_num) (by norm_num) clock K π s
    probability_π probability_s stochastic_clock stochastic_K clock_detailed_balance phase_detailed_balance

theorem eight_states : Fintype.card Z=8 := by norm_num [Z,X,Phase]

theorem stationary_mass (z : Z) : μ z=(1/8:ℝ) := by norm_num [μ,π,s]

/-- Path probabilities of the SAME autonomous process equal their reversals,
for every natural horizon, including zero, with no support exception. -/
theorem all_horizon_path_reversal (T : ℕ) (path : Fin (T+1) → Z) :
    pathLaw μ chain T (reversePath path)=pathLaw μ chain T path := by
  rw [← backwardLaw_eq_reversed_pathLaw]
  exact (pathWeight_reversal_of_detailedBalance μ chain autonomous_reversible_stationary.2.2.2 _ _).symm

theorem autonomous_EPR_zero : extendedEPR μ chain=0 := by
  rw [extendedEPR_eq_ofReal μ chain
    (reciprocalSupport_of_detailedBalance μ chain autonomous_reversible_stationary.2.2.2),
    finiteEPR_zero_of_detailedBalance μ chain autonomous_reversible_stationary.2.2.2]
  simp

theorem autonomous_path_KL_zero (T : ℕ) : extendedPathKL μ chain T=0 := by
  rw [extendedPathKL_eq_ofReal μ chain
    (reciprocalSupport_of_detailedBalance μ chain autonomous_reversible_stationary.2.2.2),
    finitePathKL_zero_of_detailedBalance μ chain autonomous_reversible_stationary.2.2.2]
  simp

/-- Every coordinatewise observation, including hidden-clock forgetting, has
an actual normalized recording law with zero path-reversal KL at every horizon. -/
theorem all_observations_all_horizons {Y : Type} [Fintype Y] [DecidableEq Y]
    (f : Z → Y) (T : ℕ) :
    probability (observedPathLaw μ chain f T) ∧
    (∀ path, observedPathLaw μ chain f T (reversePath path)=observedPathLaw μ chain f T path) ∧
    extendedKL (observedPathLaw μ chain f T)
      (fun path => observedPathLaw μ chain f T (reversePath path))=0 :=
  observed_path_null_audit μ chain autonomous_reversible_stationary.2.1
    autonomous_reversible_stationary.1 autonomous_reversible_stationary.2.2.2 f T

/-- Clock-flip and state-update outcomes have different phases, so each
specified fair-coin move has its exact probability even when a state move fixes x. -/
theorem scan_move_probability (z : Z) (coin : Bool) : chain z (scanMove z coin)=(1/2:ℝ) := by
  rw [← scan_mechanism_return]
  rcases z with ⟨x,p⟩
  cases p <;> cases coin <;> simp [scanKernel,scanMove]

/-- A literal three-coin recording from the independently given mechanism. -/
def threeMovePath (z : Z) (c₀ c₁ c₂ : Bool) : Fin 4 → Z :=
  ![z,scanMove z c₀,scanMove (scanMove z c₀) c₁,
    scanMove (scanMove (scanMove z c₀) c₁) c₂]

theorem three_move_path_mass (z : Z) (c₀ c₁ c₂ : Bool) :
    pathLaw μ chain 3 (threeMovePath z c₀ c₁ c₂)=(1/64:ℝ) := by
  change μ z*chain z (scanMove z c₀)*
    (chain (scanMove z c₀) (scanMove (scanMove z c₀) c₁)*
    (chain (scanMove (scanMove z c₀) c₁) (scanMove (scanMove (scanMove z c₀) c₁) c₂)*1))=1/64
  rw [stationary_mass,scan_move_probability,scan_move_probability,scan_move_probability]
  norm_num

/-- Both noncommuting phase orders occur with strictly positive probability
in the SAME stationary autonomous chain; the input system microstate is 1. -/
theorem actual_ordered_history_witness :
    (threeMovePath (1,false) false true false) 3=(3,true) ∧
    (threeMovePath (1,true) false true false) 3=(2,false) ∧
    pathLaw μ chain 3 (threeMovePath (1,false) false true false)=(1/64:ℝ) ∧
    pathLaw μ chain 3 (threeMovePath (1,true) false true false)=(1/64:ℝ) := by
  exact ⟨by decide,by decide,three_move_path_mass _ _ _ _,three_move_path_mass _ _ _ _⟩

/-- Concrete noncommutation is an operator/action statement, although every
phase and the lift share the stationary uniform law. -/
theorem noncommuting_entry : (K false*K true) 1 3-(K true*K false) 1 3=1 := by
  have hf : action true (action false 1)=(3:X) := by decide
  have hr : action false (action true 1)=(2:X) := by decide
  rw [phase_product_apply,phase_product_apply,hf,hr]
  norm_num [show (2:X) ≠ 3 from by decide]

def P3 : ℝ := |(K false*K true) 1 3-(K true*K false) 1 3|

theorem P3_positive : 0<P3 := by rw [P3,noncommuting_entry]; norm_num

theorem phase_kernels_noncommute : K false*K true ≠ K true*K false := by
  intro h
  have hentry := congrArg (fun M : Matrix X X ℝ => M 1 3) h
  have hgap := noncommuting_entry
  change (K false*K true) 1 3=(K true*K false) 1 3 at hentry
  rw [hentry] at hgap
  norm_num at hgap

/-- Two independently fixed protocols applied to the SAME initial microstate. -/
def routeEndpoint (r : Bool) : X := if r then A (B 1) else B (A 1)
def routeCurrent (r : Bool) : Bool := sector (routeEndpoint r)

theorem route_split : routeCurrent false=routeCurrent true ∧ routeEndpoint false ≠ routeEndpoint true := by
  decide

/-- Erasing order to the common current view does not determine the actual
endpoint action. This supplies an explicit route/descent witness for P3. -/
theorem route_endpoint_does_not_descend :
    ¬ ∃ decode : Bool → X, ∀ r, decode (routeCurrent r)=routeEndpoint r := by
  rintro ⟨decode,h⟩
  have he := (h false).symm.trans ((congrArg decode route_split.1).trans (h true))
  exact route_split.2 he

/-- The externally fixed two-step schedule is a DIFFERENT process. -/
def strobe : Matrix X X ℝ := K false*K true

theorem strobe_stochastic : stochastic strobe := by
  constructor
  · intro x y
    rw [strobe,phase_product_apply]
    split <;> norm_num
  · intro x
    simp [strobe,phase_product_apply]

theorem strobe_stationary : stationary π strobe := by
  have h0 : π ᵥ* K false=π := funext
    (stationary_of_detailedBalance π (K false) (stochastic_K false) (phase_detailed_balance false))
  have h1 : π ᵥ* K true=π := funext
    (stationary_of_detailedBalance π (K true) (stochastic_K true) (phase_detailed_balance true))
  intro y
  change (π ᵥ* (K false*K true)) y=π y
  rw [← Matrix.vecMul_vecMul,h0,h1]

theorem strobe_nonreciprocal : ¬ reciprocalSupport π strobe := by
  intro h
  have hf : action true (action false 1)=(3:X) := by decide
  have hr : action true (action false 3)=(2:X) := by decide
  have he := h 1 3
  simp only [π,strobe,phase_product_apply,hf,hr] at he
  norm_num [show (2:X) ≠ 1 from by decide] at he

theorem strobe_EPR_infinite : extendedEPR π strobe=⊤ :=
  extendedEPR_eq_top_of_nonreciprocal π strobe strobe_nonreciprocal

theorem strobe_path_KL_infinite (T : ℕ) (hT : 0<T) : extendedPathKL π strobe T=⊤ :=
  extendedPathKL_eq_top_of_nonreciprocal π strobe probability_π strobe_stochastic
    strobe_stationary strobe_nonreciprocal T hT

/-- Boundary control: a nonstationary start of the SAME reversible mechanism
has a one-way supported recording at horizon one. -/
def pointStart : Z → ℝ := fun z => if z=(1,false) then 1 else 0

theorem probability_pointStart : probability pointStart := by
  constructor
  · intro z; unfold pointStart; split <;> norm_num
  · simp [pointStart]

theorem nonstationary_recording_is_probability (T : ℕ) :
    probability (pathLaw pointStart chain T) :=
  probability_pathLaw pointStart chain probability_pointStart autonomous_reversible_stationary.1 T

def oneStepPath : Fin 2 → Z := ![(1,false),(2,false)]

theorem nonstationary_forward_positive : pathLaw pointStart chain 1 oneStepPath=(1/2:ℝ) := by
  have ha : action false 1=(2:X) := by decide
  have hne : (2:X) ≠ 1 := by decide
  change pointStart (1,false)*chain (1,false) (2,false)*1=(1/2:ℝ)
  norm_num [pointStart,chain,lifted,Pphase,Pstate,clock,K,ha,hne]

/-- The boundary control really violates stationarity, not just its label. -/
theorem pointStart_not_stationary : ¬ stationary pointStart chain := by
  intro h
  have hstep : chain (1,false) (2,false)=(1/2:ℝ) := by
    have hp := nonstationary_forward_positive
    change pointStart (1,false)*chain (1,false) (2,false)*1=(1/2:ℝ) at hp
    simpa [pointStart] using hp
  have hne : ((2:X),false) ≠ (1,false) := by decide
  have hs := h (2,false)
  simp [pointStart,ite_mul,hstep,hne] at hs

theorem nonstationary_reverse_zero : pathLaw pointStart chain 1 (reversePath oneStepPath)=0 := by
  have h0 : reversePath oneStepPath 0=(2,false) := by decide
  change forwardPathWeight pointStart chain ((reversePath oneStepPath) 0) _=0
  rw [forwardPathWeight_eq,h0]
  have hne : ((2:X),false) ≠ (1,false) := by decide
  simp [pointStart,hne]

theorem nonstationary_path_KL_infinite : extendedPathKL pointStart chain 1=⊤ := by
  rw [extendedPathKL_eq_reversal_KL]
  have hnone : ¬ dominatedSupport (pathLaw pointStart chain 1)
      (fun path => pathLaw pointStart chain 1 (reversePath path)) := by
    intro h
    exact (h oneStepPath (by rw [nonstationary_forward_positive]; norm_num)) nonstationary_reverse_zero
  simp [extendedKL,hnone]

/-- Original finite P3/P6 separation on this explicit eight-state autonomous
mechanism. The full path identity is for every horizon of this SAME chain. -/
theorem exact_protocol_separation :
    0<P3 ∧ extendedEPR μ chain=0 ∧
    (∀ T, extendedPathKL μ chain T=0) ∧
    ¬ ∃ decode : Bool → X, ∀ r, decode (routeCurrent r)=routeEndpoint r :=
  ⟨P3_positive,autonomous_EPR_zero,autonomous_path_KL_zero,route_endpoint_does_not_descend⟩


end SixBirdsBH.SoftHair.Protocol
