import SixBirdsBH.Closure.CompiledContexts
import SixBirdsBH.Closure.OperationalView
import SixBirdsBH.Closure.OriginalDescriptions
import SixBirdsBH.Closure.TemporalNativeReturn
import SixBirdsBH.Architecture.NativePredictiveStrictness
import SixBirdsBH.Architecture.CurrentNativeLaw.Strict
import SixBirdsBH.Prediction.ScheduleSaturation

/-! The formed finite exterior layer on the actual compiled class. Syntax,
resources and clocks precede the source; descriptions and whole records have
different interfaces but a common physical source. No admission field asks
for an island law, predictive closure, successful decoding or nonaccess.
Candidate kernels are ALL total stochastic tables. The actual conditional
rows below are derived from the same experiment, with the original-prior null
row convention. Complete temporal reconstruction uses history-conditioned
chronology rows, never an unsupported Markov iteration of the current view.

The source is arbitrary and may be correlated with the entire inaccessible
Ref/E_F factor E. Fresh ancillas are discarded only at a completed context's
declared end. A second actual interpretation of the SAME syntax retains
non-Clifford native schedules and their literal prefixMatrix return. -/
noncomputable section
open scoped BigOperators Matrix Kronecker

namespace SixBirdsBH.Closure.Layer

open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
open SixBirdsBH.Instruments SixBirdsBH.Architecture
open SixBirdsBH.Closure.TemporalProgram SixBirdsBH.Closure.ClockDescriptions
attribute [local instance] Classical.propDecidable

variable {P H E : Type} {n : ℕ}
  [Fintype P] [DecidableEq P] [Fintype H] [DecidableEq H]
  [Fintype E] [DecidableEq E]
  {order : P ≃ Fin n} {cap : ℕ} {F : Fin (n+1) → Type}
  [∀ t,Fintype (F t)] {lim : Limits}

/-- Only a physical factor permutation; the reference is not a classical
record or an argument available to the description interpreter. -/
def referenceSource (rho : H → Density (Basis P × Basis E))
    (h : H) : Density (Basis E × Basis P) :=
  (rho h).reindex (Equiv.prodComm _ _)

variable (Ω K : Sigma F → Type)
  [∀ i,Fintype (Ω i)] [∀ i,DecidableEq (Ω i)]
  [∀ i,Fintype (K i)] [∀ i,DecidableEq (K i)]
  (support : Sigma F → Finset P)
  (primitive : ∀ i : Sigma F,
    Instrument (Basis (Selected (support i))) (Basis (Selected (support i))) (Ω i) (K i))
  (S : LegalSchedule order)

local notation "ContextC" => Contexts.Context order cap F lim
local notation "OutcomeC" => CompiledContexts.Outcome (order:=order) (cap:=cap) (F:=F) (lim:=lim) Ω
local notation "familyC" => CompiledContexts.family (cap:=cap) (lim:=lim) Ω K support primitive S
local notation "settingC" => CompiledContexts.setting (order:=order) (cap:=cap) (F:=F) (lim:=lim)

/-- The actual law on latent source and ONE tagged complete chronology. -/
def law (mu : FiniteLaw H) (rho : H → Density (Basis P × Basis E)) :
    FiniteLaw (H × Sigma OutcomeC) :=
  CompiledContexts.law (cap:=cap) (lim:=lim) Ω K support primitive S mu (referenceSource rho)

abbrev Spectrum (rho : H → Density (Basis P × Basis E)) (t : Fin (n+1)) :=
  OperationalView.PostSpectrum settingC familyC (referenceSource rho) order t

abbrev View (rho : H → Density (Basis P × Basis E)) (k N : ℕ) :=
  ClockView (fun t : Fin (n+1) => Radiation order t.val)
    (Spectrum (cap:=cap) (lim:=lim) Ω K support primitive S rho) k N

abbrev Code (rho : H → Density (Basis P × Basis E)) (B : Type*) (k N : ℕ) :=
  ClockCode (fun t : Fin (n+1) => Radiation order t.val)
    (Spectrum (cap:=cap) (lim:=lim) Ω K support primitive S rho) B k N

/-- No source/context/private index is added to this decoder input: only
the computed end clock and the SAME post-history radiation's spectrum/bins. -/
def view (rho : H → Density (Basis P × Basis E)) (k N : ℕ) :
    H × Sigma OutcomeC → View (cap:=cap) (lim:=lim) Ω K support primitive S rho k N :=
  OperationalView.view settingC familyC (referenceSource rho) order
    (Contexts.endClock order cap F lim) k N

abbrev Supported (mu : FiniteLaw H) (rho : H → Density (Basis P × Basis E)) :=
  OperationalView.Supported settingC familyC (referenceSource rho) mu

/-- Every well-typed total finite stochastic table is admitted. There is
no supported-row equality, autonomy, zero-deficit or island condition. -/
abbrev CandidateKernel (rho : H → Density (Basis P × Basis E)) (k N : ℕ) :=
  View (cap:=cap) (lim:=lim) Ω K support primitive S rho k N → FiniteLaw (View (cap:=cap) (lim:=lim) Ω K support primitive S rho k N)

/-- An actual two-observation conditional row, constructed from the common
law. `next` is a declared observation of this carrier, not a claimed future
factorization or a desired transition law supplied as a premise. -/
def actualKernel (mu : FiniteLaw H) (rho : H → Density (Basis P × Basis E)) (k N : ℕ)
    (next : H × Sigma OutcomeC → View (cap:=cap) (lim:=lim) Ω K support primitive S rho k N) :
    CandidateKernel (cap:=cap) (lim:=lim) Ω K support primitive S rho k N :=
  (law (cap:=cap) (lim:=lim) Ω K support primitive S mu rho).conditional
    (view (cap:=cap) (lim:=lim) Ω K support primitive S rho k N) (fun x => FiniteLaw.point (next x))

private theorem bare_cost {a : ℕ} (cost : Action order a F → ℕ) (d : ℕ)
    (hc : ∀ i : Fin n,cost (tick i)=d) (t : ℕ) (ht : t≤n) :
    wordCost cost (bareWord order a F t ht)=t*d := by
  induction t with
  | zero => simp [bareWord,wordCost]
  | succ t ih =>
    change wordCost cost
      (bareWord order a F t (by omega) ++ [tick ⟨t,by omega⟩]) = (t+1)*d
    simp only [wordCost,List.map_append,List.sum_append,List.map_singleton,List.sum_singleton]
    change wordCost cost (bareWord order a F t (by omega)) + cost (tick ⟨t,by omega⟩) = (t+1)*d
    rw [ih,hc,Nat.add_mul,Nat.one_mul]

/-- Bare known-source evolution is admitted by its earned causal syntax
and length; it consumes no native/infaller instruction budget. -/
theorem bare_admissible (t : ℕ) (ht : t≤n) (hl : t≤lim.length) :
    Admissible lim 0 (bareWord order 0 F t ht) := by
  have hc : LegalFrom 0 (bareWord order 0 F t ht) := by
    simpa using bareWord_legal_tail order 0 F t ht [] (by trivial)
  refine ⟨hc,by simpa only [bareWord_length] using hl,?_,?_,?_,?_,?_,?_⟩
  all_goals
    rw [bare_cost _ 0 (fun _ => rfl) t ht]
    simp only [Nat.mul_zero]
    exact Nat.zero_le _

/-- An actual member of the SAME resource-bounded context class. -/
def bareContext (t : Fin (n+1)) (hl : t.val≤lim.length) : ContextC :=
  Contexts.makeContext order cap F lim 0 (Nat.zero_le cap)
    (bareWord order 0 F t.val (by have := t.isLt; omega))
    (bare_admissible t.val (by have := t.isLt; omega) hl)

/-- The complete deterministic visible history is constructed, not assumed
as a successful observed record or a private Kraus assignment. -/
def bareHistory : (t : ℕ) → (ht : t≤n) →
    TemporalSource.VisibleHistory Ω (bareWord order 0 F t ht)
  | 0,_ => PUnit.unit
  | t+1,ht => historyAppend (Ω:=TemporalSource.Outcome Ω)
      (bareWord order 0 F t (by omega)) [tick ⟨t,by omega⟩]
      (bareHistory t (by omega),(PUnit.unit,PUnit.unit))

theorem bare_context_endClock (t : Fin (n+1)) (hl : t.val≤lim.length) :
    Contexts.endClock order cap F lim (bareContext (order:=order) (cap:=cap) (F:=F) (lim:=lim) t hl)=t := by
  apply Fin.ext
  rw [Contexts.endClock_eq_tick_count]
  change wordCost Contexts.tickWeight (bareWord order 0 F t.val _) = t.val
  simpa using bare_cost Contexts.tickWeight 1 (fun _ => rfl) t.val (by have := t.isLt; omega)

/-- Exact coverage of the independently fixed original program syntax.
`Admissible` is the explicit causal/resource conjunction, not a source test. -/
theorem syntactic_coverage (a : ℕ) (w : List (Action order a F)) :
    (∃ c : ContextC,c.1.val=a ∧ HEq c.2.val w) ↔ a≤cap ∧ Admissible lim 0 w :=
  Contexts.context_coverage order cap F lim a w

/-- The original, uninserted radiation description is saturated in the
accepted grammar on exactly this original source, at every original clock. -/
theorem original_description_saturation {B : Type*}
    (rho : H → Density (Basis P × Basis E)) (k N : ℕ) (fallback : B)
    (q : OriginalDescriptions.Host n H → B) :
    (∃ code : OriginalDescriptions.Code S rho B k N,
      ∀ h,run code (OriginalDescriptions.view S rho k N h)=q h) ↔
      ∀ h j,OriginalDescriptions.view S rho k N h=OriginalDescriptions.view S rho k N j → q h=q j :=
  OriginalDescriptions.original_saturation S rho k N fallback q

/-- Source-independent context choice and a genuinely supported carrier
are earned from the actual compiled experiment and its uniform setting. -/
theorem supported_formation (mu : FiniteLaw H) (rho : H → Density (Basis P × Basis E)) :
    Nonempty (Supported (cap:=cap) (lim:=lim) Ω K support primitive S mu rho) ∧
    ∀ h : H,∀ c : ContextC,
      ((law (cap:=cap) (lim:=lim) Ω K support primitive S mu rho).push (fun x => (x.1,x.2.1))).mass (h,c) =
        mu.mass h * (settingC).mass c := by
  exact ⟨CompiledContexts.supported_nonempty Ω K support primitive S mu (referenceSource rho),
    CompiledContexts.source_setting_independent Ω K support primitive S mu (referenceSource rho)⟩

/-- Full prior-weighted CQ branch return, including null outcomes and
every off-diagonal reference block, before taking a radiation marginal. -/
theorem joint_quantum_return (mu : FiniteLaw H) (rho : H → Density (Basis P × Basis E))
    (h : H) (c : ContextC) (r : OutcomeC c) :
    (law (cap:=cap) (lim:=lim) Ω K support primitive S mu rho).mass (h,⟨c,r⟩) •
      (OperationalView.postState settingC familyC (referenceSource rho) (h,⟨c,r⟩)).matrix =
      (mu.mass h*(settingC).mass c) •
        ((familyC c).withReference (Basis E)).branch r (referenceSource rho h).matrix :=
  OperationalView.joint_weighted_state settingC familyC (referenceSource rho) mu h c r

/-- The branch on the right of the common-source diagram is the actual
prepared chronological product and the declared final ancillary trace. -/
theorem compiled_branch_return (c : ContextC)
    (h : TemporalSource.VisibleHistory Ω c.2.val) (X : CMatrix (Basis E × Basis P) _) :
    ((familyC c).withReference (Basis E)).branch (((),h),()) X =
      ((Instrument.ofChannel (TemporalSource.discard (P:=P) c.1.val)).withReference (Basis E)).branch ()
        (branchFold
          (fun i => (TemporalSource.instruction Ω K support primitive S i).withReference (Basis E))
          c.2.val h
          (((Instrument.ofChannel (TemporalSource.prepare (P:=P) c.1.val)).withReference (Basis E)).branch () X)) :=
  CompiledContexts.family_reference_branch Ω K support primitive S c h X

/-- Positive support earns setting-weight cancellation in the entire state,
then in its genuine Ref/Hole-traced radiation at the derived context clock. -/
theorem supported_quantum_return (mu : FiniteLaw H) (rho : H → Density (Basis P × Basis E))
    (x : Supported (cap:=cap) (lim:=lim) Ω K support primitive S mu rho) :
    OperationalView.postState settingC familyC (referenceSource rho) x.val =
      BranchState.state ((familyC x.val.2.1).withReference (Basis E))
        (referenceSource rho x.val.1) x.val.2.2 ∧
    OperationalView.postRadiation settingC familyC (referenceSource rho) order
      (Contexts.endClock order cap F lim x.val.2.1) x.val =
      OperationalView.radiation order (Contexts.endClock order cap F lim x.val.2.1)
        (BranchState.state ((familyC x.val.2.1).withReference (Basis E))
          (referenceSource rho x.val.1) x.val.2.2) := by
  exact ⟨OperationalView.supported_state_return settingC familyC (referenceSource rho) mu
      CompiledContexts.setting_positive x,
    OperationalView.supported_radiation_return settingC familyC (referenceSource rho) order
      (Contexts.endClock order cap F lim) mu CompiledContexts.setting_positive x⟩

/-- Saturation of the actual post-history layer. The code receives only the
view, and all records that do not factor through it remain legal records. -/
theorem post_description_saturation {B : Type*} (mu : FiniteLaw H)
    (rho : H → Density (Basis P × Basis E)) (k N : ℕ) (fallback : B)
    (q : Supported (cap:=cap) (lim:=lim) Ω K support primitive S mu rho → B) :
    (∃ code : Code (cap:=cap) (lim:=lim) Ω K support primitive S rho B k N,
      ∀ x,run code (view (cap:=cap) (lim:=lim) Ω K support primitive S rho k N x.val)=q x) ↔
    ∀ x y,view (cap:=cap) (lim:=lim) Ω K support primitive S rho k N x.val=
      view (cap:=cap) (lim:=lim) Ω K support primitive S rho k N y.val → q x=q y :=
  OperationalView.supported_implementable_iff_fiber settingC familyC (referenceSource rho)
    order (Contexts.endClock order cap F lim) k N mu fallback q

/-- Equality of the actual current density and declared clock cannot leave
an extra source/context identifier in the description. -/
theorem same_current_return (rho : H → Density (Basis P × Basis E)) (k N : ℕ)
    (x y : H × Sigma OutcomeC)
    (hc : Contexts.endClock order cap F lim x.2.1=Contexts.endClock order cap F lim y.2.1)
    (he : OperationalView.postRadiation settingC familyC (referenceSource rho) order
        (Contexts.endClock order cap F lim x.2.1) x =
      OperationalView.postRadiation settingC familyC (referenceSource rho) order
        (Contexts.endClock order cap F lim x.2.1) y) :
    view (cap:=cap) (lim:=lim) Ω K support primitive S rho k N x=view (cap:=cap) (lim:=lim) Ω K support primitive S rho k N y := by
  dsimp only [view,OperationalView.view,sourceClockView]
  rw [← hc]
  apply congrArg (Sigma.mk (Contexts.endClock order cap F lim x.2.1))
  exact same_current_same_exterior
    (OperationalView.postRadiation settingC familyC (referenceSource rho) order
      (Contexts.endClock order cap F lim x.2.1)) (fun _ => ())
    (reachedSpectralEncoding _) x y rfl he

/-- Exact finite disintegration of the SAME actual joint law, with no
positivity premise. This is a two-observation law, not a Markov assertion. -/
theorem actual_kernel_disintegration (mu : FiniteLaw H)
    (rho : H → Density (Basis P × Basis E)) (k N : ℕ)
    (next : H × Sigma OutcomeC → View (cap:=cap) (lim:=lim) Ω K support primitive S rho k N)
    (v w : View (cap:=cap) (lim:=lim) Ω K support primitive S rho k N) :
    ((law (cap:=cap) (lim:=lim) Ω K support primitive S mu rho).push (view (cap:=cap) (lim:=lim) Ω K support primitive S rho k N)).mass v *
      (actualKernel (cap:=cap) (lim:=lim) Ω K support primitive S mu rho k N next v).mass w =
      ∑ x,if view (cap:=cap) (lim:=lim) Ω K support primitive S rho k N x=v then
        (law (cap:=cap) (lim:=lim) Ω K support primitive S mu rho).mass x * (FiniteLaw.point (next x)).mass w else 0 :=
  FiniteLaw.weighted_conditional _ _ _ _ _

/-- Every null row is totalized by the original-prior next-observation law,
not by a fitted island row or a row selected for a desired target. -/
theorem actual_kernel_null (mu : FiniteLaw H)
    (rho : H → Density (Basis P × Basis E)) (k N : ℕ)
    (next : H × Sigma OutcomeC → View (cap:=cap) (lim:=lim) Ω K support primitive S rho k N)
    (v : View (cap:=cap) (lim:=lim) Ω K support primitive S rho k N)
    (hv : ((law (cap:=cap) (lim:=lim) Ω K support primitive S mu rho).push
      (view (cap:=cap) (lim:=lim) Ω K support primitive S rho k N)).mass v=0) :
    actualKernel (cap:=cap) (lim:=lim) Ω K support primitive S mu rho k N next v =
      (law (cap:=cap) (lim:=lim) Ω K support primitive S mu rho).push next := by
  unfold actualKernel FiniteLaw.conditional FiniteLaw.posterior
  rw [dif_pos hv]
  apply FiniteLaw.ext
  intro w
  change (∑ x, (law (cap:=cap) (lim:=lim) Ω K support primitive S mu rho).mass x *
    (if w=next x then 1 else 0)) =
      ∑ x, if next x=w then (law (cap:=cap) (lim:=lim) Ω K support primitive S mu rho).mass x else 0
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : next x=w
  · simp only [hx,ite_true,mul_one]
  · simp only [if_neg hx,if_neg (Ne.symm hx),mul_zero]

/-- All free handlers of every complete admitted chronology return their
actual original laws through the constructed HISTORY-conditioned chain,
including zero-probability histories. No coarse-view factor is demanded. -/
theorem whole_history_return {B : Type} [Fintype B] [DecidableEq B]
    (c : ContextC) (f : TemporalSource.VisibleHistory Ω c.2.val → B)
    (rho : Density (Basis P)) :
    (ChronologyRows.chronologyChainLaw (TemporalSource.instruction Ω K support primitive S)
      c.2.val ((TemporalSource.prepare c.1.val).apply rho)).push f =
      ((familyC c).outcomeLaw rho).push (fun h => f h.1.2) :=
  CompiledContexts.whole_handler_history_return Ω K support primitive S c f rho

private theorem original_radiation (rho : Density (Basis P × Basis E)) (t : Fin (n+1)) :
    OperationalView.radiation order t ((S.state rho t.val).reindex (Equiv.prodComm _ _)) =
      (S.atCut rho t.val).marginalRight := by
  apply density_ext
  ext b c
  rw [OperationalView.radiation_entry]
  change (∑ e : Basis E,∑ h : Basis (Hole order t.val),
    (S.state rho t.val).matrix ((cutBasisEquiv (physicalCut order t.val)).symm (b,h),e)
      ((cutBasisEquiv (physicalCut order t.val)).symm (c,h),e)) =
    ∑ he : Basis (Hole order t.val) × Basis E,
      (S.state rho t.val).matrix ((cutBasisEquiv (physicalCut order t.val)).symm (b,he.1),he.2)
        ((cutBasisEquiv (physicalCut order t.val)).symm (c,he.1),he.2)
  rw [Fintype.sum_prod_type]
  exact Finset.sum_comm

/-- The actual admitted bare context closes the source/description diagram.
Branch trace earns probability one, then independent-setting cancellation
earns the normalized full state. Only actual clock/charpoly/bin coordinates
are matched: the two reached spectral alphabets need not be identical. -/
theorem bare_context_source_join (rho : H → Density (Basis P × Basis E))
    (k N : ℕ) (t : Fin (n+1)) (hl : t.val≤lim.length) (h : H) :
    let c := bareContext (order:=order) (cap:=cap) (F:=F) (lim:=lim) t hl
    let x : H × Sigma OutcomeC := (h,⟨c,(((),bareHistory Ω t.val (by have := t.isLt; omega)),())⟩)
    OperationalView.postState settingC familyC (referenceSource rho) x =
      ((S.state (rho h) t.val).reindex (Equiv.prodComm _ _)) ∧
    OperationalView.postRadiation settingC familyC (referenceSource rho) order t x =
      OriginalDescriptions.radiation S rho t (t,h) ∧
    (view (cap:=cap) (lim:=lim) Ω K support primitive S rho k N x).1=t ∧
    (view (cap:=cap) (lim:=lim) Ω K support primitive S rho k N x).2.2.1.val=
      (OriginalDescriptions.radiation S rho t (t,h)).matrix.charpoly ∧
    HEq (view (cap:=cap) (lim:=lim) Ω K support primitive S rho k N x).2.2.2
      (OriginalDescriptions.view S rho k N (t,h)).2.2.2 := by
  let c := bareContext (order:=order) (cap:=cap) (F:=F) (lim:=lim) t hl
  let r : OutcomeC c := (((),bareHistory Ω t.val (by have := t.isLt; omega)),())
  let x : H × Sigma OutcomeC := (h,⟨c,r⟩)
  have hb : ((familyC c).withReference (Basis E)).branch r (referenceSource rho h).matrix =
      ((S.state (rho h) t.val).reindex (Equiv.prodComm _ _)).matrix :=
    TemporalSource.original_bare_source Ω K support primitive S (rho h) t.val
      (by have := t.isLt; omega) (bareHistory Ω t.val (by have := t.isLt; omega))
  have hp : ((familyC c).withReference (Basis E)).probability r (referenceSource rho h)=1 := by
    unfold Instrument.probability
    rw [hb,((S.state (rho h) t.val).reindex (Equiv.prodComm _ _)).trace_one]
    norm_num
  have hs : OperationalView.postState settingC familyC (referenceSource rho) x =
      ((S.state (rho h) t.val).reindex (Equiv.prodComm _ _)) := by
    change BranchState.state ((TaggedInstrument.tagInstrument settingC familyC).withReference (Basis E))
      (referenceSource rho h) ⟨c,r⟩ = _
    rw [OperationalView.tag_state_supported settingC familyC (referenceSource rho h) c r
      (CompiledContexts.setting_positive c) (by rw [hp]; norm_num)]
    apply density_ext
    rw [BranchState.state_supported_matrix _ _ _ (by rw [hp]; norm_num),hp]
    simpa using hb
  have hr : OperationalView.postRadiation settingC familyC (referenceSource rho) order t x =
      OriginalDescriptions.radiation S rho t (t,h) := by
    unfold OperationalView.postRadiation
    rw [hs]
    exact original_radiation S (rho h) t
  have hc : Contexts.endClock order cap F lim c=t := bare_context_endClock (order:=order) (cap:=cap) (F:=F) (lim:=lim) t hl
  have hxclock : Contexts.endClock order cap F lim x.2.1=t := hc
  have hv := OperationalView.view_coordinates settingC familyC (referenceSource rho) order
    (Contexts.endClock order cap F lim) k N x
  change OperationalView.postState settingC familyC (referenceSource rho) x = _ ∧
    OperationalView.postRadiation settingC familyC (referenceSource rho) order t x = _ ∧
    (view (cap:=cap) (lim:=lim) Ω K support primitive S rho k N x).1=t ∧
    (view (cap:=cap) (lim:=lim) Ω K support primitive S rho k N x).2.2.1.val=_ ∧
    HEq (view (cap:=cap) (lim:=lim) Ω K support primitive S rho k N x).2.2.2 _
  refine ⟨hs,hr,?_,?_,?_⟩
  · exact hv.1.trans hc
  · have he := hv.2.1
    change (view (cap:=cap) (lim:=lim) Ω K support primitive S rho k N x).2.2.1.val = _ at he
    rw [hxclock,hr] at he
    exact he
  · have transport : ∀ u v : Fin (n+1), u=v →
        HEq (localProfile k N
          (OperationalView.postRadiation settingC familyC (referenceSource rho) order u x))
          (localProfile k N
            (OperationalView.postRadiation settingC familyC (referenceSource rho) order v x)) := by
      intro u v huv
      cases huv
      rfl
    have final : localProfile k N
        (OperationalView.postRadiation settingC familyC (referenceSource rho) order t x) =
        (OriginalDescriptions.view S rho k N (t,h)).2.2.2 := by
      change localProfile k N _ = localProfile k N (OriginalDescriptions.radiation S rho t (t,h))
      rw [hr]
    exact (heq_of_eq hv.2.2).trans
      ((transport _ _ hxclock).trans (heq_of_eq final))

end SixBirdsBH.Closure.Layer

namespace SixBirdsBH.Closure.Layer

open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
open SixBirdsBH.Instruments SixBirdsBH.Architecture SixBirdsBH.Limits.NativeWordSource
open SixBirdsBH.Closure.TemporalProgram SixBirdsBH.Closure.ClockDescriptions

/- The original native source has at least one physical wire. Its initial
word and typed suffix words are literal H/S/T/CX words, not Clifford-only. -/
variable {P H E : Type} {n : ℕ}
  [Fintype P] [DecidableEq P] [Fintype H] [DecidableEq H]
  [Fintype E] [DecidableEq E]
  {order : P ≃ Fin (n+1)} {cap : ℕ} {F : Fin (n+2) → Type}
  [∀ t,Fintype (F t)] {lim : Limits}
  (Ω K : Sigma F → Type) [∀ i,Fintype (Ω i)] [∀ i,DecidableEq (Ω i)]
  [∀ i,Fintype (K i)] [∀ i,DecidableEq (K i)]
  (support : Sigma F → Finset P)
  (primitive : ∀ i : Sigma F,
    Instrument (Basis (Selected (support i))) (Basis (Selected (support i))) (Ω i) (K i))
  (S : NativeSchedule order)

/-- A second actual interpretation of exactly the independently fixed class.
Native and infaller operations are unchanged; ticks use the actual typed
non-Clifford source words. This is not a supplied desired source equality. -/
def nativeFamily (c : Contexts.Context order cap F lim) :
    Instrument (Basis P) (Basis P) (CompiledContexts.Outcome Ω c) (CompiledContexts.Hidden K c) :=
  NativeEvolution.realized Ω K support primitive S c.2.val

/-- The same physical profile compiler applies directly to this actual
native source family, with the same uniform setting and computed end clock. -/
theorem native_post_description_saturation {B : Type*} (mu : FiniteLaw H)
    (rho : H → Density (Basis P × Basis E)) (k N : ℕ) (fallback : B)
    (q : OperationalView.Supported CompiledContexts.setting
      (nativeFamily (cap:=cap) (lim:=lim) Ω K support primitive S) (referenceSource rho) mu → B) :
    (∃ code : ClockCode (fun t : Fin (n+2) => Radiation order t.val)
      (OperationalView.PostSpectrum CompiledContexts.setting
        (nativeFamily (cap:=cap) (lim:=lim) Ω K support primitive S) (referenceSource rho) order) B k N,
      ∀ x,run code
        (OperationalView.view CompiledContexts.setting
          (nativeFamily Ω K support primitive S) (referenceSource rho) order
          (Contexts.endClock order cap F lim) k N x.val)=q x) ↔
    ∀ x y,OperationalView.view CompiledContexts.setting
        (nativeFamily Ω K support primitive S) (referenceSource rho) order
        (Contexts.endClock order cap F lim) k N x.val =
      OperationalView.view CompiledContexts.setting
        (nativeFamily Ω K support primitive S) (referenceSource rho) order
        (Contexts.endClock order cap F lim) k N y.val → q x=q y :=
  OperationalView.supported_implementable_iff_fiber CompiledContexts.setting
    (nativeFamily Ω K support primitive S) (referenceSource rho) order
    (Contexts.endClock order cap F lim) k N mu fallback q

/-- Actual non-Clifford original-source return on arbitrary Ref/E_F blocks.
This exact prefix is the literal initial/suffix native word product. -/
theorem native_original_prefix_return {a : ℕ} (t : ℕ) (ht : t≤n+1)
    (h : TemporalSource.VisibleHistory Ω (bareWord order a F t ht))
    (X : CMatrix (Basis E × Basis P) _) :
    ((NativeEvolution.realized Ω K support primitive S (bareWord order a F t ht)).withReference (Basis E)).branch
      (((),h),()) X = ((1 : CMatrix (Basis E) _) ⊗ₖ S.prefixMatrix t)*X*
        (((1 : CMatrix (Basis E) _) ⊗ₖ S.prefixMatrix t))ᴴ :=
  NativeEvolution.bare_reference_branch Ω K support primitive S t ht h X

end SixBirdsBH.Closure.Layer

namespace SixBirdsBH.Closure.Layer

open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Architecture SixBirdsBH.Prediction

/-- Accepted discriminating fixtures are consumed with their original
carriers: a strict local enrichment with its N=0 ablation, temporal
nonautonomy, and a legal record law that escapes the lower profile. -/
theorem strictness_controls (N : ℕ) (hN : 0<N) :
    ((emittedDiaryRadiation false).matrix.charpoly=(emittedDiaryRadiation true).matrix.charpoly ∧
      nativeExteriorView N false≠nativeExteriorView N true) ∧
    (nativeExteriorView 0 false=nativeExteriorView 0 true ∧
      emittedDiaryRadiation false≠emittedDiaryRadiation true) ∧
    (nativeCurrent false=nativeCurrent true ∧ nativeFuture false≠nativeFuture true) ∧
    (ExteriorRecordSplit.lowerView N false=ExteriorRecordSplit.lowerView N true ∧
      ¬CurrentNativeLaw.TerminalLawEq 2 (ExteriorRecordSplit.terminalSource false) (ExteriorRecordSplit.terminalSource true)) :=
  ⟨native_exterior_strict N hN,native_zero_precision_control,
    ⟨native_current_equal,native_future_ne⟩,CurrentNativeLaw.complete_lower_view_strict N⟩

/-- Theorem A supplies an actual saturation time and nonempty Hawking
mismatch tail for the original classical source, uniformly in the legal
schedule. Neither a fitted saturation time nor scrambling is a premise. -/
theorem actual_hawking_mismatch {D F Z : Type} {n : ℕ}
    [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F] [Fintype Z] [DecidableEq Z]
    {order : ClassicalWires D F Z ≃ Fin n} (S : LegalSchedule order) (hn : 0<n)
    (d : D → Bool) (f : F → Bool) :
    ∃ start,start<n ∧ Saturated n 0 (S.entropy (classicalScheduleInitial d f)) start ∧
      (∀ t,t<start → ¬Saturated n 0 (S.entropy (classicalScheduleInitial d f)) t) ∧
      ∀ t,start≤t → t<n → S.entropy (classicalScheduleInitial d f) (t+1)≠
        min (S.entropy (classicalScheduleInitial d f) t+1) (n:ℝ) :=
  classical_schedule_saturation S hn d f

#print axioms referenceSource
#print axioms law
#print axioms Spectrum
#print axioms View
#print axioms Code
#print axioms view
#print axioms Supported
#print axioms CandidateKernel
#print axioms actualKernel
#print axioms bare_admissible
#print axioms bareContext
#print axioms bareHistory
#print axioms bare_context_endClock
#print axioms syntactic_coverage
#print axioms original_description_saturation
#print axioms supported_formation
#print axioms joint_quantum_return
#print axioms compiled_branch_return
#print axioms supported_quantum_return
#print axioms post_description_saturation
#print axioms same_current_return
#print axioms actual_kernel_disintegration
#print axioms actual_kernel_null
#print axioms whole_history_return
#print axioms bare_context_source_join
#print axioms nativeFamily
#print axioms native_post_description_saturation
#print axioms native_original_prefix_return
#print axioms strictness_controls
#print axioms actual_hawking_mismatch

end SixBirdsBH.Closure.Layer
