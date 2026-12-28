import SixBirdsBH.Closure.Layer
import SixBirdsBH.Information.MarkovDecomposition

/-! Law/hiddenness translation for the accepted common-source layer.

The continuation is a separately declared COMPLETE quantum instrument on the
physical register. Its reference extension acts as identity on the entire
inaccessible spectator, which may include Ref and E_F. The current state is
the SAME actual normalized post-history state used by OperationalView. A free
classical handler sees only the visible tagged history and the new outcome.
No desired stochastic row, island identity, or zero residual is an input.

These are sequential-experiment laws. Identifying a particular experiment's
finite outcome with an original Hawking/island statistical next-description
coordinate remains a separate source/readout return. Completed contexts have
already performed their declared ancillary discard: this is a subsequent
experiment, not resumption of an uncompleted ancillary prefix.

KL values use natural logarithms (nats), extended nonnegative reals, and the
existing original-prior null-row convention. Supported minimizers are unique
as ROWS only; no uniqueness of a microscopic unitary implementation follows.
-/
noncomputable section
open scoped BigOperators Matrix ENNReal

namespace SixBirdsBH.Closure.Translation.Law

open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Instruments SixBirdsBH.Recovery
open SixBirdsBH.Information SixBirdsBH.Architecture
open SixBirdsBH.Closure.ClockDescriptions
attribute [local instance] Classical.propDecidable

variable {C P H R Ψ L Z : Type} {n : ℕ}
  [Fintype C] [DecidableEq C] [Fintype P] [DecidableEq P]
  [Fintype H] [DecidableEq H] [Fintype R] [DecidableEq R]
  [Fintype Ψ] [DecidableEq Ψ] [Fintype L]
  [Fintype Z] [DecidableEq Z]
  {Ω K : C → Type*} [∀ c,Fintype (Ω c)] [∀ c,DecidableEq (Ω c)]
  [∀ c,Fintype (K c)]
  (pi : FiniteLaw C)
  (M : ∀ c,Instrument (Basis P) (Basis P) (Ω c) (K c))
  (source : H → Density (R × Basis P))

local notation "Host" => H × Sigma Ω
local notation "tagged" => Instrument.withReference (TaggedInstrument.tagInstrument pi M) R

/-- Actual micro-future law from the normalized full post-history state.
The handler can use every visible outcome, but never the latent source label
or a private Kraus index. No simultaneous choice of contexts is introduced. -/
def microFuture (future : Instrument (Basis P) (Basis P) Ψ L)
    (handler : Sigma Ω → Ψ → Z) (x : Host) : FiniteLaw Z :=
  (((future.withReference R).outcomeLaw (OperationalView.postState pi M source x)).push
    (handler x.2))

/-- The joint microhistory/future law. The quantum sequential interpretation
of its mass is earned below, rather than included as a lawfulness field. -/
def futureJoint (mu : FiniteLaw H)
    (future : Instrument (Basis P) (Basis P) Ψ L)
    (handler : Sigma Ω → Ψ → Z) : FiniteLaw (Host × Z) where
  mass xz := (OperationalView.jointLaw pi M source mu).mass xz.1 *
    (microFuture pi M source future handler xz.1).mass xz.2
  nonneg xz := mul_nonneg ((OperationalView.jointLaw pi M source mu).nonneg _)
    ((microFuture pi M source future handler xz.1).nonneg _)
  total := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum,FiniteLaw.total,mul_one]
    exact (OperationalView.jointLaw pi M source mu).total

/-- Full quantum sequential branch, including off-diagonal spectator blocks
and null first outcomes. Private indices remain summed inside each branch. -/
theorem sequential_quantum_return (future : Instrument (Basis P) (Basis P) Ψ L)
    (h : H) (r : Sigma Ω) (s : Ψ) :
    ((tagged).comp (future.withReference R)).branch (r,s) (source h).matrix =
      (tagged).probability r (source h) •
        (future.withReference R).branch s
          (OperationalView.postState pi M source (h,r)).matrix :=
  BranchState.sequential_weighted_branch tagged (future.withReference R) (source h) r s

/-- Every handled joint mass is the actual composed Born probability, with
the SAME prior and complete tagged chronology. This equality includes null
histories and arbitrary unrestricted finite classical handlers. -/
theorem sequential_joint_return (mu : FiniteLaw H)
    (future : Instrument (Basis P) (Basis P) Ψ L)
    (handler : Sigma Ω → Ψ → Z) (x : Host) (z : Z) :
    (futureJoint pi M source mu future handler).mass (x,z) =
      mu.mass x.1 * ∑ s : Ψ,if handler x.2 s=z then
        ((tagged).comp (future.withReference R)).probability (x.2,s) (source x.1) else 0 := by
  rcases x with ⟨h,⟨c,r⟩⟩
  change (OperationalView.jointLaw pi M source mu).mass (h,⟨c,r⟩) *
    (∑ s : Ψ,if handler ⟨c,r⟩ s=z then
      (future.withReference R).probability s
        (OperationalView.postState pi M source (h,⟨c,r⟩)) else 0) = _
  rw [OperationalView.joint_mass]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  split_ifs with hs
  · rw [BranchState.sequential_probability,mul_assoc]
    rfl
  · simp only [mul_zero]

variable (order : P ≃ Fin n) (clock : C → Fin (n+1)) (k N : ℕ)

local notation "ViewC" => ClockView (fun t : Fin (n+1) => Radiation order (Fin.val t))
  (OperationalView.PostSpectrum pi M source order) k N
local notation "project" => OperationalView.view pi M source order clock k N

/-- All well-typed total stochastic rows are candidates. In particular, no
island, hiddenness, support-equality or success test is an admission premise. -/
abbrev CandidateKernel := ViewC → FiniteLaw Z

/-- Actual future rows of the SAME current clock/spectrum/few-body view. -/
def trueRows (mu : FiniteLaw H) (future : Instrument (Basis P) (Basis P) Ψ L)
    (handler : Sigma Ω → Ψ → Z) : ViewC → FiniteLaw Z :=
  (OperationalView.jointLaw pi M source mu).conditional project
    (microFuture pi M source future handler)

/-- Predictive KL in nats, allowed to be infinite. -/
def loss (mu : FiniteLaw H) (future : Instrument (Basis P) (Basis P) Ψ L)
    (handler : Sigma Ω → Ψ → Z) (candidate : ViewC → FiniteLaw Z) : ℝ≥0∞ :=
  predictiveLoss (OperationalView.jointLaw pi M source mu) project
    (microFuture pi M source future handler) candidate

/-- Intrinsic information hidden by the current view for THIS actual future
experiment. Current description saturation alone does not make it zero. -/
def hiddenness (mu : FiniteLaw H) (future : Instrument (Basis P) (Basis P) Ψ L)
    (handler : Sigma Ω → Ψ → Z) : ℝ≥0∞ :=
  intrinsicDeficit (OperationalView.jointLaw pi M source mu) project
    (microFuture pi M source future handler)

/-- Candidate law error, independently of the intrinsic hiddenness term. -/
def lawError (mu : FiniteLaw H) (future : Instrument (Basis P) (Basis P) Ψ L)
    (handler : Sigma Ω → Ψ → Z) (candidate : ViewC → FiniteLaw Z) : ℝ≥0∞ :=
  misspecification (OperationalView.jointLaw pi M source mu) project
    (microFuture pi M source future handler) candidate

/-- Exact conditional interpretation against the actual handled quantum
joint law. No Markov iteration of this one current-view row is asserted. -/
theorem trueRows_disintegration (mu : FiniteLaw H)
    (future : Instrument (Basis P) (Basis P) Ψ L)
    (handler : Sigma Ω → Ψ → Z) (v : ViewC) (z : Z) :
    ((OperationalView.jointLaw pi M source mu).push project).mass v *
      (trueRows pi M source order clock k N mu future handler v).mass z =
      ∑ x : Host,if project x=v then
        (futureJoint pi M source mu future handler).mass (x,z) else 0 :=
  FiniteLaw.weighted_conditional _ _ _ _ _

/-- On positive current support the actual conditional row is the ordinary
joint-to-marginal ratio. No cancellation is performed on a null row. -/
theorem trueRows_supported (mu : FiniteLaw H)
    (future : Instrument (Basis P) (Basis P) Ψ L)
    (handler : Sigma Ω → Ψ → Z) (v : ViewC) (z : Z)
    (hv : 0 < ((OperationalView.jointLaw pi M source mu).push project).mass v) :
    (trueRows pi M source order clock k N mu future handler v).mass z =
      (∑ x : Host,if project x=v then
        (futureJoint pi M source mu future handler).mass (x,z) else 0) /
          ((OperationalView.jointLaw pi M source mu).push project).mass v := by
  apply (eq_div_iff (ne_of_gt hv)).mpr
  rw [mul_comm]
  exact trueRows_disintegration pi M source order clock k N mu future handler v z

/-- A null current row is totalized by the original-prior mixture of the
actual micro-futures, not by any candidate or desired successor row. -/
theorem trueRows_null (mu : FiniteLaw H)
    (future : Instrument (Basis P) (Basis P) Ψ L)
    (handler : Sigma Ω → Ψ → Z) (v : ViewC)
    (hv : ((OperationalView.jointLaw pi M source mu).push project).mass v=0) :
    trueRows pi M source order clock k N mu future handler v =
      (OperationalView.jointLaw pi M source mu).mixture
        (microFuture pi M source future handler) := by
  unfold trueRows FiniteLaw.conditional FiniteLaw.posterior
  rw [dif_pos hv]

/-- The full extended-real decomposition applies to the constructed actual
quantum future, including unsupported candidate rows and infinite errors. -/
theorem loss_decomposition (mu : FiniteLaw H)
    (future : Instrument (Basis P) (Basis P) Ψ L)
    (handler : Sigma Ω → Ψ → Z) (candidate : ViewC → FiniteLaw Z) :
    loss pi M source order clock k N mu future handler candidate =
      hiddenness pi M source order clock k N mu future handler +
        lawError pi M source order clock k N mu future handler candidate :=
  markov_kl_decomposition _ _ _ _

/-- Both directions of exact law translation, ONLY on positive current
support. Values on null current rows do not affect this residual. -/
theorem lawError_zero_iff (mu : FiniteLaw H)
    (future : Instrument (Basis P) (Basis P) Ψ L)
    (handler : Sigma Ω → Ψ → Z) (candidate : ViewC → FiniteLaw Z) :
    lawError pi M source order clock k N mu future handler candidate=0 ↔
      ∀ v,0 < ((OperationalView.jointLaw pi M source mu).push project).mass v →
        trueRows pi M source order clock k N mu future handler v=candidate v :=
  weightedKL_eq_zero_iff _ _ _

/-- Both directions of hiddenness translation for the actual source's
positive microhistory support; this does not identify a gravitational window. -/
theorem hiddenness_zero_iff (mu : FiniteLaw H)
    (future : Instrument (Basis P) (Basis P) Ψ L)
    (handler : Sigma Ω → Ψ → Z) :
    hiddenness pi M source order clock k N mu future handler=0 ↔
      ∀ x,0 < (OperationalView.jointLaw pi M source mu).mass x →
        microFuture pi M source future handler x=
          trueRows pi M source order clock k N mu future handler (project x) :=
  intrinsicDeficit_zero_iff _ _ _

/-- The true row is a finite-loss minimizer; every minimizer agrees with it
exactly on positive current support. This is not uniqueness of a quantum
channel, microscopic dynamics, null row, or arbitrary 'unitary law'. -/
theorem supported_minimizer (mu : FiniteLaw H)
    (future : Instrument (Basis P) (Basis P) Ψ L)
    (handler : Sigma Ω → Ψ → Z) (candidate : ViewC → FiniteLaw Z) :
    hiddenness pi M source order clock k N mu future handler ≠ ∞ ∧
    loss pi M source order clock k N mu future handler
      (trueRows pi M source order clock k N mu future handler) =
        hiddenness pi M source order clock k N mu future handler ∧
    hiddenness pi M source order clock k N mu future handler ≤
      loss pi M source order clock k N mu future handler candidate ∧
    (loss pi M source order clock k N mu future handler candidate =
        hiddenness pi M source order clock k N mu future handler ↔
      ∀ v,0 < ((OperationalView.jointLaw pi M source mu).push project).mass v →
        trueRows pi M source order clock k N mu future handler v=candidate v) := by
  exact ⟨intrinsicDeficit_ne_top _ _ _,rfl,intrinsicDeficit_le_loss _ _ _ _,
    loss_eq_minimum_iff _ _ _ _⟩

section ActualLayer

variable {E : Type} [Fintype E] [DecidableEq E]
  {cap : ℕ} {F : Fin (n+1) → Type} [∀ t,Fintype (F t)]
  {lim : TemporalProgram.Limits}
  (Ωi Ki : Sigma F → Type)
  [∀ i,Fintype (Ωi i)] [∀ i,DecidableEq (Ωi i)]
  [∀ i,Fintype (Ki i)] [∀ i,DecidableEq (Ki i)]
  (support : Sigma F → Finset P)
  (primitive : ∀ i : Sigma F,
    Instrument (Basis (Selected (support i))) (Basis (Selected (support i))) (Ωi i) (Ki i))
  (S : LegalSchedule order)

/-- Literal specialization to the ACCEPTED actual Layer law and view. The
generic construction also accepts Layer.nativeFamily, retaining its literal
non-Clifford source interpretation. The future rows themselves are earned
quantum probabilities, not an arbitrary next-row premise. -/
theorem actual_layer_return (rho : H → Density (Basis P × Basis E))
    (mu : FiniteLaw H) (future : Instrument (Basis P) (Basis P) Ψ L)
    (handler : Sigma (CompiledContexts.Outcome (order:=order) (cap:=cap)
      (F:=F) (lim:=lim) Ωi) → Ψ → Z) :
    trueRows CompiledContexts.setting
      (CompiledContexts.family (cap:=cap) (lim:=lim) Ωi Ki support primitive S)
      (Layer.referenceSource rho) order (Contexts.endClock order cap F lim) k N
      mu future handler =
    (Layer.law (cap:=cap) (lim:=lim) Ωi Ki support primitive S mu rho).conditional
      (Layer.view (cap:=cap) (lim:=lim) Ωi Ki support primitive S rho k N)
      (microFuture CompiledContexts.setting
        (CompiledContexts.family (cap:=cap) (lim:=lim) Ωi Ki support primitive S)
        (Layer.referenceSource rho) future handler) := rfl

end ActualLayer

#print axioms microFuture
#print axioms futureJoint
#print axioms sequential_quantum_return
#print axioms sequential_joint_return
#print axioms CandidateKernel
#print axioms trueRows
#print axioms loss
#print axioms hiddenness
#print axioms lawError
#print axioms trueRows_disintegration
#print axioms trueRows_supported
#print axioms trueRows_null
#print axioms loss_decomposition
#print axioms lawError_zero_iff
#print axioms hiddenness_zero_iff
#print axioms supported_minimizer
#print axioms actual_layer_return

end SixBirdsBH.Closure.Translation.Law
