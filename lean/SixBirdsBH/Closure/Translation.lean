import SixBirdsBH.Closure.Translation.Law
import SixBirdsBH.Closure.Translation.EntropyLaw
import SixBirdsBH.Closure.Translation.FiniteLaw
import SixBirdsBH.Closure.Translation.Recovery
import SixBirdsBH.Closure.Translation.Status
import SixBirdsBH.Closure.Translation.Access
import SixBirdsBH.Closure.Translation.Smoothness
import SixBirdsBH.Closure.Translation.RecoveryTolerance
import SixBirdsBH.Closure.Translation.Stage2
import SixBirdsBH.Closure.Translation.CodeContext
import SixBirdsBH.Closure.Translation.CodeTransport

/-! Componentwise target/residual translation, on the actual declared sources.

CoreTargets is independently stated through actual statistical future rows,
physical recovery operations and a named outgoing/interior pair. Its vector
uses nats for extended KL, counts for interior wires and dimensionless pair
infidelity. Those coordinates are never added or assigned a common unit.

Resources use the SAME fixed-cap language and an optional attained minimum;
none is not some 0. Joint diagnostic access is the actual inserted experiment
of Access, not an unproved full C5 source/time/compatibility identification.
Stage2 keeps its own matched source families and actual units/extended values.

This is translation, not the final gravitational closure theorem. The physical
smoothness/observer/J_D, independent recognition source, continuum/evaporation
and external C2/C4 obligations retain their original consumers. They have no
numerical error or zero assigned here. Final theorem assembly remains P9.EXACT
and P9.APPROX, after their own independent input-construction obligations.
-/
noncomputable section
set_option autoImplicit false
open scoped ENNReal

namespace SixBirdsBH.Closure.Translation

open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Prediction
open SixBirdsBH.Decoding

section Original

variable {D G Z E H : Type} {n : ℕ}
  [Fintype D] [DecidableEq D] [Fintype G] [DecidableEq G]
  [Fintype Z] [DecidableEq Z] [Fintype E] [DecidableEq E]
  [Fintype H] [DecidableEq H]
  {order : ClassicalWires D G Z ≃ Fin n}
  (S : LegalSchedule order)
  (rho : H → Density (Basis (ClassicalWires D G Z) × Basis E))

/-- The actual fixed-clock formation prior, not an installed target row. -/
def clockPrior (mu : SixBirdsBH.FiniteLaw H) (t : EvaporationClock n) :
    SixBirdsBH.FiniteLaw (EvaporationClock n × H) := mu.push (fun h => (t,h))

/-- Independent target predicates. Law and recovery sources remain distinct
declared regimes of the SAME schedule: rho for the statistical law, the
actual primary formation sources for recovery, and rho h0 for the pair test.
No equality between conditioned and averaged entropies is assumed. -/
def CoreTargets (mu : SixBirdsBH.FiniteLaw (EvaporationClock n × H))
    (candidate : GridState n → SixBirdsBH.FiniteLaw (GridState n))
    (t : EvaporationClock n) (bD bC bQ : ℕ) (h0 : H)
    (r : Radiation order t.val) (h : Hole order t.val) (theta : ℝ) : Prop :=
  (∀ x z,0 < mu.mass x → 0 < mu.mass z →
    EntropyLaw.observation S rho x=EntropyLaw.observation S rho z →
    EntropyLaw.observation S rho (scheduleMicroNext x)=
      EntropyLaw.observation S rho (scheduleMicroNext z)) ∧
  (∀ y,0 < (mu.push (EntropyLaw.observation S rho)).mass y →
    EntropyLaw.trueRows S rho mu y=candidate y) ∧
  Recovery.DescriptiveTarget S t bD ∧ Recovery.ClassicalTarget S t bC ∧
  Recovery.CoherentTarget S t bQ ∧ Smoothness.Threshold S (rho h0) t r h theta

/-- Typed coordinates, with their original source and independent zero rules.
Resource status, joint-access counts and the separate Stage2 source payloads
are exported by their own translators, rather than invented scalar sums. -/
def coreResidual (mu : SixBirdsBH.FiniteLaw (EvaporationClock n × H))
    (candidate : GridState n → SixBirdsBH.FiniteLaw (GridState n))
    (t : EvaporationClock n) (bD bC bQ : ℕ) (h0 : H)
    (r : Radiation order t.val) (h : Hole order t.val) (theta : ℝ) :
    ℝ≥0∞ × ℝ≥0∞ × ℕ × ℕ × ℕ × ℝ :=
  (EntropyLaw.hiddenness S rho mu,EntropyLaw.lawError S rho mu candidate,
   Recovery.descriptiveResidual S t bD,Recovery.classicalResidual S t bC,
   Recovery.coherentResidual S t bQ,Smoothness.deficit S (rho h0) t r h theta)

/-- BOTH directions are earned from actual independent component targets.
No island agreement, decoder, pair threshold or gravitational input is
assumed by the data/admission definitions. -/
theorem core_translation (mu : SixBirdsBH.FiniteLaw (EvaporationClock n × H))
    (candidate : GridState n → SixBirdsBH.FiniteLaw (GridState n))
    (t : EvaporationClock n) (bD bC bQ : ℕ) (h0 : H)
    (r : Radiation order t.val) (h : Hole order t.val)
    (theta : ℝ) (ht0 : 0 ≤ theta) (ht1 : theta ≤ 1) :
    coreResidual S rho mu candidate t bD bC bQ h0 r h theta=(0,0,0,0,0,0) ↔
      CoreTargets S rho mu candidate t bD bC bQ h0 r h theta := by
  have hd := (Recovery.residual_zero_iff_targets S t bD).1
  have hc := (Recovery.residual_zero_iff_targets S t bC).2.1
  have hq := (Recovery.residual_zero_iff_targets S t bQ).2.2
  simp only [coreResidual,CoreTargets,Prod.mk.injEq,EntropyLaw.hiddenness_zero_iff,
    EntropyLaw.law_zero_iff,hd,hc,hq,Smoothness.deficit_zero_iff S (rho h0) t r h theta ht0 ht1]

/-- A certified window determines where hiddenness is required to vanish.
The prior at every tested time is actually concentrated on that clock.
This equivalence does not certify a window or infer an upper tolerance from
a persistence lower bound. -/
theorem outside_window_translation (mu : SixBirdsBH.FiniteLaw H)
    (window : Finset (EvaporationClock n)) :
    (∀ t,t ∉ window → EntropyLaw.hiddenness S rho (clockPrior mu t)=0) ↔
    (∀ t,t ∉ window → ∀ x z,
      0 < (clockPrior mu t).mass x → 0 < (clockPrior mu t).mass z →
      EntropyLaw.observation S rho x=EntropyLaw.observation S rho z →
      EntropyLaw.observation S rho (scheduleMicroNext x)=
        EntropyLaw.observation S rho (scheduleMicroNext z)) := by
  simp only [EntropyLaw.hiddenness_zero_iff]

/-- The proved primary post-collapse channel supplies an actual attained
unit optimum, making this generic approximate port nonempty on its exact
scope. Unknown pre-collapse optimum values remain unassigned. -/
theorem post_collapse_optimum (t : EvaporationClock n)
    (ht : coherentCollapseTime S ≤ t.val) :
    RecoveryTolerance.AttainedOptimum (Status.source S t) 1 :=
  RecoveryTolerance.exact_certificate _
    ((Recovery.coherent_radiation_channel_boundary S t).1.mpr ht)

/-- Finite statistical-law and actual unrestricted-channel tolerances stay
separate. The optimum certificate includes genuine attainment on the actual
primary source, never a finite-code maximum or a supremum-only value. -/
theorem approximate_translation (mu : SixBirdsBH.FiniteLaw (EvaporationClock n × H))
    (candidate : GridState n → SixBirdsBH.FiniteLaw (GridState n))
    (t : EvaporationClock n) (value tau theta : ℝ)
    (hopt : RecoveryTolerance.AttainedOptimum (Status.source S t) value) :
    (FiniteLaw.ApproximateLaw S rho mu candidate tau ∧
      RecoveryTolerance.ChannelTarget (Status.source S t) theta) ↔
    ((0 ≤ tau ∧ tau ≤ 1 ∧ FiniteLaw.weightedTV S rho mu candidate ≤ tau) ∧
      (0 ≤ theta ∧ theta ≤ 1 ∧ RecoveryTolerance.infidelity value ≤ theta)) := by
  rw [FiniteLaw.tolerance_iff,RecoveryTolerance.channel_tolerance_iff _ value theta hopt]

end Original

section Resources

variable {W D : Type} [Fintype W] [DecidableEq W] [Fintype D] [DecidableEq D]

/-- The over-budget coordinate has a same-language actual minimum witness
and excludes ALL smaller bounds. none and semantic impossibility are kept in
Status.status_cases; they cannot be reclassified as over-budget. -/
theorem overBudget_translation (cap budget : ℕ) (rho : Density (Basis D × Basis W)) :
    Status.status cap budget rho .overBudget ↔
      ∃ d,∃ code : CoherentCircuit.Code W D cap d,
        CoherentCircuit.ExactSuccess code rho ∧
        multiGateDepth code.val.1.2.1.val=d ∧ budget<d ∧
        ∀ b,b<d → ¬∃ c : CoherentCircuit.Code W D cap b,
          CoherentCircuit.ExactSuccess c rho := by
  constructor
  · intro hs
    obtain ⟨d,hd,hbd⟩ := (Status.status_cases cap budget rho).2.2.1.mp hs
    obtain ⟨code,hc,hbill,hex⟩ := Status.optionalDepth_some_witness cap rho d hd
    exact ⟨d,code,hc,hbill,hbd,hex⟩
  · rintro ⟨d,code,hc,_hbill,hbd,hex⟩
    change (SixBirdsBH.Decoding.Status.Core.HasCode (Status.Correct (cap:=cap) rho)) ∧
      ¬SixBirdsBH.Decoding.Status.Core.AtBudget (Status.Correct (cap:=cap) rho) (Status.Fits budget)
    refine ⟨⟨⟨d,code⟩,hc⟩,?_⟩
    intro hf
    exact hex budget hbd ((Status.at_budget_iff cap budget rho).mp hf)

end Resources

#print axioms clockPrior
#print axioms CoreTargets
#print axioms coreResidual
#print axioms core_translation
#print axioms outside_window_translation
#print axioms post_collapse_optimum
#print axioms approximate_translation
#print axioms overBudget_translation

end SixBirdsBH.Closure.Translation
