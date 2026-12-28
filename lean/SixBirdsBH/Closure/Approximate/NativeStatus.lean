import SixBirdsBH.Closure.SourceIndependence.ZeroCodeScope
import SixBirdsBH.Closure.Translation.Status
import SixBirdsBH.Closure.Translation.RecoveryTolerance

/-! Approximate native access on the actual source, with separate channel,
code and resource predicates. Zero-code exclusions cover every output and
fresh count; they are not a bound in the fixed-output OneGate language.
The positive compiler/moment inputs are supplied by the source construction,
not assumed as fields of a closure conclusion. -/
noncomputable section
open scoped BigOperators Matrix Kronecker
namespace SixBirdsBH.Closure.Approximate.NativeStatus
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
  SixBirdsBH.Instruments SixBirdsBH.Decoding
open SixBirdsBH.Closure.SourceIndependence.ZeroCodeScope
open SixBirdsBH.Limits.Depth.NativeDepthMinimum
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2400000

variable {W : Type} [Fintype W] [DecidableEq W]

/-- A wire-fidelity upper bound propagates through the COMPLETE zero-code
language, including arbitrary output choice and the actual fresh-zero Ref. -/
theorem zero_code_bound {cap : ℕ} (rho : Density (Basis Unit × Basis W))
    (href : rho.marginalRight=maximallyMixed (Basis Unit)) (value : ℝ)
    (hvalue : (1/4 : ℝ)≤value)
    (hwire : ∀ q : W,quantumBellFidelity (physicalOutput q rho)≤value)
    (c : QuantumCode W Unit cap 0) :
    quantumBellFidelity (quantumCodeRun c rho)≤value := by
  rcases zero_code_reference_scope (R:=Basis Unit) c with ⟨q,hq⟩ | hf
  · rw [← referenceRun_quantum,hq rho]
    exact hwire q
  · rw [← referenceRun_quantum,hf rho,href,unit_fresh_output_fidelity]
    exact hvalue

theorem no_zero_approx {cap : ℕ} (rho : Density (Basis Unit × Basis W))
    (href : rho.marginalRight=maximallyMixed (Basis Unit)) (value epsilon : ℝ)
    (hvalue : (1/4 : ℝ)≤value)
    (hwire : ∀ q : W,quantumBellFidelity (physicalOutput q rho)≤value)
    (hgap : value<1-epsilon) : ¬QuantumApproxAt rho cap 0 epsilon := by
  rintro ⟨c,hc⟩
  have hu := zero_code_bound rho href value hvalue hwire c
  linarith [hc.2.2]

abbrev Language (cap : ℕ) := Σ depth : ℕ,CoherentCircuit.Code W Unit cap depth

def Correct {cap : ℕ} (rho : Density (Basis Unit × Basis W)) (epsilon : ℝ)
    (c : Language (W:=W) cap) : Prop := CoherentCircuit.ApproxSuccess c.2 rho epsilon

def Fits {cap : ℕ} (budget : ℕ) (c : Language (W:=W) cap) : Prop :=
  multiGateDepth c.2.val.1.2.1.val≤budget

def status (cap budget : ℕ) (rho : Density (Basis Unit × Basis W))
    (epsilon : ℝ) (s : Decoding.Status.Core.MathematicalStatus) : Prop :=
  Decoding.Status.Core.Holds (Translation.RecoveryTolerance.ChannelTarget rho epsilon)
    (Correct (cap:=cap) rho epsilon) (Fits budget) s

/-- Every successful actual code supplies a complete finite-Kraus channel
on the SAME source and full reference, with the SAME fidelity tolerance. -/
theorem code_channel_sound {cap depth : ℕ} (c : CoherentCircuit.Code W Unit cap depth)
    (rho : Density (Basis Unit × Basis W)) (epsilon : ℝ)
    (hc : CoherentCircuit.ApproxSuccess c rho epsilon) :
    Translation.RecoveryTolerance.ChannelTarget rho epsilon := by
  letI : Fintype (MultiHistory c.val.1.2.1.val) := programHistoryFintype _
  refine ⟨_,(quantumCodeFamily c.val).toFin,hc.1,hc.2.1,?_⟩
  rw [KrausFamily.withReference_toFin,quantumCodeFamily_run]
  exact hc.2.2

/-- Regrading only changes bound proofs, keeping the actual program,
output chart, fresh count, source and approximate fidelity unchanged. -/
theorem at_budget_iff (cap budget : ℕ) (rho : Density (Basis Unit × Basis W))
    (epsilon : ℝ) :
    Decoding.Status.Core.AtBudget (Correct (cap:=cap) rho epsilon) (Fits budget) ↔
      ∃ c : CoherentCircuit.Code W Unit cap budget,CoherentCircuit.ApproxSuccess c rho epsilon := by
  constructor
  · rintro ⟨⟨depth,c⟩,hc,hfit⟩
    have hb := CoherentCircuit.code_bill c
    have hd : multiDepth c.val.1.2.1.val≤budget := by
      change multiGateDepth c.val.1.2.1.val≤budget at hfit
      simpa only [hb.2.2.1] using hfit
    exact ⟨regrade c hb.1 hd,hc⟩
  · rintro ⟨c,hc⟩
    have hb := CoherentCircuit.code_bill c
    exact ⟨⟨budget,c⟩,hc,hb.2.2.1.trans_le hb.2.2.2⟩

theorem status_partition (cap budget : ℕ) (rho : Density (Basis Unit × Basis W))
    (epsilon : ℝ) : ∃! s,status cap budget rho epsilon s :=
  Decoding.Status.Core.mathematical_partition _ _ _
    (fun c hc=>code_channel_sound c.2 rho epsilon hc)

/-- A physical channel obstruction excludes every native code at every
depth, independently of the ancillary cap. -/
theorem semantic_obstruction {cap depth : ℕ} (rho : Density (Basis Unit × Basis W))
    (epsilon : ℝ) (h : ¬Translation.RecoveryTolerance.ChannelTarget rho epsilon) :
    ¬∃ c : CoherentCircuit.Code W Unit cap depth,CoherentCircuit.ApproxSuccess c rho epsilon := by
  rintro ⟨c,hc⟩
  exact h (code_channel_sound c rho epsilon hc)

/-- Positive same-language finite existence AND all-output zero exclusion
give a genuine over-budget status. Neither premise replaces the other. -/
theorem zero_over_budget {cap depth : ℕ} (rho : Density (Basis Unit × Basis W))
    (epsilon : ℝ) (c : CoherentCircuit.Code W Unit cap depth)
    (hc : CoherentCircuit.ApproxSuccess c rho epsilon)
    (hzero : ¬QuantumApproxAt rho cap 0 epsilon) :
    status cap 0 rho epsilon .overBudget := by
  refine ⟨⟨⟨depth,c⟩,hc⟩,?_⟩
  intro hfit
  obtain ⟨c0,hc0⟩ := (at_budget_iff cap 0 rho epsilon).mp hfit
  exact hzero ⟨c0.val,hc0⟩

#print axioms zero_code_bound
#print axioms no_zero_approx
#print axioms code_channel_sound
#print axioms at_budget_iff
#print axioms status_partition
#print axioms semantic_obstruction
#print axioms zero_over_budget

end SixBirdsBH.Closure.Approximate.NativeStatus
