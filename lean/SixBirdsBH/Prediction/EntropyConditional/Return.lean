import SixBirdsBH.Prediction.EntropyConditional.Source
import SixBirdsBH.Prediction.EntropyConditional.Rows
import SixBirdsBH.Prediction.GridKernels

/-! UNCHECKED. Actual original retained-schedule current/next joint law and
true Bayes rows, with named primary source applicability earned below. -/
noncomputable section
open scoped BigOperators
namespace SixBirdsBH.Prediction.EntropyConditional
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2000000
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Prediction
open SixBirdsBH.Limits.UniformPurity SixBirdsBH.Limits.EarlyClassical
open SixBirdsBH.Evaporation.UniformNormalizerChannels SixBirdsBH.Evaporation.FinalChannelSource
open SixBirdsBH.Singularity.Crowding (TV)
variable {P E : Type*} [Fintype P] [DecidableEq P] [Fintype E] [DecidableEq E]
  {n : ℕ} {order : P≃Fin (n+1)}

def originalReadout (ρ : Density (Basis P × Basis E)) (t : EvaporationClock (n+1))
    (x : PhysicalNormalizerChannel P × SuffixChannels order) : EntropyGrid (n+1) :=
  sourceIndex (sampledSchedule x.1 x.2) ρ t

def originalCurrentLaw (ρ : Density (Basis P × Basis E)) (t : EvaporationClock (n+1)) :=
  (scheduleLaw (order:=order)).push (originalReadout (order:=order) ρ t)

def originalNextRow (ρ : Density (Basis P × Basis E)) (t : EvaporationClock (n+1))
    (s : EntropyGrid (n+1)) : FiniteLaw (EntropyGrid (n+1)) :=
  trueRow (scheduleLaw (order:=order)) (originalReadout (order:=order) ρ t) (originalReadout (order:=order) ρ (nextClock t)) s

def originalJointLaw (ρ : Density (Basis P × Basis E)) (t : EvaporationClock (n+1)) :=
  trueJoint (scheduleLaw (order:=order)) (originalReadout (order:=order) ρ t) (originalReadout (order:=order) ρ (nextClock t))

def errorLevel (N q : ℕ) (t : EvaporationClock N) : ℝ :=
  (1/2 : ℝ)^Nat.dist (2*t.val) (N+q)

/-- Expanded target proposition, with ALL laws/readouts computed from the
actual original source. No conditional row or moment is an input field. -/
def OriginalRowComparison (ρ : Density (Basis P × Basis E)) (q : ℕ) (t : EvaporationClock (n+1)) : Prop :=
  ((∑s,(originalCurrentLaw (order:=order) ρ t).mass s*
    TV (originalNextRow (order:=order) ρ t s) (FiniteLaw.point (tropicalIndex (n+1) q (nextClock t))))=
      eventMass (scheduleLaw (order:=order)) (fun x=>originalReadout (order:=order) ρ (nextClock t) x≠tropicalIndex (n+1) q (nextClock t))) ∧
  ((∑s,(originalCurrentLaw (order:=order) ρ t).mass s*
    TV (originalNextRow (order:=order) ρ t s) (FiniteLaw.point (tropicalIndex (n+1) q (nextClock t))))≤errorLevel (n+1) q (nextClock t)) ∧
  (∀s,0<(originalCurrentLaw (order:=order) ρ t).mass s→
    TV (originalNextRow (order:=order) ρ t s) (FiniteLaw.point (tropicalIndex (n+1) q (nextClock t)))≤
      min 1 (errorLevel (n+1) q (nextClock t)/(originalCurrentLaw (order:=order) ρ t).mass s)) ∧
  (1-errorLevel (n+1) q t≤(originalCurrentLaw (order:=order) ρ t).mass (tropicalIndex (n+1) q t)) ∧
  (eventMass (originalCurrentLaw (order:=order) ρ t) (fun s=>s≠tropicalIndex (n+1) q t)≤errorLevel (n+1) q t) ∧
  (errorLevel (n+1) q t<1→
    0<(originalCurrentLaw (order:=order) ρ t).mass (tropicalIndex (n+1) q t) ∧
    TV (originalNextRow (order:=order) ρ t (tropicalIndex (n+1) q t)) (FiniteLaw.point (tropicalIndex (n+1) q (nextClock t)))≤
      min 1 (errorLevel (n+1) q (nextClock t)/(1-errorLevel (n+1) q t)))

theorem original_joint_return (ρ : Density (Basis P × Basis E)) (t : EvaporationClock (n+1))
    (s s' : EntropyGrid (n+1)) :
    (originalJointLaw (order:=order) ρ t).mass (s,s')=
      (originalCurrentLaw (order:=order) ρ t).mass s*(originalNextRow (order:=order) ρ t s).mass s' :=
  actual_joint_disintegration _ _ _ _ _

theorem original_source_row_comparison (ρ : Density (Basis P × Basis E))
    (hρ:HasPureKet ρ) (hprep:HasCliffordPreparation (ρ.reindex (sumBasisEquiv P E).symm))
    (hq:Fintype.card E≤n+1) (hp:purity ρ.marginalRight=((2 : ℝ)^Fintype.card E)⁻¹)
    (t : EvaporationClock (n+1)) : OriginalRowComparison (order:=order) ρ (Fintype.card E) t := by
  have ht := original_mismatch_probability (order1:=order) ρ hρ hprep hq hp t
  have hn := original_mismatch_probability (order1:=order) ρ hρ hprep hq hp (nextClock t)
  have he := weighted_TV_identity (scheduleLaw (order:=order))
    (originalReadout (order:=order) ρ t) (originalReadout (order:=order) ρ (nextClock t)) (tropicalIndex (n+1) (Fintype.card E) (nextClock t))
  have hmass : eventMass (scheduleLaw (order:=order)) (fun x=>
      originalReadout (order:=order) ρ t x≠tropicalIndex (n+1) (Fintype.card E) t)=
      1-(originalCurrentLaw (order:=order) ρ t).mass (tropicalIndex (n+1) (Fintype.card E) t) := by
    have hh := mass_neq ((scheduleLaw (order:=order)).push (originalReadout (order:=order) ρ t))
      (tropicalIndex (n+1) (Fintype.card E) t)
    rw [eventMass_push] at hh
    exact hh
  refine ⟨he,he.le.trans hn,?_,?_,?_,?_⟩
  · intro s hs
    exact supported_row_bound _ _ _ _ _ hn s hs
  · change 1-errorLevel (n+1) (Fintype.card E) t≤_
    change eventMass (scheduleLaw (order:=order)) (fun x=>
      originalReadout (order:=order) ρ t x≠tropicalIndex (n+1) (Fintype.card E) t)≤_ at ht
    rw [hmass] at ht
    dsimp only [errorLevel]
    linarith
  · unfold originalCurrentLaw
    rw [eventMass_push]
    exact ht
  · intro hc
    have h := typical_and_rare_bounds (scheduleLaw (order:=order))
      (originalReadout (order:=order) ρ t) (originalReadout (order:=order) ρ (nextClock t))
      (tropicalIndex (n+1) (Fintype.card E) t) (tropicalIndex (n+1) (Fintype.card E) (nextClock t))
      _ _ ht hn hc
    exact ⟨h.2.1,h.2.2.1⟩

variable {D F Z : Type*} [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]
  [Fintype Z] [DecidableEq Z] {physicalOrder : ClassicalWires D F Z≃Fin (n+1)}

theorem original_classical_row_comparison (d : D→Bool) (f : F→Bool) (t : EvaporationClock (n+1)) :
    OriginalRowComparison (order:=physicalOrder) (classicalScheduleInitial (Z:=Z) d f) 0 t := by
  have h := original_source_row_comparison (order:=physicalOrder)
    (classicalScheduleInitial (Z:=Z) d f) (classicalScheduleInitial_pure d f)
    (classical_initial_prepared d f) (by simp)
    (by simpa using classical_original_physical_purity (Z:=Z) d f) t
  simpa only [Fintype.card_fin] using h

theorem original_quantum_row_comparison (f : F→Bool) (t : EvaporationClock (n+1)) :
    OriginalRowComparison (order:=physicalOrder) (quantumScheduleInitial (D:=D) (Z:=Z) f) (Fintype.card D) t := by
  have hcard : Fintype.card D≤n+1 := by
    have h : Fintype.card (ClassicalWires D F Z)=n+1 := by simpa using Fintype.card_congr physicalOrder
    simp only [ClassicalWires,Fintype.card_sum] at h
    omega
  exact original_source_row_comparison (order:=physicalOrder)
    (quantumScheduleInitial (D:=D) (Z:=Z) f) (quantumScheduleInitial_pure f)
    (quantum_initial_prepared f) hcard
    (by simpa using quantum_original_physical_purity (D:=D) (Z:=Z) f) t

#print axioms original_joint_return
#print axioms original_source_row_comparison
#print axioms original_classical_row_comparison
#print axioms original_quantum_row_comparison
end SixBirdsBH.Prediction.EntropyConditional
