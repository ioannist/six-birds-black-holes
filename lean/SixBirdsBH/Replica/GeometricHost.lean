import SixBirdsBH.Evaporation.GeometricFrontier.Return4
import SixBirdsBH.Prediction.EntropyConditional.Source
import SixBirdsBH.Prediction.GridEnsemble
import SixBirdsBH.Evaporation.FinalChannelSource.Entropy

/-!
Finite geometric-code host on the accepted four-wire Y graph. The primitive
sample contains only three actual local Clifford words. A finite index selects
that sample once; `scheduleMicroNext` retains it. The input may contain arbitrary
DF/reference/environment correlations. Only the two physical blank wires are
fixed. The frontier kernel is used before taking any radiation marginal.

This is a return for this finite isometric graph. It makes no JT, replica
continuation, quenched, concentration, or gravitational identification.
-/
noncomputable section
open scoped BigOperators Matrix Kronecker
namespace SixBirdsBH.Replica
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Prediction
open SixBirdsBH.Evaporation.GeometricFrontier
open SixBirdsBH.Prediction.EntropyConditional
open SixBirdsBH.Evaporation.FinalChannelSource
open SixBirdsBH.Evaporation.UniformNormalizerChannels

/-- A local code sample has gate words, with no entropy path or row field. -/
structure LocalWords4 where
  root : List (CliffordGate Bool)
  left : List (CliffordGate Bool)
  right : List (CliffordGate Bool)

def localSchedule4 (w : LocalWords4) : LegalSchedule originalOrder4 :=
  originalNetworkSchedule4 w.root w.left w.right

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- Physical original input, including every actual environment wire. -/
def originalInput4 (σ : Density (PairSpace × Basis E)) : Density (Basis OriginalP4 × Basis E) :=
  (zeroBlankInput4 σ).reindex (originalNumericChart4 E).symm

def geometricState4 (w : LocalWords4) (σ : Density (PairSpace × Basis E)) (t : ℕ) :=
  taggedFrontier4 w.root w.left w.right t σ

private theorem reindex_symm_first {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (e : I ≃ J) (ρ : Density J) : (ρ.reindex e.symm).reindex e = ρ :=
  density_reindex_symm ρ e.symm

/-- Full-state return precedes tracing; un-emitted frontier bonds survive. -/
theorem geometric_state_return4 (w : LocalWords4) (σ : Density (PairSpace × Basis E)) (t : ℕ) :
    geometricState4 w σ t = (localSchedule4 w).state (originalInput4 σ) t := by
  apply density_reindex_injective (originalNumericChart4 E)
  unfold geometricState4 taggedFrontier4
  rw [reindex_symm_first]
  unfold localSchedule4 originalNetworkSchedule4
  unfold originalNumericChart4
  rw [pull_state]
  unfold originalInput4 originalNumericChart4
  rw [reindex_symm_first]
  exact frontier_density_original_state4 _ _ _ _ _

def geometricRadiation4 (w : LocalWords4) (σ : Density (PairSpace × Basis E))
    (t : EvaporationClock 4) : Density (Basis (Radiation originalOrder4 t.val)) :=
  ((geometricState4 w σ t.val).reindex (LegalSchedule.chart originalOrder4 t.val)).marginalRight

theorem geometric_radiation_return4 (w : LocalWords4) (σ : Density (PairSpace × Basis E))
    (t : EvaporationClock 4) :
    geometricRadiation4 w σ t = ((localSchedule4 w).atCut (originalInput4 σ) t.val).marginalRight := by
  unfold geometricRadiation4
  rw [geometric_state_return4]
  rfl

def geometricEntropy4 (w : LocalWords4) (σ : Density (PairSpace × Basis E))
    (t : EvaporationClock 4) : ℝ := renyiTwoBits (geometricRadiation4 w σ t)

theorem geometric_entropy_return4 (w : LocalWords4) (σ : Density (PairSpace × Basis E))
    (t : EvaporationClock 4) :
    geometricEntropy4 w σ t = (localSchedule4 w).entropy (originalInput4 σ) t.val := by
  unfold geometricEntropy4
  rw [geometric_radiation_return4]
  unfold LegalSchedule.entropy
  rw [Nat.min_eq_left (by have := t.isLt; omega : t.val ≤ 4)]

/-- Actual entropy readout; the total grid map is exact on prepared sources. -/
def geometricIndex4 (w : LocalWords4) (σ : Density (PairSpace × Basis E))
    (t : EvaporationClock 4) : EntropyGrid 4 := entropyIndex 4 (geometricEntropy4 w σ t)

theorem geometric_index_return4 (w : LocalWords4) (σ : Density (PairSpace × Basis E))
    (t : EvaporationClock 4) :
    geometricIndex4 w σ t = sourceIndex (localSchedule4 w) (originalInput4 σ) t := by
  unfold geometricIndex4 sourceIndex
  rw [geometric_entropy_return4]

theorem geometric_prepared_index_exact4 (w : LocalWords4) (σ : Density (PairSpace × Basis E))
    (hprep : HasCliffordPreparation ((originalInput4 σ).reindex
      (sumBasisEquiv OriginalP4 E).symm)) (t : EvaporationClock 4) :
    ((geometricIndex4 w σ t).val : ℝ) = geometricEntropy4 w σ t := by
  rw [geometric_index_return4,geometric_entropy_return4]
  exact prepared_source_index_exact _ _ hprep _

theorem original_input_classical4 (d : OriginalD → Bool) (f : OriginalF → Bool) :
    originalInput4 (classicalDFInput4 d f) = classicalScheduleInitial (Z:=OriginalZ4) d f := by
  unfold originalInput4
  rw [classical_input_original4,density_reindex_symm]

theorem original_input_quantum4 (f : OriginalF → Bool) :
    originalInput4 (quantumDFInput4 f) = quantumScheduleInitial (D:=OriginalD) (Z:=OriginalZ4) f := by
  unfold originalInput4
  rw [quantum_input_original4,density_reindex_symm]

theorem original_input_classical_purified4 (d : OriginalD → Bool) :
    originalInput4 (classicalPurifiedDFInput4 d) =
      classicalFormationPurified (F:=OriginalF) (Z:=OriginalZ4) d := by
  unfold originalInput4
  rw [classical_purified_input_original4,density_reindex_symm]

theorem original_input_coherent4 :
    originalInput4 coherentDFInput4 =
      SixBirdsBH.Recovery.coherentInitial (D:=OriginalD) (F:=OriginalF) (Z:=OriginalZ4) := by
  unfold originalInput4
  rw [coherent_input_original4,density_reindex_symm]

theorem geometric_quantum_index_exact4 (w : LocalWords4) (f : OriginalF → Bool)
    (t : EvaporationClock 4) :
    ((geometricIndex4 w (quantumDFInput4 f) t).val : ℝ) =
      (localSchedule4 w).entropy (quantumScheduleInitial (D:=OriginalD) (Z:=OriginalZ4) f) t.val := by
  rw [geometric_index_return4,original_input_quantum4]
  exact prepared_source_index_exact _ _ (quantum_initial_prepared f) _

/-- Actual final physical normalizer channel, independent of the source state. -/
def geometricFinalChannel4 (w : LocalWords4) : PhysicalNormalizerChannel OriginalP4 :=
  normalizerChannel ((localSchedule4 w).cumulative 4) ((localSchedule4 w).cumulative_isClifford 4)

/-- The full reference/environment-plus-radiation path, before discarding E. -/
def geometricRetainedPath4 (w : LocalWords4) (σ : Density (PairSpace × Basis E)) :
    RadiationPath originalOrder4 E :=
  fun t => retainedAt (order:=originalOrder4) t.val (geometricState4 w σ t.val)

/-- Return to a genuine finite physical-channel host at every clock jointly.
The final-channel law is the pushed local-word law, with no uniformity claim. -/
theorem geometric_final_path_return4 (w : LocalWords4) (σ : Density (PairSpace × Basis E)) :
    geometricRetainedPath4 w σ =
      finalPath (order:=originalOrder4) (geometricFinalChannel4 w) (originalInput4 σ) := by
  funext t
  unfold geometricRetainedPath4 finalPath
  rw [geometric_state_return4,all_clock_final_return (localSchedule4 w) (originalInput4 σ)
    t.val (by have := t.isLt; omega)]
  unfold geometricFinalChannel4
  rw [channelSource_actual]
  rfl

/-- Finite-channel readout obtained by tracing E only after its joint path. -/
def finalReadout4 (ρ : Density (Basis OriginalP4 × Basis E)) (t : EvaporationClock 4)
    (C : PhysicalNormalizerChannel OriginalP4) : EntropyGrid 4 :=
  entropyIndex 4 (pathEntropy (finalPath (order:=originalOrder4) C ρ) t)

theorem geometric_index_final_return4 (w : LocalWords4) (σ : Density (PairSpace × Basis E))
    (t : EvaporationClock 4) :
    geometricIndex4 w σ t = finalReadout4 (originalInput4 σ) t (geometricFinalChannel4 w) := by
  unfold finalReadout4
  rw [← geometric_final_path_return4]
  unfold pathEntropy geometricRetainedPath4
  rw [retained_radiation_return]
  rfl

variable {I : Type*}

/-- Finite when I is finite; no Fintype on the infinite space of gate words. -/
abbrev GeometricHost4 (I : Type*) := EvaporationClock 4 × I

def geometricObservation4 (words : I → LocalWords4) (σ : Density (PairSpace × Basis E))
    (h : GeometricHost4 I) : GridState 4 := (h.1,geometricIndex4 (words h.2) σ h.1)

/-- Original finite evaporation host observed through its actual schedule. -/
def originalObservation4 (words : I → LocalWords4) (ρ : Density (Basis OriginalP4 × Basis E))
    (h : GeometricHost4 I) : GridState 4 := (h.1,sourceIndex (localSchedule4 (words h.2)) ρ h.1)

theorem geometric_observation_return4 (words : I → LocalWords4) (σ : Density (PairSpace × Basis E))
    (h : GeometricHost4 I) :
    geometricObservation4 words σ h = originalObservation4 words (originalInput4 σ) h := by
  unfold geometricObservation4 originalObservation4
  rw [geometric_index_return4]

theorem geometric_sample_retained4 (words : I → LocalWords4) (h : GeometricHost4 I) :
    words (scheduleMicroNext h).2 = words h.2 := rfl

theorem geometric_host_terminal4 (h : I) :
    scheduleMicroNext (terminalClock 4,h) = (terminalClock 4,h) := scheduleMicroNext_terminal h

theorem geometric_observation_clock4 (words : I → LocalWords4) (σ : Density (PairSpace × Basis E))
    (h : GeometricHost4 I) : (geometricObservation4 words σ h).1 = h.1 := rfl

variable [Fintype I] [DecidableEq I]

/-- Comparison to the existing classical ensemble host, with actual fixed labels. -/
theorem geometric_classical_ensemble_return4 (words : I → LocalWords4)
    (d : OriginalD → Bool) (f : OriginalF → Bool) (t : EvaporationClock 4) (i : I) :
    geometricObservation4 words (classicalDFInput4 d f) (t,i) =
      classicalEnsembleGridObservation (fun i => localSchedule4 (words i)) (t,(i,(d,f))) := by
  rw [geometric_observation_return4]
  unfold originalObservation4
  rw [original_input_classical4]
  rfl

/-- Quantum comparison retains the Bell diary reference; it is not a classical surrogate. -/
theorem geometric_quantum_ensemble_return4 (words : I → LocalWords4)
    (f : OriginalF → Bool) (t : EvaporationClock 4) (i : I) :
    geometricObservation4 words (quantumDFInput4 f) (t,i) =
      quantumEnsembleGridObservation (fun i => localSchedule4 (words i)) (t,(i,f)) := by
  rw [geometric_observation_return4]
  unfold originalObservation4
  rw [original_input_quantum4]
  rfl

#print axioms geometric_state_return4
#print axioms geometric_radiation_return4
#print axioms geometric_entropy_return4
#print axioms geometric_index_return4
#print axioms geometric_prepared_index_exact4
#print axioms original_input_classical4
#print axioms original_input_quantum4
#print axioms original_input_classical_purified4
#print axioms original_input_coherent4
#print axioms geometric_quantum_index_exact4
#print axioms geometric_final_path_return4
#print axioms geometric_index_final_return4
#print axioms geometric_observation_return4
#print axioms geometric_sample_retained4
#print axioms geometric_host_terminal4
#print axioms geometric_observation_clock4
#print axioms geometric_classical_ensemble_return4
#print axioms geometric_quantum_ensemble_return4
end SixBirdsBH.Replica
