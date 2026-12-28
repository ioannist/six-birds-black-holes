import SixBirdsBH.Replica.GeometricHost
import SixBirdsBH.Prediction.EntropyConditional.Rows
import SixBirdsBH.Evaporation.FinalChannelSource.Law

/-!
Actual retained finite-source current/next laws for the four-wire geometric
code. Both times use the SAME finite sample of actual local words. Joint laws
are pushforwards of that sample, and rows are derived Bayes laws. No entropy
path, desired joint law, or desired conditional row is a primitive.
-/
noncomputable section
open scoped BigOperators
namespace SixBirdsBH.Replica
attribute [local instance] Classical.propDecidable
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Prediction
open SixBirdsBH.Evaporation.GeometricFrontier SixBirdsBH.Information
open SixBirdsBH.Prediction.EntropyConditional
open SixBirdsBH.Evaporation.FinalChannelSource (push_comp)

variable {I E : Type*} [Fintype I] [DecidableEq I] [Fintype E] [DecidableEq E]

/-- Any finite joint observation, including two-time events, transports to the
actual finite physical-channel carrier under the pushed local-code law. -/
theorem geometric_final_observation_law4 {B : Type*} [Fintype B] [DecidableEq B]
    (μ : FiniteLaw I) (words : I → LocalWords4) (σ : Density (PairSpace × Basis E))
    (observe : SixBirdsBH.Evaporation.FinalChannelSource.RadiationPath originalOrder4 E → B) :
    μ.push (fun i => observe (geometricRetainedPath4 (words i) σ)) =
      (μ.push (fun i => geometricFinalChannel4 (words i))).push
        (fun C => observe (SixBirdsBH.Evaporation.FinalChannelSource.finalPath
          (order:=originalOrder4) C (originalInput4 σ))) := by
  simp_rw [geometric_final_path_return4]
  rw [push_comp]
  rfl

def geometricCurrent4 (μ : FiniteLaw I) (words : I → LocalWords4)
    (σ : Density (PairSpace × Basis E)) (t : EvaporationClock 4) : FiniteLaw (EntropyGrid 4) :=
  μ.push (fun i => geometricIndex4 (words i) σ t)

def geometricJoint4 (μ : FiniteLaw I) (words : I → LocalWords4)
    (σ : Density (PairSpace × Basis E)) (t : EvaporationClock 4) :
    FiniteLaw (EntropyGrid 4 × EntropyGrid 4) :=
  trueJoint μ (fun i => geometricIndex4 (words i) σ t)
    (fun i => geometricIndex4 (words i) σ (nextClock t))

def geometricRow4 (μ : FiniteLaw I) (words : I → LocalWords4)
    (σ : Density (PairSpace × Basis E)) (t : EvaporationClock 4) (s : EntropyGrid 4) :
    FiniteLaw (EntropyGrid 4) :=
  trueRow μ (fun i => geometricIndex4 (words i) σ t)
    (fun i => geometricIndex4 (words i) σ (nextClock t)) s

def sourceCurrent4 (μ : FiniteLaw I) (words : I → LocalWords4)
    (ρ : Density (Basis OriginalP4 × Basis E)) (t : EvaporationClock 4) : FiniteLaw (EntropyGrid 4) :=
  μ.push (fun i => sourceIndex (localSchedule4 (words i)) ρ t)

def sourceJoint4 (μ : FiniteLaw I) (words : I → LocalWords4)
    (ρ : Density (Basis OriginalP4 × Basis E)) (t : EvaporationClock 4) :
    FiniteLaw (EntropyGrid 4 × EntropyGrid 4) :=
  trueJoint μ (fun i => sourceIndex (localSchedule4 (words i)) ρ t)
    (fun i => sourceIndex (localSchedule4 (words i)) ρ (nextClock t))

def sourceRow4 (μ : FiniteLaw I) (words : I → LocalWords4)
    (ρ : Density (Basis OriginalP4 × Basis E)) (t : EvaporationClock 4) (s : EntropyGrid 4) :
    FiniteLaw (EntropyGrid 4) :=
  trueRow μ (fun i => sourceIndex (localSchedule4 (words i)) ρ t)
    (fun i => sourceIndex (localSchedule4 (words i)) ρ (nextClock t)) s

/-- Concrete two-time entropy law on the original finite channel host. -/
theorem geometric_channel_joint_return4 (μ : FiniteLaw I) (words : I → LocalWords4)
    (σ : Density (PairSpace × Basis E)) (t : EvaporationClock 4) :
    geometricJoint4 μ words σ t =
      trueJoint (μ.push (fun i => geometricFinalChannel4 (words i)))
        (finalReadout4 (originalInput4 σ) t) (finalReadout4 (originalInput4 σ) (nextClock t)) := by
  unfold geometricJoint4 trueJoint
  rw [push_comp]
  simp_rw [geometric_index_final_return4]
  rfl

theorem geometric_channel_current_return4 (μ : FiniteLaw I) (words : I → LocalWords4)
    (σ : Density (PairSpace × Basis E)) (t : EvaporationClock 4) :
    geometricCurrent4 μ words σ t =
      (μ.push (fun i => geometricFinalChannel4 (words i))).push (finalReadout4 (originalInput4 σ) t) := by
  unfold geometricCurrent4
  rw [push_comp]
  simp_rw [geometric_index_final_return4]
  rfl

theorem geometric_current_return4 (μ : FiniteLaw I) (words : I → LocalWords4)
    (σ : Density (PairSpace × Basis E)) (t : EvaporationClock 4) :
    geometricCurrent4 μ words σ t = sourceCurrent4 μ words (originalInput4 σ) t := by
  unfold geometricCurrent4 sourceCurrent4
  simp_rw [geometric_index_return4]

theorem geometric_joint_return4 (μ : FiniteLaw I) (words : I → LocalWords4)
    (σ : Density (PairSpace × Basis E)) (t : EvaporationClock 4) :
    geometricJoint4 μ words σ t = sourceJoint4 μ words (originalInput4 σ) t := by
  unfold geometricJoint4 sourceJoint4
  simp_rw [geometric_index_return4]

/-- Equality includes the library's owned zero-support extension. -/
theorem geometric_row_return4 (μ : FiniteLaw I) (words : I → LocalWords4)
    (σ : Density (PairSpace × Basis E)) (t : EvaporationClock 4) (s : EntropyGrid 4) :
    geometricRow4 μ words σ t s = sourceRow4 μ words (originalInput4 σ) t s := by
  unfold geometricRow4 sourceRow4
  simp_rw [geometric_index_return4]

theorem geometric_joint_disintegration4 (μ : FiniteLaw I) (words : I → LocalWords4)
    (σ : Density (PairSpace × Basis E)) (t : EvaporationClock 4) (s z : EntropyGrid 4) :
    (geometricJoint4 μ words σ t).mass (s,z) =
      (geometricCurrent4 μ words σ t).mass s * (geometricRow4 μ words σ t s).mass z :=
  actual_joint_disintegration _ _ _ _ _

/-- Bayes rows transport to the genuine finite-channel host on support. -/
theorem geometric_channel_supported_row_return4 (μ : FiniteLaw I) (words : I → LocalWords4)
    (σ : Density (PairSpace × Basis E)) (t : EvaporationClock 4) (s : EntropyGrid 4)
    (hs : 0 < (geometricCurrent4 μ words σ t).mass s) :
    geometricRow4 μ words σ t s =
      trueRow (μ.push (fun i => geometricFinalChannel4 (words i)))
        (finalReadout4 (originalInput4 σ) t) (finalReadout4 (originalInput4 σ) (nextClock t)) s := by
  apply FiniteLaw.ext
  intro z
  apply mul_left_cancel₀ (ne_of_gt hs)
  rw [← geometric_joint_disintegration4,geometric_channel_joint_return4,
    actual_joint_disintegration,← geometric_channel_current_return4]

theorem geometric_supported_row4 (μ : FiniteLaw I) (words : I → LocalWords4)
    (σ : Density (PairSpace × Basis E)) (t : EvaporationClock 4) (s z : EntropyGrid 4)
    (hs : 0 < (geometricCurrent4 μ words σ t).mass s) :
    (geometricRow4 μ words σ t s).mass z =
      (geometricJoint4 μ words σ t).mass (s,z) / (geometricCurrent4 μ words σ t).mass s := by
  apply (eq_div_iff (ne_of_gt hs)).mpr
  simpa only [mul_comm] using (geometric_joint_disintegration4 μ words σ t s z).symm

/-- An unsupported current value uses the unconditioned next marginal. -/
theorem geometric_unsupported_row4 (μ : FiniteLaw I) (words : I → LocalWords4)
    (σ : Density (PairSpace × Basis E)) (t : EvaporationClock 4) (s : EntropyGrid 4)
    (hs : (geometricCurrent4 μ words σ t).mass s = 0) :
    geometricRow4 μ words σ t s = geometricCurrent4 μ words σ (nextClock t) := by
  unfold geometricRow4
  rw [true_row_unsupported μ _ _ s hs]
  apply FiniteLaw.ext
  intro z
  unfold geometricCurrent4 FiniteLaw.mixture FiniteLaw.push
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : geometricIndex4 (words i) σ (nextClock t) = z
  · simp [FiniteLaw.point,hi]
  · simp [FiniteLaw.point,hi,Ne.symm hi]

theorem geometric_terminal_supported_row4 (μ : FiniteLaw I) (words : I → LocalWords4)
    (σ : Density (PairSpace × Basis E)) (s : EntropyGrid 4)
    (hs : 0 < (geometricCurrent4 μ words σ (terminalClock 4)).mass s) :
    geometricRow4 μ words σ (terminalClock 4) s = FiniteLaw.point s := by
  unfold geometricRow4 trueRow
  simp only [nextClock_terminal]
  apply FiniteLaw.ext
  intro z
  apply mul_left_cancel₀ (ne_of_gt hs)
  unfold geometricCurrent4
  rw [FiniteLaw.weighted_conditional]
  change (∑ i, if geometricIndex4 (words i) σ (terminalClock 4) = s then
      μ.mass i * (FiniteLaw.point (geometricIndex4 (words i) σ (terminalClock 4))).mass z else 0) =
    (∑ i, if geometricIndex4 (words i) σ (terminalClock 4) = s then μ.mass i else 0) *
      (FiniteLaw.point s).mass z
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : geometricIndex4 (words i) σ (terminalClock 4) = s <;> simp [hi]

/-- Finite microhost law: sample once, attach a clock, retain the sample. -/
def geometricHostLaw4 (μ : FiniteLaw I) (t : EvaporationClock 4) : FiniteLaw (GeometricHost4 I) :=
  μ.atClock t

def geometricHostJoint4 (ν : FiniteLaw (GeometricHost4 I)) (words : I → LocalWords4)
    (σ : Density (PairSpace × Basis E)) : FiniteLaw (GridState 4 × GridState 4) :=
  trueJoint ν (geometricObservation4 words σ) (geometricObservation4 words σ ∘ scheduleMicroNext)

def geometricHostRow4 (ν : FiniteLaw (GeometricHost4 I)) (words : I → LocalWords4)
    (σ : Density (PairSpace × Basis E)) (y : GridState 4) : FiniteLaw (GridState 4) :=
  trueRow ν (geometricObservation4 words σ) (geometricObservation4 words σ ∘ scheduleMicroNext) y

def originalHostJoint4 (ν : FiniteLaw (GeometricHost4 I)) (words : I → LocalWords4)
    (ρ : Density (Basis OriginalP4 × Basis E)) : FiniteLaw (GridState 4 × GridState 4) :=
  trueJoint ν (originalObservation4 words ρ) (originalObservation4 words ρ ∘ scheduleMicroNext)

def originalHostRow4 (ν : FiniteLaw (GeometricHost4 I)) (words : I → LocalWords4)
    (ρ : Density (Basis OriginalP4 × Basis E)) (y : GridState 4) : FiniteLaw (GridState 4) :=
  trueRow ν (originalObservation4 words ρ) (originalObservation4 words ρ ∘ scheduleMicroNext) y

/-- Full clocked joint law comparison to the actual original finite host. -/
theorem geometric_host_joint_return4 (ν : FiniteLaw (GeometricHost4 I)) (words : I → LocalWords4)
    (σ : Density (PairSpace × Basis E)) :
    geometricHostJoint4 ν words σ = originalHostJoint4 ν words (originalInput4 σ) := by
  unfold geometricHostJoint4 originalHostJoint4 trueJoint
  simp only [Function.comp_apply]
  simp_rw [geometric_observation_return4]

theorem geometric_host_row_return4 (ν : FiniteLaw (GeometricHost4 I)) (words : I → LocalWords4)
    (σ : Density (PairSpace × Basis E)) (y : GridState 4) :
    geometricHostRow4 ν words σ y = originalHostRow4 ν words (originalInput4 σ) y := by
  have hobs : geometricObservation4 words σ = originalObservation4 words (originalInput4 σ) :=
    funext (fun x => geometric_observation_return4 words σ x)
  unfold geometricHostRow4 originalHostRow4
  rw [hobs]

/-- Source joint laws and host joint laws differ only by adjoining known clocks. -/
theorem geometric_clocked_joint4 (μ : FiniteLaw I) (words : I → LocalWords4)
    (σ : Density (PairSpace × Basis E)) (t : EvaporationClock 4) :
    geometricHostJoint4 (geometricHostLaw4 μ t) words σ =
      (geometricJoint4 μ words σ t).push (fun p => ((t,p.1),(nextClock t,p.2))) := by
  unfold geometricHostJoint4 geometricHostLaw4 geometricJoint4 trueJoint FiniteLaw.atClock
  rw [push_comp,push_comp]
  rfl

theorem geometric_host_disintegration4 (ν : FiniteLaw (GeometricHost4 I)) (words : I → LocalWords4)
    (σ : Density (PairSpace × Basis E)) (y z : GridState 4) :
    (geometricHostJoint4 ν words σ).mass (y,z) =
      (ν.push (geometricObservation4 words σ)).mass y * (geometricHostRow4 ν words σ y).mass z :=
  actual_joint_disintegration _ _ _ _ _

/-- Existing absorbing host convention agrees on every supported row. -/
theorem geometric_absorbing_host_row4 (ν : FiniteLaw (GeometricHost4 I)) (words : I → LocalWords4)
    (σ : Density (PairSpace × Basis E)) (y : GridState 4)
    (hy : 0 < (ν.push (geometricObservation4 words σ)).mass y) :
    absorbingConditionalKernel ν (geometricObservation4 words σ) y = geometricHostRow4 ν words σ y := by
  exact absorbingConditionalKernel_supported ν (geometricObservation4 words σ)
    (geometric_observation_clock4 words σ) y hy

#print axioms geometric_final_observation_law4
#print axioms geometric_channel_joint_return4
#print axioms geometric_channel_current_return4
#print axioms geometric_current_return4
#print axioms geometric_joint_return4
#print axioms geometric_row_return4
#print axioms geometric_joint_disintegration4
#print axioms geometric_channel_supported_row_return4
#print axioms geometric_supported_row4
#print axioms geometric_unsupported_row4
#print axioms geometric_terminal_supported_row4
#print axioms geometric_host_joint_return4
#print axioms geometric_host_row_return4
#print axioms geometric_clocked_joint4
#print axioms geometric_host_disintegration4
#print axioms geometric_absorbing_host_row4
end SixBirdsBH.Replica
