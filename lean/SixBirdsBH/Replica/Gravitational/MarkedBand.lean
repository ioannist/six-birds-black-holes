import SixBirdsBH.Replica.Gravitational.MarkedSource

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.MarkedLimit
open Matrix Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Matrix BigOperators Matrix.Norms.L2Operator
set_option maxHeartbeats 480000
open SoftClock TwinRecord HardRecord BohrSpectralQuantiles BohrBeyEquilibrium BohrThermalEmissionContinuumReturn BohrBeyRigidity
variable {l a C β lo hi Φ M K L q g Ω T F S : ℝ} {D : ℕ}
variable {W : Type*} [MeasurableSpace W]

open SourceLimit
variable {n : ℕ → ℕ} {δ ε η r : ℝ} {k m : ℕ}
variable {H : Type*} [MetricSpace H] [CompactSpace H]
variable {h : 0 < l} {J : Band}

def window (J : Band) : Set ℝ :=
  match J with
  | none => Set.univ
  | some (u,v) => Icc u v

def region (l Φ : ℝ) (J : Band) := energyAt l Φ ⁻¹' window J

theorem window_closed (J : Band) : IsClosed (window J) := by
  rcases J with _|⟨u,v⟩
  · exact isClosed_univ
  · exact isClosed_Icc

theorem en_cont (l Φ : ℝ) : Continuous (energyAt l Φ) := by
  unfold energyAt bohrSpectralEnergy
  fun_prop

theorem region_closed (l Φ : ℝ) (J : Band) : IsClosed (region l Φ J) :=
  (window_closed J).preimage (en_cont l Φ)

theorem projection (h : 0 < l) :
    (qLaw h : Measure ℝ).map (point h) = bohrRawQProbabilityMeasure l := by
  haveI := bohr_raw_q_probability_measure_isProb h
  have hm : Measurable (point h) := continuous_projIcc.measurable
  apply MeasureTheory.ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  rw [integral_map hm.aemeasurable f.continuous.aestronglyMeasurable]
  exact mass_identity h ⟨f,f.continuous⟩

theorem energy_measure (h : 0 < l) (Φ : ℝ) :
    (bohrRawQProbabilityMeasure l).map (energyAt l Φ) =
      (bohrEquilibriumEnergyLaw h (SourceLimit.unitCost Φ l) : Measure ℝ) := by
  have hm : Measurable (point h) := continuous_projIcc.measurable
  rw [← projection h, Measure.map_map (en_cont _ _).measurable hm]
  refine Measure.map_congr ?_
  filter_upwards [SourceLimit.supported h] with x hx
  change energyAt l Φ (point h x) = SourceLimit.unitCost Φ l * (1 - x / bohrRawRadius l)
  have he : x ∈ Icc (-bohrRawRadius l) (bohrRawRadius l) := abs_le.mp hx
  rw [energyAt,point,projIcc_of_mem _ he]
  unfold bohrSpectralEnergy SourceLimit.unitCost
  dsimp
  ring

theorem weight_pos (h : 0 < l) (Φ : ℝ) (hm : Admitted h (SourceLimit.unitCost Φ l) J) :
    0 < bohrRawQProbabilityMeasure l (region l Φ J) := by
  rw [region,← Measure.map_apply (en_cont _ _).measurable (window_closed J).measurableSet,
    energy_measure h]
  rcases J with _|⟨u,v⟩
  · simp [window]
  · exact hm

theorem boundary_null (h : 0 < l) (hΦ : 0 < Φ) (J : Band) :
    bohrRawQProbabilityMeasure l (frontier (region l Φ J)) = 0 := by
  refine measure_mono_null ((en_cont l Φ).frontier_preimage_subset (window J)) ?_
  rw [← Measure.map_apply (en_cont _ _).measurable isClosed_frontier.measurableSet,
    energy_measure h]
  rcases J with _|⟨u,v⟩
  · simp [window]
  by_cases hv : u ≤ v
  · rw [window,frontier_Icc hv,← Set.singleton_union]
    have hc : 0 < SourceLimit.unitCost Φ l := by unfold SourceLimit.unitCost; positivity
    exact measure_union_null (bohr_equilibrium_energy_atomless h hc u)
      (bohr_equilibrium_energy_atomless h hc v)
  · simp [window,Icc_eq_empty (not_le.mp hv).not_ge]

#print axioms projection
#print axioms energy_measure
#print axioms weight_pos
#print axioms boundary_null
end SixBirdsBH.Replica.Gravitational.MarkedLimit
