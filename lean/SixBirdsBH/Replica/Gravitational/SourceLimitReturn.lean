import SixBirdsBH.Replica.Gravitational.SourceLimitUniform

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.SourceLimit
open Matrix Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Matrix BigOperators Matrix.Norms.L2Operator
set_option maxHeartbeats 480000
open SoftClock TwinRecord HardRecord BohrSpectralQuantiles BohrBeyEquilibrium BohrThermalEmissionContinuumReturn BohrBeyRigidity
variable {l a C β lo hi Φ M K L q g Ω T F S : ℝ} {D : ℕ}
variable {W : Type*} [MeasurableSpace W]

variable {f : ℕ → Sample → ℝ}

theorem promoted (h : 0 < l) (ha : 0 < a) (hf : Price (law h ha) f) (p : ℕ) :
    (∀ d, MemLp (fun w : Sample × ℝ => f d w.1 ^ p) 2 (MeasureSpaceOf h ha d)) ∧
      ∃ B : ℝ, 0 ≤ B ∧ ∀ d, (∫ w, (f d w.1 ^ p)^2 ∂MeasureSpaceOf h ha d) ≤ B := by
  obtain ⟨hl,B,hB,hb⟩ := envelope_all h ha hf p
  have hp (d) := measurePreserving_fst (μ := law h ha d) (ν := plusBohrSplitMeasure)
  refine ⟨fun d => (hl d).comp_measurePreserving (hp d),B,hB,fun d => ?_⟩
  have he := integral_map (μ := MeasureSpaceOf h ha d) (hp d).measurable.aemeasurable
    (f := fun w => (f d w ^ p)^2) (((hf.meas d).pow_const p).pow_const 2).aestronglyMeasurable
  rw [(hp d).map_eq] at he
  exact he.symm.le.trans (hb d)

theorem toPrice {μ : ℕ → Measure W} {s : ℕ → W → ℝ} (hs : Small μ s) : Price μ s :=
  ⟨hs.meas,hs.nn,0,le_rfl,s,hs,by simp⟩

/-- Fourth moment comparison for the *same* H, O, reference and split extension.
The H and O errors are unnormalized operator errors. -/
theorem fourth (bey : BeyTheorem24) (h : 0 < l) (ha : 0 < a) (C : ℝ) (R : ∀ d, Reference d) :
    (∀ d, MemLp (fun w : Sample × ℝ => joint h ha C (R d) w.1 ^ 2) 2 (MeasureSpaceOf h ha d)) ∧
      Tendsto (fun d => ∫ w, joint h ha C (R d) w.1 ^ 4 ∂MeasureSpaceOf h ha d) atTop (𝓝 0) := by
  have hs := joint_small bey h ha C R
  exact ⟨(promoted h ha (toPrice hs) 2).1,(hs.fst plusBohrSplitMeasure).lim 4 (by decide)⟩

/-- Simultaneous envelope for any two required powers, with K=0 for the
compression and K=max(1/(2Φ), |aλ|) for the splitting. -/
theorem pair_bounds (bey : BeyTheorem24) (h : 0 < l) (ha : 0 < a) (C : ℝ)
    (R : ∀ d, Reference d) (hK : 0 ≤ K) (u v : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ p : ℕ, p = u ∨ p = v → ∀ d,
      MemLp (fun w : Sample × ℝ => (envelope h ha C (R d) w.1 + K)^p) 2 (MeasureSpaceOf h ha d) ∧
      (∫ w, ((envelope h ha C (R d) w.1 + K)^p)^2 ∂MeasureSpaceOf h ha d) ≤ B := by
  have hf := (envelope_price bey h ha C R).add (Price.const hK)
  obtain ⟨hu,A,hA,hx⟩ := promoted h ha hf u
  obtain ⟨hv,B,hB,hy⟩ := promoted h ha hf v
  refine ⟨max A B,le_max_of_le_left hA,fun p hp d => ?_⟩
  rcases hp with rfl | rfl
  · exact ⟨hu d,le_max_of_le_left (hx d)⟩
  · exact ⟨hv d,le_max_of_le_right (hy d)⟩

#print axioms promoted
#print axioms fourth
#print axioms pair_bounds
end SixBirdsBH.Replica.Gravitational.SourceLimit
