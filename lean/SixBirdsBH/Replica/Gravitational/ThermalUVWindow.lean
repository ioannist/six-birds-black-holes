import SixBirdsBH.Replica.Gravitational.ThermalUVAngle

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.ThermalUV
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology BigOperators
set_option maxHeartbeats 560000
variable {l a C β lo hi Φ M K L q g Ω T F S : ℝ} {D : ℕ}
variable {u v t r x y z δ ε b : ℝ} {n m k : ℕ}


open SoftClock hiding unitCost window
open TwinRecord HardRecord BohrSpectralQuantiles BohrBeyEquilibrium
open BohrThermalEmissionContinuumReturn BohrBeyRigidity SourceLimit MarkedLimit
variable {J : Band}

theorem energy_nn (hl : 0 < l) (hΦ : 0 < Φ) (x : Cell l) : 0 ≤ energyAt l Φ x :=
  div_nonneg (sub_nonneg.mpr ((div_le_one (bohr_raw_radius_lt_wall hl).1).mpr x.2.2))
    (by positivity)

theorem cuts (hl : 0 < l) (hΦ : 0 < Φ) (a : ℝ) :
    bohrRawQProbabilityMeasure l (energyAt l Φ ⁻¹' {a}) = 0 := by
  rw [← Measure.map_apply (en_cont l Φ).measurable (measurableSet_singleton a),
    energy_measure hl]
  exact bohr_equilibrium_energy_atomless hl (by unfold unitCost; positivity) a

def interior_point (J : Band) := ∃ x ∈ interior (window J), 0 < x

theorem interior_of_admitted (hl : 0 < l) (hΦ : 0 < Φ)
    (hm : Admitted hl (unitCost Φ l) J) : interior_point J := by
  rcases J with _|⟨b,c⟩
  · exact ⟨1,by simp [window],one_pos⟩
  have hp := weight_pos hl Φ hm
  by_contra ht
  have hn : bohrRawQProbabilityMeasure l (region l Φ (some (b,c))) = 0 := by
    refine measure_mono_null ?_
      (measure_union_null (cuts hl hΦ 0) (measure_union_null (cuts hl hΦ b) (cuts hl hΦ c)))
    intro x hx
    change energyAt l Φ x ∈ Icc b c at hx
    change energyAt l Φ x = 0 ∨ energyAt l Φ x = b ∨ energyAt l Φ x = c
    by_contra he
    push Not at he
    apply ht
    refine ⟨energyAt l Φ x,?_,lt_of_le_of_ne (energy_nn hl hΦ x) (Ne.symm he.1)⟩
    rw [window,interior_Icc]
    exact ⟨lt_of_le_of_ne hx.1 (Ne.symm he.2.1),lt_of_le_of_ne hx.2 he.2.2⟩
  exact hp.ne' hn

def energy (Φ u : ℝ) := u^2/(4*Φ)

theorem en_continuous (Φ : ℝ) : Continuous (energy Φ) := by unfold energy; fun_prop

theorem atom_avoid (hΦ : 0 < Φ) (b : ℝ) :
    ∀ᵐ u ∂volume.restrict (Ioi (0:ℝ)), energy Φ u ≠ b := by
  have ha : ∀ᵐ u : ℝ ∂volume, u ≠ Real.sqrt (b*(4*Φ)) := by
    rw [ae_iff]
    simp
  filter_upwards [ae_restrict_mem measurableSet_Ioi,ae_restrict_of_ae ha]
    with u hu hne
  intro he
  apply hne
  rw [←he,energy,div_mul_cancel₀ _ (by positivity),Real.sqrt_sq (le_of_lt hu)]

#print axioms energy_nn
#print axioms cuts
#print axioms interior_point
#print axioms interior_of_admitted
#print axioms energy
#print axioms en_continuous
#print axioms atom_avoid
end SixBirdsBH.Replica.Gravitational.ThermalUV
