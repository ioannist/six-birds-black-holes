import SixBirdsBH.Closure.SourceIndependence.OneGateScope
import SixBirdsBH.Closure.SourceIndependence.RainbowFiveCodeSource
import SixBirdsBH.Closure.Translation.Status

/-! The actual common-domain n5 cut3 source has native minimum one, for
every ancilla cap and every physical/fresh output choice. Both halves use
the same source: a paid physical H on the emitted original D, and the
all-output zero-code classification. No fixed-output minimum is transferred.
-/
noncomputable section
open scoped BigOperators Matrix Kronecker

namespace SixBirdsBH.Closure.SourceIndependence.RainbowFiveNative
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
  SixBirdsBH.Instruments SixBirdsBH.Decoding
open SixBirdsBH.Limits.Depth.NativeDepthMinimum
open SixBirdsBH.Closure.SourceIndependence.OneGateScope
open SixBirdsBH.Closure.SourceIndependence.RainbowFiveCodeSource

attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2400000

theorem one_H_exact (cap : ℕ) :
    CoherentCircuit.ExactSuccess (oneHCode cap (0 : Fin 3)) source :=
  OneGateScope.one_H_exact 0 source D_output

theorem finite_decoder (cap : ℕ) : HasFiniteDecoder cap source :=
  ⟨1,oneHCode cap (0 : Fin 3),one_H_exact cap⟩

theorem no_zero_coherent (cap : ℕ) :
    ¬∃ c : CoherentCircuit.Code (Fin 3) Unit cap 0,
      CoherentCircuit.ExactSuccess c source := by
  rintro ⟨c,hc⟩
  exact no_zero_exact cap ⟨c.val,hc⟩

theorem minimum_depth_one (cap : ℕ) :
    minimumDepth cap source (finite_decoder cap)=1 := by
  have hu := minimumDepth_le_of_success cap source (finite_decoder cap)
    (oneHCode cap (0 : Fin 3)) (one_H_exact cap)
  have hz : minimumDepth cap source (finite_decoder cap)≠0 := by
    intro h
    have hc := minimumDepth_attained cap source (finite_decoder cap)
    rw [h] at hc
    exact no_zero_coherent cap hc
  omega

theorem coherent_at_budget_iff (cap depth : ℕ) :
    (∃ c : CoherentCircuit.Code (Fin 3) Unit cap depth,
      CoherentCircuit.ExactSuccess c source) ↔ 1≤depth := by
  rw [code_at_budget_iff cap depth source (finite_decoder cap),minimum_depth_one]

theorem quantum_at_budget_iff (cap depth : ℕ) :
    QuantumExactAt source cap depth ↔ 1≤depth := by
  constructor
  · intro hc
    by_contra h
    have hz : depth=0 := by omega
    subst depth
    exact no_zero_exact cap hc
  · intro hd
    obtain ⟨c,hc⟩ := (coherent_at_budget_iff cap depth).mpr hd
    exact ⟨c.val,hc⟩

theorem optional_depth_one (cap : ℕ) :
    Translation.Status.optionalDepth cap source=some 1 := by
  simp only [Translation.Status.optionalDepth,dif_pos (finite_decoder cap)]
  rw [minimum_depth_one]

theorem over_budget_iff (cap budget : ℕ) :
    Translation.Status.status cap budget source .overBudget ↔ budget<1 := by
  rw [(Translation.Status.status_cases cap budget source).2.2.1,
    optional_depth_one]
  simp

theorem accessible_iff (cap budget : ℕ) :
    Translation.Status.status cap budget source .accessible ↔ 1≤budget := by
  rw [(Translation.Status.status_cases cap budget source).2.2.2,
    optional_depth_one]
  simp

theorem semantic_recovery : CoherentRecovery source :=
  Translation.Status.code_channel_sound (oneHCode 0 (0 : Fin 3)) source (one_H_exact 0)

theorem exact_and_approximate_boundary (cap : ℕ) {epsilon : ℝ}
    (hepsilon : epsilon<3/4) :
    QuantumExactAt source cap 1 ∧ ¬QuantumApproxAt source cap 0 epsilon :=
  ⟨(quantum_at_budget_iff cap 1).mpr (le_refl 1),no_zero_approx cap hepsilon⟩

#print axioms one_H_exact
#print axioms finite_decoder
#print axioms no_zero_coherent
#print axioms minimum_depth_one
#print axioms coherent_at_budget_iff
#print axioms quantum_at_budget_iff
#print axioms optional_depth_one
#print axioms over_budget_iff
#print axioms accessible_iff
#print axioms semantic_recovery
#print axioms exact_and_approximate_boundary

end SixBirdsBH.Closure.SourceIndependence.RainbowFiveNative
