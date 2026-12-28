import SixBirdsBH.Decoding.QuantumAncillaWire
import SixBirdsBH.Decoding.QuantumUnitGate

noncomputable section
set_option maxHeartbeats 800000
open scoped BigOperators Matrix Kronecker
namespace SixBirdsBH.Decoding
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Instruments

def unitFreshCode : QuantumCode Unit Unit 1 0 :=
  ⟨⟨⟨1,by omega⟩,⟨[],(mem_multiBoundedWords _ _).mpr (by simp [multiDepth])⟩,
    {unitFresh},fun _ => ()⟩,singletonWireEquiv unitFresh⟩

theorem unit_fresh_code_output : quantumCodeRun unitFreshCode unitQuantumSource=
    (maximallyMixed (Basis Unit)).tensor (basisState (zeroWord Unit)) := by
  change singletonQuantumOutput 1 unitFresh unitQuantumSource=_
  rw [singleton_fresh_with_ancilla,unit_source_reference]

theorem unit_fresh_code_fidelity : quantumBellFidelity (quantumCodeRun unitFreshCode unitQuantumSource)=1/4 := by
  rw [unit_fresh_code_output,unit_fresh_output_fidelity]

/-- Every zero-instruction code in the full cap-one/output-wire class. No
classical factor or basis permutation is substituted for its quantum output. -/
theorem unit_zero_code_outputs (c : QuantumCode Unit Unit 1 0) :
    quantumCodeRun c unitQuantumSource=unitQuantumSource ∨
      quantumCodeRun c unitQuantumSource=(maximallyMixed (Basis Unit)).tensor (basisState (zeroWord Unit)) := by
  rcases c with ⟨⟨a,⟨w,hw⟩,out,decode⟩,e⟩
  have hz : w=[] := List.length_eq_zero_iff.mp (Nat.le_zero.mp
    ((mem_multiBoundedWords (W:=AncillaWires Unit a.val) w 0).mp hw))
  subst w
  obtain ⟨q,hq⟩ := unit_output_singleton out e
  subst out
  rw [singleton_wire_chart_unique q e]
  fin_cases a
  · cases q
    change singletonQuantumOutput 0 () unitQuantumSource=_ ∨ _
    exact Or.inl (singleton_no_ancilla_output _)
  · rcases two_unit_wires_cases q with rfl | rfl
    · change singletonQuantumOutput 1 unitPhysical unitQuantumSource=_ ∨ _
      exact Or.inl (singleton_physical_with_ancilla _)
    · change singletonQuantumOutput 1 unitFresh unitQuantumSource=_ ∨ _
      exact Or.inr (singleton_fresh_with_ancilla unitQuantumSource |>.trans (by rw [unit_source_reference]))

theorem unit_zero_code_fidelity (c : QuantumCode Unit Unit 1 0) :
    quantumBellFidelity (quantumCodeRun c unitQuantumSource)=0 ∨
      quantumBellFidelity (quantumCodeRun c unitQuantumSource)=1/4 := by
  rcases unit_zero_code_outputs c with h | h
  · exact Or.inl ((congrArg quantumBellFidelity h).trans unit_source_fidelity_zero)
  · exact Or.inr ((congrArg quantumBellFidelity h).trans unit_fresh_output_fidelity)

theorem unit_zero_code_fidelity_le (c : QuantumCode Unit Unit 1 0) :
    quantumBellFidelity (quantumCodeRun c unitQuantumSource)≤1/4 := by
  rcases unit_zero_code_fidelity c with h | h <;> rw [h] <;> norm_num

theorem unit_no_zero_exact : ¬QuantumExactAt unitQuantumSource 1 0 := by
  rintro ⟨c,hc⟩
  have hb := unit_zero_code_fidelity_le c
  have he := congrArg quantumBellFidelity hc
  rw [quantum_bell_fidelity_one] at he
  linarith

theorem unit_enlarged_exact_boundary (d : ℕ) : QuantumExactAt unitQuantumSource 1 d ↔ 1≤d := by
  constructor
  · intro h
    by_contra hn
    have hz : d=0 := by omega
    subst d
    exact unit_no_zero_exact h
  · intro hd
    exact quantum_exact_at_monotone unitQuantumSource ⟨unitGateCode .h,unit_hadamard_exact⟩ (by omega) hd

/-- Exact all-tolerance boundary for the declared ancilla-cap-one class. The
additional fresh output improves zero-depth fidelity, while exact depth stays one. -/
theorem unit_enlarged_approx_boundary (d : ℕ) (ε : ℝ) (hε : 0≤ε) (hε1 : ε≤1) :
    QuantumApproxAt unitQuantumSource 1 d ε ↔ 1≤d ∨ 3/4≤ε := by
  constructor
  · rintro ⟨c,hc⟩
    by_cases hd : 1≤d
    · exact Or.inl hd
    · have hz : d=0 := by omega
      subst d
      have hb := unit_zero_code_fidelity_le c
      exact Or.inr (by linarith [hc.2.2])
  · rintro (hd | he)
    · obtain ⟨c,hc⟩ := (unit_enlarged_exact_boundary d).mpr hd
      exact ⟨c,quantum_exact_implies_approx _ _ hc hε hε1⟩
    · refine quantum_approx_at_monotone unitQuantumSource ε (a:=1) (d:=0) ?_ (le_refl _) (Nat.zero_le d)
      refine ⟨unitFreshCode,hε,hε1,?_⟩
      rw [unit_fresh_code_fidelity]
      linarith

theorem old_fixed_output_tolerance_not_portable :
    QuantumApproxAt unitQuantumSource 1 0 (3/4) ∧ ¬OneApproxAtDepth oneTerminalSource 0 (3/4) := by
  constructor
  · exact (unit_enlarged_approx_boundary 0 (3/4) (by norm_num) (by norm_num)).mpr (Or.inr le_rfl)
  · intro h
    have he := (one_hadamard_zero_approx (3/4) (by norm_num) (by norm_num)).mp h
    norm_num at he

end SixBirdsBH.Decoding
