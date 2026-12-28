import SixBirdsBH.Decoding.QuantumZeroBoundary

noncomputable section
set_option maxHeartbeats 800000
namespace SixBirdsBH.Decoding
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery

theorem unit_cap_zero_output (c : QuantumCode Unit Unit 0 0) :
    quantumCodeRun c unitQuantumSource=unitQuantumSource := by
  rcases c with ⟨⟨a,⟨w,hw⟩,out,decode⟩,e⟩
  have hz : w=[] := List.length_eq_zero_iff.mp (Nat.le_zero.mp
    ((mem_multiBoundedWords (W:=AncillaWires Unit a.val) w 0).mp hw))
  subst w
  obtain ⟨q,hq⟩ := unit_output_singleton out e
  subst out
  rw [singleton_wire_chart_unique q e]
  fin_cases a
  cases q
  exact singleton_no_ancilla_output unitQuantumSource

theorem unit_cap_zero_approx_boundary (d : ℕ) (ε : ℝ) (hε : 0≤ε) (hε1 : ε≤1) :
    QuantumApproxAt unitQuantumSource 0 d ε ↔ 1≤d ∨ ε=1 := by
  constructor
  · rintro ⟨c,hc⟩
    by_cases hd : 1≤d
    · exact Or.inl hd
    · have hz : d=0 := by omega
      subst d
      have he := unit_cap_zero_output c
      have hf := hc.2.2
      rw [he,unit_source_fidelity_zero] at hf
      exact Or.inr (by linarith)
  · rintro (hd | he)
    · let c := QuantumCode.weaken (unitGateCode .h) le_rfl hd
      exact ⟨c,quantum_exact_implies_approx _ _ unit_hadamard_exact hε hε1⟩
    · subst ε
      let z : QuantumCode Unit Unit 0 0 :=
        ⟨⟨⟨0,by omega⟩,⟨[],(mem_multiBoundedWords _ _).mpr (by simp [multiDepth])⟩,
          {()},fun _ => ()⟩,singletonWireEquiv ()⟩
      refine quantum_approx_at_monotone unitQuantumSource 1 (a:=0) (d:=0) ?_ le_rfl (Nat.zero_le d)
      refine ⟨z,by norm_num,by norm_num,?_⟩
      rw [unit_cap_zero_output,unit_source_fidelity_zero]
      norm_num

theorem unit_cap_zero_exact_boundary (d : ℕ) : QuantumExactAt unitQuantumSource 0 d ↔ 1≤d := by
  constructor
  · intro h
    exact (unit_enlarged_exact_boundary d).mp
      (quantum_exact_at_monotone unitQuantumSource h (by omega) le_rfl)
  · intro h
    exact quantum_exact_at_monotone unitQuantumSource ⟨unitGateCode .h,unit_hadamard_exact⟩ le_rfl h

end SixBirdsBH.Decoding
