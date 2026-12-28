import SixBirdsBH.Decoding.OneWireRecovery

noncomputable section
set_option maxHeartbeats 600000
namespace SixBirdsBH.Decoding
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
open scoped BigOperators Matrix Kronecker

/-- Squared Bell fidelity, with an explicitly bounded infidelity tolerance. -/
def OneApproxSuccess (ρ : Density (Qubit × Qubit)) (w : List OneGate) (ε : ℝ) : Prop :=
  0≤ε ∧ ε≤1 ∧ 1-ε≤oneBellFidelity (oneRun w ρ)

def OneApproxAtDepth (ρ : Density (Qubit × Qubit)) (d : ℕ) (ε : ℝ) : Prop :=
  ∃ w : List OneGate,oneDepth w≤d ∧ OneApproxSuccess ρ w ε

theorem one_exact_implies_approx (ρ : Density (Qubit × Qubit)) (w : List OneGate)
    (h : OneExactSuccess ρ w) (ε : ℝ) (hε : 0≤ε) (hε1 : ε≤1) : OneApproxSuccess ρ w ε := by
  refine ⟨hε,hε1,?_⟩
  rw [h,bell_fidelity_one]
  linarith

theorem one_approx_monotone (ρ : Density (Qubit × Qubit)) (w : List OneGate)
    {ε δ : ℝ} (h : OneApproxSuccess ρ w ε) (hεδ : ε≤δ) (hδ : δ≤1) :
    OneApproxSuccess ρ w δ := ⟨h.1.trans hεδ,hδ,by linarith [h.2.2]⟩

theorem one_hadamard_zero_approx (ε : ℝ) (hε : 0≤ε) (hε1 : ε≤1) :
    OneApproxAtDepth oneTerminalSource 0 ε ↔ ε=1 := by
  constructor
  · rintro ⟨w,hw,hs⟩
    have hz : oneDepth w=0 := by omega
    have he := (one_depth_zero_iff w).mp hz
    subst w
    rcases hs with ⟨_,_,hs⟩
    rw [oneRun_nil,oneTerminalSource_encoded,one_hadamard_fidelity_zero] at hs
    linarith
  · rintro rfl
    refine ⟨[],by simp [oneDepth],by norm_num [OneApproxSuccess,oneRun_nil,
      oneTerminalSource_encoded,one_hadamard_fidelity_zero]⟩

/-- Exact tolerance/depth boundary for the actual emitted Hadamard source. -/
theorem one_hadamard_approx_boundary (d : ℕ) (ε : ℝ) (hε : 0≤ε) (hε1 : ε≤1) :
    OneApproxAtDepth oneTerminalSource d ε ↔ 1≤d ∨ ε=1 := by
  constructor
  · intro h
    by_cases hd : 1≤d
    · exact Or.inl hd
    · have hz : d=0 := by omega
      exact Or.inr ((one_hadamard_zero_approx ε hε hε1).mp (hz ▸ h))
  · rintro (hd | he)
    · exact ⟨[.h],by simpa [oneDepth] using hd,
        one_exact_implies_approx _ _ one_hadamard_decoder_success ε hε hε1⟩
    · obtain ⟨w,hw,hs⟩ := (one_hadamard_zero_approx ε hε hε1).mpr he
      exact ⟨w,by omega,hs⟩

theorem one_phase_fidelity_half : oneBellFidelity (oneEncodedBell [.s])=1/2 := by
  norm_num [oneBellFidelity,Matrix.trace,Matrix.mul_apply,Fintype.sum_prod_type,Fin.sum_univ_succ,
    oneEncodedBell_entry,bell_density_entry,oneWordMatrix,OneGate.matrix,SingleClifford.matrix,Matrix.one_apply]

theorem one_phase_decoder_exact : OneExactSuccess (oneEncodedBell [.s]) [.sdg] := by
  simpa only [OneExactSuccess,oneInverseWord,List.reverse_cons,List.reverse_nil,List.nil_append,
    List.map_singleton,OneGate.inverse] using one_inverse_recovery [.s]

theorem one_phase_identity_not_exact : ¬OneExactSuccess (oneEncodedBell [.s]) [] := by
  intro h
  have he : oneEncodedBell [.s]=bellDensity Qubit := by
    simpa only [OneExactSuccess,oneRun_nil] using h
  have hf := congrArg oneBellFidelity he
  rw [one_phase_fidelity_half,bell_fidelity_one] at hf
  norm_num at hf

/-- A physical one-qubit phase source has approximate success before its exact boundary.
The separate toy source adapter checks it as the original legal S evaporation schedule. -/
theorem one_phase_approx_before_exact :
    OneApproxAtDepth (oneEncodedBell [.s]) 0 (1/2) ∧
      ¬OneSuccessAtDepth (oneEncodedBell [.s]) 0 ∧ OneExactSuccess (oneEncodedBell [.s]) [.sdg] := by
  refine ⟨⟨[],by simp [oneDepth],?_⟩,?_,one_phase_decoder_exact⟩
  · change 0≤(1/2 : ℝ) ∧ (1/2 : ℝ)≤1 ∧
      1-(1/2 : ℝ)≤oneBellFidelity (oneRun [] (oneEncodedBell [.s]))
    rw [oneRun_nil,one_phase_fidelity_half]
    norm_num
  · rintro ⟨w,hw,hs⟩
    have hz : oneDepth w=0 := by omega
    have he : w=[] := (one_depth_zero_iff w).mp hz
    subst w
    exact one_phase_identity_not_exact hs

end SixBirdsBH.Decoding
