import SixBirdsBH.Instruments.Composition
import SixBirdsBH.Recovery.ResponseObstruction

/-! Actual quantum branch-to-description join. The post-measurement state is
constructed from the physical instrument, including null outcomes safely.
The zero-row fallback is the actual unconditional output. Weighted identities
retain full quantum entries, so the same construction applies with Ref/E_F
included in the instrument's untouched reference. No current-view Markov
autonomy or uninserted-history equality is assumed. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder

namespace SixBirdsBH.Closure.BranchState

open SixBirdsQGGR SixBirdsBH.Instruments SixBirdsBH.Recovery

variable {I O J Ω Ψ K L : Type*}
  [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
  [Fintype J] [DecidableEq J] [Fintype Ω] [DecidableEq Ω]
  [Fintype Ψ] [DecidableEq Ψ] [Fintype K] [Fintype L]

theorem trace_branch_eq (M : Instrument I O Ω K) (rho : Density I) (r : Ω) :
    Matrix.trace (M.branch r rho.matrix) = (M.probability r rho : ℂ) := by
  apply Complex.ext
  · rfl
  · have h := (Complex.le_def.mp (M.branch_positive r rho).trace_nonneg).2
    simpa using h.symm

/-- There is no division at an unsupported outcome. The selected fallback is
constructed from the SAME instrument/source, rather than a target-dependent
density supplied by a caller. -/
def state (M : Instrument I O Ω K) (rho : Density I) (r : Ω) : Density O :=
  if hz : M.probability r rho=0 then M.forget.apply rho else
  { matrix := ((M.probability r rho)⁻¹ : ℝ) • M.branch r rho.matrix
    positive := (M.branch_positive r rho).smul (inv_nonneg.mpr (M.probability_nonnegative r rho))
    trace_one := by
      rw [Matrix.trace_smul,trace_branch_eq]
      change (((M.probability r rho)⁻¹ : ℝ) : ℂ)*(M.probability r rho : ℂ)=1
      rw [← Complex.ofReal_mul,inv_mul_cancel₀ hz]
      rfl }

theorem state_null (M : Instrument I O Ω K) (rho : Density I) (r : Ω)
    (hz : M.probability r rho=0) : state M rho r=M.forget.apply rho := by
  simp only [state,dif_pos hz]

theorem state_supported_matrix (M : Instrument I O Ω K) (rho : Density I) (r : Ω)
    (hz : M.probability r rho≠0) :
    (state M rho r).matrix=(M.probability r rho)⁻¹ • M.branch r rho.matrix := by
  simp only [state,dif_neg hz]

/-- Actual subnormalized branch recovered at EVERY outcome, including zero
probability. No supported branch/state is guessed or discarded. -/
theorem weighted_state_matrix (M : Instrument I O Ω K) (rho : Density I) (r : Ω) :
    M.probability r rho • (state M rho r).matrix=M.branch r rho.matrix := by
  by_cases hz : M.probability r rho=0
  · rw [hz,zero_smul,M.zero_probability_branch r rho hz]
  · rw [state_supported_matrix M rho r hz,smul_smul,mul_inv_cancel₀ hz,one_smul]

theorem sequential_weighted_branch (M : Instrument I O Ω K) (N : Instrument O J Ψ L)
    (rho : Density I) (r : Ω) (s : Ψ) :
    (M.comp N).branch (r,s) rho.matrix=
      M.probability r rho • N.branch s (state M rho r).matrix := by
  rw [Instrument.comp_branch,← weighted_state_matrix M rho r]
  change krausMap (N.op s) (M.probability r rho • (state M rho r).matrix)=_
  exact krausMap_smul (N.op s) (M.probability r rho : ℂ) (state M rho r).matrix

theorem sequential_probability (M : Instrument I O Ω K) (N : Instrument O J Ψ L)
    (rho : Density I) (r : Ω) (s : Ψ) :
    (M.comp N).probability (r,s) rho=
      M.probability r rho*N.probability s (state M rho r) := by
  unfold Instrument.probability
  rw [sequential_weighted_branch,Matrix.trace_smul,Complex.smul_re]
  rfl

#print axioms trace_branch_eq
#print axioms state
#print axioms state_null
#print axioms state_supported_matrix
#print axioms weighted_state_matrix
#print axioms sequential_weighted_branch
#print axioms sequential_probability

end SixBirdsBH.Closure.BranchState
