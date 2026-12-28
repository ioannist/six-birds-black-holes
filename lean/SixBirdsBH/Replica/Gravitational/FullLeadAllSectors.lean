import SixBirdsBH.Replica.Gravitational.FullLeadCommonColumns

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.FullLead
open SixBirdsQGGR SixBirdsBH.Replica.Scrambling Filter Set
open scoped Matrix Matrix.Norms.L2Operator Topology InnerProductSpace
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1300000
variable {Λ I R E G : Type} [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    {l : Filter Λ}

open MeasureTheory FourierTransform SchwartzMap
open scoped SchwartzMap Real ComplexConjugate ContDiff

namespace Flow
variable {d : Gap} (p : Flow d E G)
variable (o : p.Sector)

theorem survives (h : p.Field) {T : ℝ} (hT : 0 ≤ T) (i : Atom) :
    Tendsto (fun r => ⟪survival (pole d i) T • p.vac i,p.exactColumn T r i⟫_ℂ)
      (𝓝[>] (0:ℝ)) (𝓝 (↑(‖survival (pole d i) T‖^2) : ℂ)) := by
  let z := survival (pole d i) T
  have he : conj z * z = (↑(‖z‖^2) : ℂ) := by
    rw [mul_comm,Complex.mul_conj,Complex.sq_norm]
  simp only [inner_smul_left]
  convert (p.diagonal h i hT).const_mul (conj z) using 2
  exact he.symm

theorem overlap (h : p.Field) {T : ℝ} (hT : 0 ≤ T) (i : Atom) :
    Tendsto (fun r => ⟪p.wanted o T r i,p.exactColumn T r i⟫_ℂ)
      (𝓝[>] (0:ℝ)) (𝓝 1) := by
  cases i with
  | none =>
    have he := p.survives h hT none
    rw [pole,(exhausted d T hT).1,Complex.ofReal_one] at he
    exact he
  | some b =>
    have he := (p.survives h hT (some b)).add (p.wave_return o h b hT (packet d T))
    rw [pole,inner_self_eq_norm_sq_to_K,RCLike.ofReal_eq_complex_ofReal,← Complex.ofReal_pow,
      ← Complex.ofReal_add,(exhausted d T hT).2,Complex.ofReal_one] at he
    simp only [wanted,inner_add_left]
    exact he

/-- This difference lives in the original interaction-picture
Hilbert space. In particular no leakage sector is projected out. -/
theorem whole (h : p.Field) {T : ℝ} (hT : 0 ≤ T) (i : Atom) :
    Tendsto (fun r => ‖p.exactColumn T r i - p.wanted o T r i‖)
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have he := (Complex.continuous_re.tendsto _).comp (p.overlap o h hT i)
  have he' : Tendsto (fun r => 2 - 2*(⟪p.wanted o T r i,p.exactColumn T r i⟫_ℂ).re)
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [Function.comp_def,Complex.one_re,mul_one,sub_self] using
      (tendsto_const_nhds (x := (2:ℝ))).sub (he.const_mul 2)
  have hh : Tendsto (fun r => ‖p.exactColumn T r i - p.wanted o T r i‖^2)
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he'
      (fun r => sq_nonneg _) (fun r => ?_)
    rw [norm_sub_rev,norm_sub_sq (𝕜 := ℂ),p.exact_norm]
    change ‖p.wanted o T r i‖^2 - 2*(⟪p.wanted o T r i,p.exactColumn T r i⟫_ℂ).re +
      (1:ℝ)^2 ≤ _
    linarith [pow_le_pow_left₀ (norm_nonneg _) (p.wanted_norm o hT r i) 2]
  simpa only [Function.comp_def,Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using
    (Real.continuous_sqrt.tendsto _).comp hh
end Flow

#print axioms Flow.survives
#print axioms Flow.overlap
#print axioms Flow.whole
end SixBirdsBH.Replica.Gravitational.FullLead
