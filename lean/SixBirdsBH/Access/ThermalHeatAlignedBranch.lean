import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import SixBirdsBH.Access.ThermalCoolingHeralded
import SixBirdsBH.Replica.SpectralDensity

/-!
# Heat-Aligned Branch: Dimension-Free One-Bit Radiation Entropy Floor and Uniform Entanglement-Breaking Channel Comparison (`prop:thermal` (ii))

This module mechanizes the finite-dimensional and operator-analytic core of `prop:thermal` (ii)
(`paper/manuscript/appendices/app_o.tex:1112-1114, 1129-1133, 1155-1157`,
`paper/manuscript/appendices/app_f.tex:497-505`):

1. **Dimension-free vacuum/nonvacuum coherence entropy lower bound**
   (`thermal_vac_coherence_purity_upper_bound`, `thermal_vac_coherence_entropy_lower_bound`,
   `thermal_vac_coherence_asymptotic_one_bit`):
   for ANY bath density `ρ : Density I` and designated vacuum index `i0 : I` with vacuum
   probability `p0 = (ρ.matrix i0 i0).re` and vacuum-nonvacuum coherence
   `η² = ∑ j ≠ i0, ‖ρ.matrix i0 j‖²`, proves:
   - `Tr(ρ²) ≤ p0² + (1 - p0)² + 2 η²` (dimension-free);
   - `vonNeumannEntropy ρ.matrix ≥ -log(p0² + (1 - p0)² + 2 η²) ≥ log 2 - 4(p0 - 1/2)² - 4 η²`;
   - along ANY sequence `(ρ_n)` with `p0_n → 1/2` and `η_n² → 0`, eventually
     `vonNeumannEntropy ρ_n ≥ log 2 - ε` for every `ε > 0` (the asymptotic one-bit lower bound,
     independent of bath Hilbert dimension).
2. **Exact measure-and-prepare (entanglement-breaking) channel comparison in arbitrary-reference
   diamond norm** (`thermal_traceNorm_kronecker_le`, `thermal_psd_offdiag_block_traceNorm_le`,
   `thermal_heat_aligned_eb_channel_distance`, `thermal_heat_aligned_eb_decoder_preserved`):
   - proves `traceNorm (A ⊗ₖ B) ≤ traceNorm A * traceNorm B` and the PSD off-diagonal block
     bound `traceNorm X_01 ≤ √(Tr(X_00) Tr(X_11)) ≤ Tr(X) / 2`;
   - for ANY qubit-to-bath linear map `Φ` with Choi blocks `Φ_ab = Φ(|a⟩⟨b|)` (`Φ_10 = Φ_01ᴴ`)
     and ANY measure-and-prepare comparison `Φ_EB(X) = X_00 σ_0 + X_11 σ_1`, proves that for EVERY
     finite external reference `R` and EVERY unit-trace PSD joint state `X : Matrix (Fin 2 × R) (Fin 2 × R) ℂ`,
     `traceNorm ((Φ ⊗ id_R)(X) - (Φ_EB ⊗ id_R)(X)) ≤ max ‖Φ_00 - σ_0‖_1 ‖Φ_11 - σ_1‖_1 + ‖Φ_01‖_1`;
   - composing with ANY CPTP radiation-only decoder `𝒟 : KrausFamily B O K` preserves both the
     trace-norm bound and the measure-and-prepare structure.
3. **Exact `≤ 1/2` Bell-overlap ceiling for arbitrary measure-and-prepare (EB) channels & uniform
   exponential clock window `0 ≤ t ≤ exp(π² μ / 4)`**
   (`thermal_eb_channel_bell_overlap_le_half`, `thermal_decoded_heat_aligned_bell_overlap_bound`,
   `thermal_exp_window_eventually_contains_poly`,
   `thermal_heat_aligned_uniform_exp_window_return`):
   - proves that EVERY measure-and-prepare channel `Ψ(X) = ∑_k Tr(E_k X) τ_k` (`E_k ≥ 0`,
     `∑ E_k = 1`, `τ_k` densities on `Fin 2`) satisfies
     `Re Tr(Π_Bell * (id_2 ⊗ Ψ)(Π_Bell)) ≤ 1/2`;
   - proves that every decoded channel `𝒟 ∘ Φ` has Bell overlap
     `≤ 1/2 + (max δ_0 δ_1 + δ_off) / 2`;
   - proves that every polynomial clock `C * μ^p` (including `μ^{22}`, `μ^{44}`) eventually lies
     inside `[0, exp(π² μ / 4)]`, and lifts any uniform source/nuclear error decay on
     `[0, exp(π² μ / 4)]` to uniform arbitrary-reference diamond-norm convergence to the
     measure-and-prepare comparison (with and without any CPTP radiation-only decoder; combining
     with `thermal_decoded_heat_aligned_bell_overlap_bound` yields the uniform `≤ 1/2 + o(1)`
     Bell-overlap ceiling whenever the comparison blocks are densities).

Scope boundary: constructing the infinite-dimensional canonical JT-bath Hamiltonian, proving
`p0(t_cand) → 1/2` and `η(t_cand) → 0` for that specific continuum Hamiltonian, and establishing
the continuum field nuclear-norm decay rate on `[0, exp(π² μ / 4)]` remain in the written analysis
of `app_f.tex` and enter here as explicit hypotheses where applicable.
-/

noncomputable section

open Complex Filter Matrix Finset Real SixBirdsBH.Replica SixBirdsBH.Replica.Scrambling
open SixBirdsBH.Replica.Gravitational SixBirdsBH.Access.ThermalCoolingHeralded SixBirdsBH.Recovery SixBirdsQGGR
open scoped BigOperators Topology Matrix Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace SixBirdsBH.Access.ThermalHeatAlignedBranch

/-! ### 1. Dimension-free vacuum/nonvacuum coherence purity and one-bit entropy lower bound -/

/-- Exact dimension-free purity upper bound around a designated vacuum basis index `i0`:
for any density `ρ : Density I`, with `p0 = (ρ.matrix i0 i0).re` and
`cohSq = ∑ j ∈ univ.erase i0, ‖ρ.matrix i0 j‖^2`, we have `0 ≤ p0 ≤ 1` and
`Tr(ρ^2).re ≤ p0^2 + (1 - p0)^2 + 2 * cohSq`. -/
theorem thermal_vac_coherence_purity_upper_bound
    {I : Type*} [Fintype I] [DecidableEq I]
    (ρ : Density I) (i0 : I) :
    let p0 : ℝ := (ρ.matrix i0 i0).re
    let cohSq : ℝ := ∑ j ∈ Finset.univ.erase i0, ‖ρ.matrix i0 j‖ ^ 2
    0 ≤ p0 ∧ p0 ≤ 1 ∧
    ((ρ.matrix * ρ.matrix).trace).re ≤ p0 ^ 2 + (1 - p0) ^ 2 + 2 * cohSq := by
  dsimp only
  set p0 : ℝ := (ρ.matrix i0 i0).re
  set cohSq : ℝ := ∑ j ∈ Finset.univ.erase i0, ‖ρ.matrix i0 j‖ ^ 2
  have hdiag_nn (i : I) : 0 ≤ (ρ.matrix i i).re :=
    (RCLike.nonneg_iff.mp (ρ.positive.diag_nonneg (i := i))).1
  have hsum_diag : ∑ i : I, (ρ.matrix i i).re = 1 := by
    have htr := congrArg Complex.re ρ.trace_one
    simpa [Matrix.trace, Matrix.diag, Complex.re_sum] using htr
  have hp0_nn : 0 ≤ p0 := hdiag_nn i0
  have hp0_le1 : p0 ≤ 1 := by
    rw [← hsum_diag]
    exact Finset.single_le_sum (fun i _ => hdiag_nn i) (Finset.mem_univ i0)
  have hsum_perp : ∑ i ∈ Finset.univ.erase i0, (ρ.matrix i i).re = 1 - p0 := by
    have hsplit := Finset.add_sum_erase Finset.univ (fun i => (ρ.matrix i i).re) (Finset.mem_univ i0)
    linarith
  -- Every 2x2 principal minor of a PSD matrix has |ρ_{ij}|^2 ≤ ρ_{ii} ρ_{jj}
  have hminor (i j : I) : ‖ρ.matrix i j‖ ^ 2 ≤ (ρ.matrix i i).re * (ρ.matrix j j).re := by
    set C : Matrix I I ℂ := CFC.sqrt ρ.matrix
    have hC_herm : C.IsHermitian :=
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ.matrix)).isHermitian
    have hCC : C * Cᴴ = ρ.matrix := by
      rw [hC_herm.eq]
      exact CFC.sqrt_mul_sqrt_self ρ.matrix (Matrix.nonneg_iff_posSemidef.mpr ρ.positive)
    have hent (a b : I) : ρ.matrix a b = ∑ k : I, C a k * star (C b k) := by
      have h := congrFun (congrFun hCC.symm a) b
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using h
    have hdiag_eq (a : I) : (ρ.matrix a a).re = ∑ k : I, ‖C a k‖ ^ 2 := by
      rw [hent a a, Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    have hcs : ‖ρ.matrix i j‖ ^ 2 ≤ (∑ k : I, ‖C i k‖ ^ 2) * (∑ k : I, ‖C j k‖ ^ 2) := by
      rw [hent i j]
      have h1 : ‖∑ k : I, C i k * star (C j k)‖ ≤ ∑ k : I, ‖C i k‖ * ‖C j k‖ := by
        calc ‖∑ k : I, C i k * star (C j k)‖
            ≤ ∑ k : I, ‖C i k * star (C j k)‖ := norm_sum_le _ _
          _ = ∑ k : I, ‖C i k‖ * ‖C j k‖ := by
              refine Finset.sum_congr rfl fun k _ => by rw [norm_mul, norm_star]
      have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k => ‖C i k‖) (fun k => ‖C j k‖)
      have h1sq : ‖∑ k : I, C i k * star (C j k)‖ ^ 2 ≤ (∑ k : I, ‖C i k‖ * ‖C j k‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
      exact h1sq.trans h2
    rwa [hdiag_eq i, hdiag_eq j]
  -- Expand Tr(ρ^2).re = ∑ i, ∑ j, ‖ρ i j‖^2
  have htr_sq : ((ρ.matrix * ρ.matrix).trace).re = ∑ i : I, ∑ j : I, ‖ρ.matrix i j‖ ^ 2 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hji : ρ.matrix j i = star (ρ.matrix i j) := by
      have h := congrFun (congrFun ρ.positive.isHermitian.eq j) i
      simpa [Matrix.conjTranspose_apply] using h.symm
    rw [hji, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hdiag_im (i : I) : (ρ.matrix i i).im = 0 :=
    (RCLike.nonneg_iff.mp (ρ.positive.diag_nonneg (i := i))).2
  have hnorm_i0 : ‖ρ.matrix i0 i0‖ ^ 2 = p0 ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hdiag_im i0, mul_zero, add_zero]
    dsimp [p0]; ring
  have hcol_eq : ∑ i ∈ Finset.univ.erase i0, ‖ρ.matrix i i0‖ ^ 2 = cohSq := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : ρ.matrix i i0 = star (ρ.matrix i0 i) := by
      have h := congrFun (congrFun ρ.positive.isHermitian.eq i) i0
      simpa [Matrix.conjTranspose_apply] using h.symm
    rw [hi, norm_star]
  have hperp_sq :
      ∑ i ∈ Finset.univ.erase i0, ∑ j ∈ Finset.univ.erase i0, ‖ρ.matrix i j‖ ^ 2 ≤
        (1 - p0) ^ 2 := by
    calc ∑ i ∈ Finset.univ.erase i0, ∑ j ∈ Finset.univ.erase i0, ‖ρ.matrix i j‖ ^ 2
        ≤ ∑ i ∈ Finset.univ.erase i0, ∑ j ∈ Finset.univ.erase i0,
            (ρ.matrix i i).re * (ρ.matrix j j).re :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hminor i j
      _ = (∑ i ∈ Finset.univ.erase i0, (ρ.matrix i i).re) *
            (∑ j ∈ Finset.univ.erase i0, (ρ.matrix j j).re) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
      _ = (1 - p0) ^ 2 := by rw [hsum_perp]; ring
  have hsplit_all :
      (∑ i : I, ∑ j : I, ‖ρ.matrix i j‖ ^ 2) =
        p0 ^ 2 + cohSq + cohSq +
        ∑ i ∈ Finset.univ.erase i0, ∑ j ∈ Finset.univ.erase i0, ‖ρ.matrix i j‖ ^ 2 := by
    rw [← Finset.add_sum_erase Finset.univ (fun i => ∑ j : I, ‖ρ.matrix i j‖ ^ 2) (Finset.mem_univ i0)]
    rw [← Finset.add_sum_erase Finset.univ (fun j => ‖ρ.matrix i0 j‖ ^ 2) (Finset.mem_univ i0)]
    have hinner : ∀ i ∈ Finset.univ.erase i0,
        (∑ j : I, ‖ρ.matrix i j‖ ^ 2) =
          ‖ρ.matrix i i0‖ ^ 2 + ∑ j ∈ Finset.univ.erase i0, ‖ρ.matrix i j‖ ^ 2 :=
      fun i _ => (Finset.add_sum_erase Finset.univ (fun j => ‖ρ.matrix i j‖ ^ 2) (Finset.mem_univ i0)).symm
    rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, hnorm_i0, hcol_eq]
    ring
  refine ⟨hp0_nn, hp0_le1, ?_⟩
  rw [htr_sq, hsplit_all]
  linarith

/-- Dimension-free von Neumann entropy lower bound from vacuum probability and vacuum-nonvacuum
coherence (`app_o.tex:1130-1132, 1155-1157`, `app_f.tex:498-500`):
for ANY density `ρ : Density I` and vacuum index `i0 : I`,
`vonNeumannEntropy ρ.matrix ≥ -log(p0^2 + (1 - p0)^2 + 2 * cohSq) ≥ log 2 - 4*(p0 - 1/2)^2 - 4*cohSq`,
with zero dependence on `Fintype.card I`. -/
theorem thermal_vac_coherence_entropy_lower_bound
    {I : Type*} [Fintype I] [DecidableEq I]
    (ρ : Density I) (i0 : I) :
    let p0 : ℝ := (ρ.matrix i0 i0).re
    let cohSq : ℝ := ∑ j ∈ Finset.univ.erase i0, ‖ρ.matrix i0 j‖ ^ 2
    (-Real.log (p0 ^ 2 + (1 - p0) ^ 2 + 2 * cohSq) ≤ vonNeumannEntropy ρ.matrix) ∧
    (Real.log 2 - 4 * (p0 - 1 / 2) ^ 2 - 4 * cohSq ≤
      -Real.log (p0 ^ 2 + (1 - p0) ^ 2 + 2 * cohSq)) := by
  dsimp only
  set p0 : ℝ := (ρ.matrix i0 i0).re
  set cohSq : ℝ := ∑ j ∈ Finset.univ.erase i0, ‖ρ.matrix i0 j‖ ^ 2
  set p := spectralDensityEigenvalues ρ
  have hp_nn (i : I) : 0 ≤ p i := ρ.positive.eigenvalues_nonneg i
  have hp_sum : ∑ i : I, p i = 1 := by
    have htr := spectral_density_power_trace ρ 1
    simpa [spectralPowerSum, ρ.trace_one] using htr
  have hpur_eq : ∑ i : I, p i ^ 2 = ((ρ.matrix * ρ.matrix).trace).re := by
    have htr := spectral_density_power_trace ρ 2
    simpa [spectralPowerSum, pow_two] using htr
  obtain ⟨_, _, hpur_le⟩ := thermal_vac_coherence_purity_upper_bound ρ i0
  have hcoh_nn : 0 ≤ cohSq := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hquad_eq : p0 ^ 2 + (1 - p0) ^ 2 + 2 * cohSq = (1 / 2) * (1 + 4 * (p0 - 1 / 2) ^ 2 + 4 * cohSq) := by
    ring
  have hquad_pos : 0 < p0 ^ 2 + (1 - p0) ^ 2 + 2 * cohSq := by
    rw [hquad_eq]; positivity
  -- Von Neumann entropy ≥ Rényi-2 entropy: -log(∑ p_i^2) ≤ -∑ p_i log p_i
  have hpur_pos : 0 < ∑ i : I, p i ^ 2 := by
    by_contra hle
    push_neg at hle
    have hzero (i : I) : p i = 0 := by
      have hsq : p i ^ 2 ≤ 0 :=
        (Finset.single_le_sum (fun j _ => sq_nonneg (p j)) (Finset.mem_univ i)).trans hle
      exact sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))
    have h0 : ∑ i : I, p i = 0 := Finset.sum_eq_zero fun i _ => hzero i
    linarith
  have hrenyi_le : -Real.log (∑ i : I, p i ^ 2) ≤ spectralOrdinaryEntropy p := by
    -- By `log(p_i / Q) ≤ p_i / Q - 1`, `∑ p_i log(p_i / Q) ≤ (∑ p_i^2) / Q - ∑ p_i = 0`.
    set Q := ∑ i : I, p i ^ 2
    have hpt (i : I) : p i * Real.log (p i) - p i * Real.log Q ≤ p i ^ 2 / Q - p i := by
      by_cases h0 : p i = 0
      · simp [h0]
      · have hpi : 0 < p i := lt_of_le_of_ne (hp_nn i) (Ne.symm h0)
        have hlog := Real.log_le_sub_one_of_pos (div_pos hpi hpur_pos)
        rw [Real.log_div hpi.ne' hpur_pos.ne'] at hlog
        have hmul := mul_le_mul_of_nonneg_left hlog hpi.le
        have hring : p i * (p i / Q - 1) = p i ^ 2 / Q - p i := by ring
        linarith
    have hsum_le := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hpt i
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hp_sum, one_mul,
      Finset.sum_sub_distrib, ← Finset.sum_div, div_self hpur_pos.ne', hp_sum, sub_self] at hsum_le
    unfold spectralOrdinaryEntropy
    rw [Finset.sum_neg_distrib]
    linarith
  have hS_eq : spectralOrdinaryEntropy p = vonNeumannEntropy ρ.matrix :=
    spectral_density_entropy ρ
  have hbound1 : -Real.log (p0 ^ 2 + (1 - p0) ^ 2 + 2 * cohSq) ≤ vonNeumannEntropy ρ.matrix := by
    rw [← hS_eq]
    have hlog_mono : Real.log (∑ i : I, p i ^ 2) ≤ Real.log (p0 ^ 2 + (1 - p0) ^ 2 + 2 * cohSq) :=
      Real.log_le_log hpur_pos (hpur_eq ▸ hpur_le)
    linarith
  have hbound2 : Real.log 2 - 4 * (p0 - 1 / 2) ^ 2 - 4 * cohSq ≤
      -Real.log (p0 ^ 2 + (1 - p0) ^ 2 + 2 * cohSq) := by
    set δ := 4 * (p0 - 1 / 2) ^ 2 + 4 * cohSq
    have hδ_nn : 0 ≤ δ := by positivity
    have h1δ_pos : 0 < 1 + δ := by linarith
    have hquad_δ : p0 ^ 2 + (1 - p0) ^ 2 + 2 * cohSq = (1 / 2) * (1 + δ) := by
      dsimp [δ]; ring
    have hlog_eq : Real.log (p0 ^ 2 + (1 - p0) ^ 2 + 2 * cohSq) = -Real.log 2 + Real.log (1 + δ) := by
      rw [hquad_δ, Real.log_mul (by norm_num) h1δ_pos.ne', one_div, Real.log_inv]
    have hlog_ub : Real.log (1 + δ) ≤ δ := by
      linarith [Real.log_le_sub_one_of_pos h1δ_pos]
    rw [hlog_eq]
    dsimp [δ] at hlog_ub ⊢
    linarith
  exact ⟨hbound1, hbound2⟩

/-- Asymptotic one-bit radiation entropy lower bound (`prop:thermal` (ii), `app_o.tex:1130-1132`):
along ANY sequence of bath densities `(ρ n)` (possibly on varying Hilbert spaces `I n`) whose
vacuum probability `p0 n → 1/2` and vacuum-nonvacuum coherence `cohSq n → 0`, for every `ε > 0`,
eventually `vonNeumannEntropy (ρ n).matrix ≥ Real.log 2 - ε` (one bit in nats). -/
theorem thermal_vac_coherence_asymptotic_one_bit
    {ι : Type*} {l : Filter ι}
    (I : ι → Type*) [∀ n, Fintype (I n)] [∀ n, DecidableEq (I n)]
    (ρ : ∀ n, Density (I n)) (i0 : ∀ n, I n)
    (hp0 : Tendsto (fun n => ((ρ n).matrix (i0 n) (i0 n)).re) l (𝓝 (1 / 2)))
    (hcoh : Tendsto (fun n => ∑ j ∈ Finset.univ.erase (i0 n), ‖(ρ n).matrix (i0 n) j‖ ^ 2) l (𝓝 0)) :
    ∀ ε > 0, ∀ᶠ n in l, Real.log 2 - ε ≤ vonNeumannEntropy (ρ n).matrix := by
  intro ε hε
  have hlim : Tendsto (fun n =>
      4 * (((ρ n).matrix (i0 n) (i0 n)).re - 1 / 2) ^ 2 +
      4 * (∑ j ∈ Finset.univ.erase (i0 n), ‖(ρ n).matrix (i0 n) j‖ ^ 2)) l (𝓝 0) := by
    have h1 : Tendsto (fun n => 4 * (((ρ n).matrix (i0 n) (i0 n)).re - 1 / 2) ^ 2) l (𝓝 0) := by
      have := ((hp0.sub_const (1 / 2 : ℝ)).pow 2).const_mul (4 : ℝ)
      simpa using this
    have h2 : Tendsto (fun n => 4 * ∑ j ∈ Finset.univ.erase (i0 n), ‖(ρ n).matrix (i0 n) j‖ ^ 2) l (𝓝 0) := by
      simpa using hcoh.const_mul (4 : ℝ)
    simpa using h1.add h2
  have hev : ∀ᶠ n in l,
      4 * (((ρ n).matrix (i0 n) (i0 n)).re - 1 / 2) ^ 2 +
      4 * (∑ j ∈ Finset.univ.erase (i0 n), ‖(ρ n).matrix (i0 n) j‖ ^ 2) < ε :=
    hlim.eventually (gt_mem_nhds hε)
  filter_upwards [hev] with n hn
  obtain ⟨h1, h2⟩ := thermal_vac_coherence_entropy_lower_bound (ρ n) (i0 n)
  linarith

/-! ### 2. Kronecker trace-norm submultiplicativity, PSD off-diagonal block bound, and EB diamond comparison -/

/-- Exact trace norm of any PSD matrix equals its real trace (no `CFC.abs` unfolding needed). -/
private theorem traceNorm_posSemidef_eq
    {I : Type*} [Fintype I] [DecidableEq I]
    (P : Matrix I I ℂ) (hP : P.PosSemidef) :
    traceNorm P = P.trace.re := by
  have hle : traceNorm P ≤ P.trace.re := by
    obtain ⟨T, hT, hT_att⟩ := traceNorm_attained P
    rw [← hT_att]
    set S : Matrix I I ℂ := CFC.sqrt P
    have hS_herm : S.IsHermitian :=
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg P)).isHermitian
    have hSS : S * Sᴴ = P := by
      rw [hS_herm.eq]; exact CFC.sqrt_mul_sqrt_self P (Matrix.nonneg_iff_posSemidef.mpr hP)
    have htr_S : P.trace.re = ∑ j : I, ∑ i : I, ‖S i j‖ ^ 2 := by
      rw [← hSS, Matrix.trace, Complex.re_sum]
      simp only [Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    have htr_T : (Matrix.trace (T * P)).re = ∑ j : I, ∑ i : I, ((T * S) i j * star (S i j)).re := by
      rw [← hSS, ← Matrix.mul_assoc, Matrix.trace, Complex.re_sum]
      simp only [Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
      rw [Finset.sum_comm]
    have hcol (j : I) : (∑ i : I, ‖(T * S) i j‖ ^ 2) ≤ ∑ i : I, ‖S i j‖ ^ 2 := by
      let v : EuclideanSpace ℂ I := WithLp.toLp 2 (fun i => S i j)
      have hmv : ‖WithLp.toLp 2 (T *ᵥ v.ofLp)‖ ≤ ‖v‖ :=
        (Matrix.l2_opNorm_mulVec T v).trans (mul_le_of_le_one_left (norm_nonneg v) hT)
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hmv 2
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at hsq
      simpa [v, Matrix.mulVec, Matrix.mul_apply, dotProduct] using hsq
    have hre_le : (Matrix.trace (T * P)).re ≤ ∑ j : I, ∑ i : I, ‖(T * S) i j‖ * ‖S i j‖ := by
      rw [htr_T]
      refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => ?_
      calc ((T * S) i j * star (S i j)).re
          ≤ ‖(T * S) i j * star (S i j)‖ := Complex.re_le_norm _
        _ = ‖(T * S) i j‖ * ‖S i j‖ := by rw [norm_mul, norm_star]
    have hcs : (∑ j : I, ∑ i : I, ‖(T * S) i j‖ * ‖S i j‖) ^ 2 ≤
        (∑ j : I, ∑ i : I, ‖(T * S) i j‖ ^ 2) * (∑ j : I, ∑ i : I, ‖S i j‖ ^ 2) := by
      have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (I × I))
        (fun q => ‖(T * S) q.2 q.1‖) (fun q => ‖S q.2 q.1‖)
      simpa only [Fintype.sum_prod_type] using h1
    have hsum_TS : (∑ j : I, ∑ i : I, ‖(T * S) i j‖ ^ 2) ≤ P.trace.re := by
      rw [htr_S]; exact Finset.sum_le_sum fun j _ => hcol j
    have htr_nn : 0 ≤ P.trace.re := (RCLike.nonneg_iff.mp hP.trace_nonneg).1
    have hsq_le : (∑ j : I, ∑ i : I, ‖(T * S) i j‖ * ‖S i j‖) ^ 2 ≤ P.trace.re ^ 2 := by
      rw [← htr_S] at hcs
      nlinarith [hcs, hsum_TS, htr_nn]
    have hnn : 0 ≤ ∑ j : I, ∑ i : I, ‖(T * S) i j‖ * ‖S i j‖ :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
    have hle2 : ∑ j : I, ∑ i : I, ‖(T * S) i j‖ * ‖S i j‖ ≤ P.trace.re := by
      nlinarith
    exact hre_le.trans hle2
  have hge : P.trace.re ≤ traceNorm P := by
    have h1 : ‖(1 : Matrix I I ℂ)‖ ≤ 1 := matrix_unitary_norm_le_one (1 : Matrix.unitaryGroup I ℂ)
    have h2 := trace_pair_le_traceNorm (1 : Matrix I I ℂ) P
    rw [Matrix.one_mul] at h2
    exact h2.trans (mul_le_of_le_one_left (traceNorm_nonneg_all P) h1)
  exact le_antisymm hle hge

/-- Exact trace-norm submultiplicativity on Kronecker products:
`traceNorm (A ⊗ₖ B) ≤ traceNorm A * traceNorm B`. -/
theorem thermal_traceNorm_kronecker_le
    {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (A : Matrix I I ℂ) (B : Matrix J J ℂ) :
    traceNorm (A ⊗ₖ B) ≤ traceNorm A * traceNorm B := by
  obtain ⟨U_A, hUA⟩ := matrix_polar_exists A
  obtain ⟨U_B, hUB⟩ := matrix_polar_exists B
  have hA_abs : (CFC.abs A).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.abs_nonneg A)
  have hB_abs : (CFC.abs B).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.abs_nonneg B)
  have hAB_eq : A ⊗ₖ B = (U_A.val ⊗ₖ U_B.val) * (CFC.abs A ⊗ₖ CFC.abs B) := by
    conv_lhs => rw [← hUA, ← hUB]
    ext ⟨i1, j1⟩ ⟨i2, j2⟩
    simp only [Matrix.kronecker_apply, Matrix.mul_apply, Fintype.sum_prod_type]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hU_norm : ‖U_A.val ⊗ₖ U_B.val‖ ≤ 1 := by
    calc ‖U_A.val ⊗ₖ U_B.val‖
        ≤ ‖U_A.val‖ * ‖U_B.val‖ := matrix_kronecker_opNorm_le U_A.val U_B.val
      _ ≤ 1 * 1 := mul_le_mul (matrix_unitary_norm_le_one U_A) (matrix_unitary_norm_le_one U_B)
          (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hP_psd : (CFC.abs A ⊗ₖ CFC.abs B).PosSemidef := by
    set SA := CFC.sqrt (CFC.abs A)
    set SB := CFC.sqrt (CFC.abs B)
    have hSA_herm : SA.IsHermitian :=
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian
    have hSB_herm : SB.IsHermitian :=
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian
    have hSA_sq : SA * SAᴴ = CFC.abs A := by
      rw [hSA_herm.eq]; exact CFC.sqrt_mul_sqrt_self _ (CFC.abs_nonneg A)
    have hSB_sq : SB * SBᴴ = CFC.abs B := by
      rw [hSB_herm.eq]; exact CFC.sqrt_mul_sqrt_self _ (CFC.abs_nonneg B)
    have hfac : CFC.abs A ⊗ₖ CFC.abs B = (SA ⊗ₖ SB) * (SA ⊗ₖ SB)ᴴ := by
      rw [Matrix.conjTranspose_kronecker]
      conv_lhs => rw [← hSA_sq, ← hSB_sq]
      ext ⟨i1, j1⟩ ⟨i2, j2⟩
      simp only [Matrix.kronecker_apply, Matrix.mul_apply, Fintype.sum_prod_type]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [hfac]
    exact Matrix.posSemidef_self_mul_conjTranspose _
  have hP_traceNorm : traceNorm (CFC.abs A ⊗ₖ CFC.abs B) = (CFC.abs A ⊗ₖ CFC.abs B).trace.re :=
    traceNorm_posSemidef_eq _ hP_psd
  have htr_re : (CFC.abs A ⊗ₖ CFC.abs B).trace.re = traceNorm A * traceNorm B := by
    rw [Matrix.trace_kronecker]
    have himA : (CFC.abs A).trace.im = 0 := (RCLike.nonneg_iff.mp hA_abs.trace_nonneg).2
    have himB : (CFC.abs B).trace.im = 0 := (RCLike.nonneg_iff.mp hB_abs.trace_nonneg).2
    rw [Complex.mul_re, himA, himB, mul_zero, sub_zero]
    rfl
  calc traceNorm (A ⊗ₖ B)
      = traceNorm ((U_A.val ⊗ₖ U_B.val) * (CFC.abs A ⊗ₖ CFC.abs B)) := by rw [hAB_eq]
    _ ≤ ‖U_A.val ⊗ₖ U_B.val‖ * traceNorm (CFC.abs A ⊗ₖ CFC.abs B) := traceNorm_mul_left _ _
    _ ≤ 1 * traceNorm (CFC.abs A ⊗ₖ CFC.abs B) :=
        mul_le_mul_of_nonneg_right hU_norm (traceNorm_nonneg_all _)
    _ = traceNorm A * traceNorm B := by rw [one_mul, hP_traceNorm, htr_re]

/-- Exact PSD off-diagonal block trace-norm Cauchy-Schwarz bound:
for any PSD matrix `X : Matrix (Fin 2 × R) (Fin 2 × R) ℂ` with `R × R` blocks
`X_ab r1 r2 = X (a, r1) (b, r2)`, we have `traceNorm X_00 = X_00.trace.re`,
`traceNorm X_11 = X_11.trace.re`, and
`traceNorm X_01 ≤ √(X_00.trace.re * X_11.trace.re) ≤ X.trace.re / 2`. -/
theorem thermal_psd_offdiag_block_traceNorm_le
    {R : Type*} [Fintype R] [DecidableEq R]
    (X : Matrix (Fin 2 × R) (Fin 2 × R) ℂ) (hX : X.PosSemidef) :
    let blk (a b : Fin 2) : Matrix R R ℂ := fun r1 r2 => X (a, r1) (b, r2)
    0 ≤ (blk 0 0).trace.re ∧ 0 ≤ (blk 1 1).trace.re ∧
    traceNorm (blk 0 0) = (blk 0 0).trace.re ∧
    traceNorm (blk 1 1) = (blk 1 1).trace.re ∧
    traceNorm (blk 0 1) ≤ Real.sqrt ((blk 0 0).trace.re * (blk 1 1).trace.re) ∧
    traceNorm (blk 0 1) ≤ X.trace.re / 2 ∧
    traceNorm (blk 1 0) ≤ X.trace.re / 2 := by
  dsimp only
  let blk (a b : Fin 2) : Matrix R R ℂ := fun r1 r2 => X (a, r1) (b, r2)
  set C : Matrix (Fin 2 × R) (Fin 2 × R) ℂ := CFC.sqrt X
  have hC_herm : C.IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg X)).isHermitian
  have hCC : C * Cᴴ = X := by
    rw [hC_herm.eq]; exact CFC.sqrt_mul_sqrt_self X (Matrix.nonneg_iff_posSemidef.mpr hX)
  let Cblk (a : Fin 2) : Matrix R (Fin 2 × R) ℂ := fun r p => C (a, r) p
  have hblk_eq (a b : Fin 2) : blk a b = Cblk a * (Cblk b)ᴴ := by
    ext r1 r2
    have h := congrFun (congrFun hCC.symm (a, r1)) (b, r2)
    simpa [blk, Cblk, Matrix.mul_apply, Matrix.conjTranspose_apply] using h
  have hblk_psd (a : Fin 2) : (blk a a).PosSemidef := by
    rw [hblk_eq a a]; exact Matrix.posSemidef_self_mul_conjTranspose _
  have hblk_tn (a : Fin 2) : traceNorm (blk a a) = (blk a a).trace.re :=
    traceNorm_posSemidef_eq (blk a a) (hblk_psd a)
  have hblk_tr_nn (a : Fin 2) : 0 ≤ (blk a a).trace.re :=
    (RCLike.nonneg_iff.mp (hblk_psd a).trace_nonneg).1
  have hblk_hs (a : Fin 2) : (blk a a).trace.re = ∑ p : Fin 2 × R, ∑ r : R, ‖Cblk a r p‖ ^ 2 := by
    rw [hblk_eq a a, Matrix.trace, Complex.re_sum]
    simp only [Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun r _ => ?_
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have htr_sum : X.trace.re = (blk 0 0).trace.re + (blk 1 1).trace.re := by
    simp only [Matrix.trace, Matrix.diag, Complex.re_sum, Fintype.sum_prod_type, Fin.sum_univ_two,
      Complex.add_re, blk]
  -- Off-diagonal bound via traceNorm_attained + columnwise operator norm + Cauchy-Schwarz
  have hoff_le : ∀ a b : Fin 2,
      traceNorm (blk a b) ≤ Real.sqrt ((blk a a).trace.re * (blk b b).trace.re) := by
    intro a b
    obtain ⟨T, hT, hT_att⟩ := traceNorm_attained (blk a b)
    rw [← hT_att, hblk_eq a b]
    have htr_expand : (Matrix.trace (T * (Cblk a * (Cblk b)ᴴ))).re =
        ∑ p : Fin 2 × R, ∑ r : R, ((T * Cblk a) r p * star (Cblk b r p)).re := by
      rw [← Matrix.mul_assoc, Matrix.trace, Complex.re_sum]
      simp only [Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
      rw [Finset.sum_comm]
    have hcol_norm (p : Fin 2 × R) :
        (∑ r : R, ‖(T * Cblk a) r p‖ ^ 2) ≤ ∑ r : R, ‖Cblk a r p‖ ^ 2 := by
      let v : EuclideanSpace ℂ R := WithLp.toLp 2 (fun r => Cblk a r p)
      have hmv1 : ‖WithLp.toLp 2 (T *ᵥ v.ofLp)‖ ≤ ‖v‖ :=
        (Matrix.l2_opNorm_mulVec T v).trans (mul_le_of_le_one_left (norm_nonneg v) hT)
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hmv1 2
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at hsq
      simpa [v, Matrix.mulVec, Matrix.mul_apply, dotProduct] using hsq
    have hsum_TC :
        (∑ p : Fin 2 × R, ∑ r : R, ‖(T * Cblk a) r p‖ ^ 2) ≤ (blk a a).trace.re := by
      rw [hblk_hs a]
      exact Finset.sum_le_sum fun p _ => hcol_norm p
    have hre_le :
        (Matrix.trace (T * (Cblk a * (Cblk b)ᴴ))).re ≤
          ∑ p : Fin 2 × R, ∑ r : R, ‖(T * Cblk a) r p‖ * ‖Cblk b r p‖ := by
      rw [htr_expand]
      refine Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun r _ => ?_
      calc ((T * Cblk a) r p * star (Cblk b r p)).re
          ≤ ‖(T * Cblk a) r p * star (Cblk b r p)‖ := Complex.re_le_norm _
        _ = ‖(T * Cblk a) r p‖ * ‖Cblk b r p‖ := by rw [norm_mul, norm_star]
    have hcs_sq :
        (∑ p : Fin 2 × R, ∑ r : R, ‖(T * Cblk a) r p‖ * ‖Cblk b r p‖) ^ 2 ≤
          (∑ p : Fin 2 × R, ∑ r : R, ‖(T * Cblk a) r p‖ ^ 2) *
          (∑ p : Fin 2 × R, ∑ r : R, ‖Cblk b r p‖ ^ 2) := by
      have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ((Fin 2 × R) × R))
        (fun q => ‖(T * Cblk a) q.2 q.1‖) (fun q => ‖Cblk b q.2 q.1‖)
      simpa only [Fintype.sum_prod_type] using h1
    have hprod_le :
        (∑ p : Fin 2 × R, ∑ r : R, ‖(T * Cblk a) r p‖ * ‖Cblk b r p‖) ^ 2 ≤
          (blk a a).trace.re * (blk b b).trace.re := by
      rw [← hblk_hs b] at hcs_sq
      exact hcs_sq.trans (mul_le_mul_of_nonneg_right hsum_TC (hblk_tr_nn b))
    have hsqrt_le :
        ∑ p : Fin 2 × R, ∑ r : R, ‖(T * Cblk a) r p‖ * ‖Cblk b r p‖ ≤
          Real.sqrt ((blk a a).trace.re * (blk b b).trace.re) := by
      have hnn : 0 ≤ ∑ p : Fin 2 × R, ∑ r : R, ‖(T * Cblk a) r p‖ * ‖Cblk b r p‖ :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
      rw [← Real.sqrt_sq hnn]
      exact Real.sqrt_le_sqrt hprod_le
    exact hre_le.trans hsqrt_le
  have hamgm : Real.sqrt ((blk 0 0).trace.re * (blk 1 1).trace.re) ≤ X.trace.re / 2 := by
    have h0 := hblk_tr_nn 0
    have h1 := hblk_tr_nn 1
    have hsq : (blk 0 0).trace.re * (blk 1 1).trace.re ≤ (X.trace.re / 2) ^ 2 := by
      rw [htr_sum]; nlinarith [sq_nonneg ((blk 0 0).trace.re - (blk 1 1).trace.re)]
    have hnn : 0 ≤ X.trace.re / 2 := by linarith
    rw [← Real.sqrt_sq hnn]
    exact Real.sqrt_le_sqrt hsq
  have h01_sqrt := hoff_le 0 1
  have h10_sqrt := hoff_le 1 0
  rw [mul_comm] at h10_sqrt
  exact ⟨hblk_tr_nn 0, hblk_tr_nn 1, hblk_tn 0, hblk_tn 1,
    h01_sqrt, h01_sqrt.trans hamgm, h10_sqrt.trans hamgm⟩

/-- Qubit-to-bath linear map defined by its four Choi blocks `Φ_ab = Φ(|a⟩⟨b|)` acting on a
joint qubit-plus-reference state `X : Matrix (Fin 2 × R) (Fin 2 × R) ℂ` via `Φ ⊗ id_R`. -/
def qubitChannelWithRef {B R : Type*} [Fintype B] [DecidableEq B] [Fintype R] [DecidableEq R]
    (Φ_blk : Fin 2 → Fin 2 → Matrix B B ℂ)
    (X : Matrix (Fin 2 × R) (Fin 2 × R) ℂ) : Matrix (B × R) (B × R) ℂ :=
  ∑ a : Fin 2, ∑ b : Fin 2, Φ_blk a b ⊗ₖ (fun r1 r2 => X (a, r1) (b, r2))

/-- Measure-and-prepare (entanglement-breaking) comparison channel `Φ_EB(X) = X_00 σ_0 + X_11 σ_1`
acting with an arbitrary finite external reference `R`. -/
def ebChannelWithRef {B R : Type*} [Fintype B] [DecidableEq B] [Fintype R] [DecidableEq R]
    (σ : Fin 2 → Matrix B B ℂ)
    (X : Matrix (Fin 2 × R) (Fin 2 × R) ℂ) : Matrix (B × R) (B × R) ℂ :=
  ∑ a : Fin 2, σ a ⊗ₖ (fun r1 r2 => X (a, r1) (a, r2))

/-- Arbitrary-reference diamond-norm comparison between a heat-aligned qubit-to-bath channel `Φ`
and the explicit measure-and-prepare (entanglement-breaking) channel `Φ_EB`
(`prop:thermal` (ii), `app_o.tex:1132-1133`, `app_f.tex:500-505`):
for EVERY finite external reference `R` and EVERY unit-trace PSD joint input
`X : Matrix (Fin 2 × R) (Fin 2 × R) ℂ`, if `traceNorm (Φ_00 - σ_0) ≤ δ_0`,
`traceNorm (Φ_11 - σ_1) ≤ δ_1`, `traceNorm Φ_01 ≤ δ_off`, and `Φ_10 = Φ_01ᴴ`, then
`traceNorm ((Φ ⊗ id_R)(X) - (Φ_EB ⊗ id_R)(X)) ≤ max δ_0 δ_1 + δ_off`
(half-trace distance `≤ (max δ_0 δ_1 + δ_off) / 2`). -/
theorem thermal_heat_aligned_eb_channel_distance
    {B R : Type*} [Fintype B] [DecidableEq B] [Fintype R] [DecidableEq R]
    (Φ_blk : Fin 2 → Fin 2 → Matrix B B ℂ) (σ : Fin 2 → Matrix B B ℂ)
    (hconj : Φ_blk 1 0 = (Φ_blk 0 1)ᴴ)
    (δ_0 δ_1 δ_off : ℝ)
    (h0 : traceNorm (Φ_blk 0 0 - σ 0) ≤ δ_0)
    (h1 : traceNorm (Φ_blk 1 1 - σ 1) ≤ δ_1)
    (hoff : traceNorm (Φ_blk 0 1) ≤ δ_off)
    (X : Matrix (Fin 2 × R) (Fin 2 × R) ℂ) (hX : X.PosSemidef) (hXtr : X.trace = 1) :
    traceNorm (qubitChannelWithRef Φ_blk X - ebChannelWithRef σ X) ≤
      max δ_0 δ_1 + δ_off := by
  let blk (a b : Fin 2) : Matrix R R ℂ := fun r1 r2 => X (a, r1) (b, r2)
  have hdiff : qubitChannelWithRef Φ_blk X - ebChannelWithRef σ X =
      ((Φ_blk 0 0 - σ 0) ⊗ₖ blk 0 0 + (Φ_blk 1 1 - σ 1) ⊗ₖ blk 1 1) +
      (Φ_blk 0 1 ⊗ₖ blk 0 1 + Φ_blk 1 0 ⊗ₖ blk 1 0) := by
    ext ⟨b1, r1⟩ ⟨b2, r2⟩
    simp only [qubitChannelWithRef, ebChannelWithRef, Fin.sum_univ_two, Matrix.sub_apply,
      Matrix.add_apply, Matrix.kronecker_apply, blk]
    ring
  obtain ⟨hp0_nn, hp1_nn, htn00, htn11, _, htn01, htn10⟩ :=
    thermal_psd_offdiag_block_traceNorm_le X hX
  have hXtr_re : X.trace.re = 1 := by rw [hXtr, Complex.one_re]
  have hp_sum : (blk 0 0).trace.re + (blk 1 1).trace.re = 1 := by
    have h : X.trace.re = (blk 0 0).trace.re + (blk 1 1).trace.re := by
      simp only [Matrix.trace, Matrix.diag, Complex.re_sum, Fintype.sum_prod_type, Fin.sum_univ_two,
        Complex.add_re, blk]
    linarith
  have htn10_Φ : traceNorm (Φ_blk 1 0) = traceNorm (Φ_blk 0 1) := by
    rw [hconj]
    have hle1 : traceNorm (Φ_blk 0 1)ᴴ ≤ traceNorm (Φ_blk 0 1) := by
      obtain ⟨T, hT, hT_att⟩ := traceNorm_attained (Φ_blk 0 1)ᴴ
      rw [← hT_att]
      have hre : (Matrix.trace (T * (Φ_blk 0 1)ᴴ)).re = (Matrix.trace (Tᴴ * Φ_blk 0 1)).re := by
        have hstar : star (Matrix.trace (T * (Φ_blk 0 1)ᴴ)) = Matrix.trace (Tᴴ * Φ_blk 0 1) := by
          rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
            Matrix.trace_mul_comm]
        have hre2 := congrArg Complex.re hstar
        simpa [Complex.star_def] using hre2
      rw [hre]
      have hTh : ‖Tᴴ‖ ≤ 1 := by rwa [Matrix.l2_opNorm_conjTranspose]
      exact (trace_pair_le_traceNorm Tᴴ (Φ_blk 0 1)).trans
        (mul_le_of_le_one_left (traceNorm_nonneg_all _) hTh)
    have hle2 : traceNorm (Φ_blk 0 1) ≤ traceNorm (Φ_blk 0 1)ᴴ := by
      obtain ⟨T, hT, hT_att⟩ := traceNorm_attained (Φ_blk 0 1)
      rw [← hT_att]
      have hre : (Matrix.trace (T * Φ_blk 0 1)).re = (Matrix.trace (Tᴴ * (Φ_blk 0 1)ᴴ)).re := by
        have hstar : star (Matrix.trace (T * Φ_blk 0 1)) = Matrix.trace (Tᴴ * (Φ_blk 0 1)ᴴ) := by
          rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.trace_mul_comm]
        have hre2 := congrArg Complex.re hstar
        simpa [Complex.star_def] using hre2
      rw [hre]
      have hTh : ‖Tᴴ‖ ≤ 1 := by rwa [Matrix.l2_opNorm_conjTranspose]
      exact (trace_pair_le_traceNorm Tᴴ (Φ_blk 0 1)ᴴ).trans
        (mul_le_of_le_one_left (traceNorm_nonneg_all _) hTh)
    exact le_antisymm hle1 hle2
  have htn_t1 : traceNorm ((Φ_blk 0 0 - σ 0) ⊗ₖ blk 0 0) ≤ max δ_0 δ_1 * (blk 0 0).trace.re := by
    calc traceNorm ((Φ_blk 0 0 - σ 0) ⊗ₖ blk 0 0)
        ≤ traceNorm (Φ_blk 0 0 - σ 0) * traceNorm (blk 0 0) := thermal_traceNorm_kronecker_le _ _
      _ = traceNorm (Φ_blk 0 0 - σ 0) * (blk 0 0).trace.re := by rw [htn00]
      _ ≤ max δ_0 δ_1 * (blk 0 0).trace.re :=
          mul_le_mul_of_nonneg_right (h0.trans (le_max_left _ _)) hp0_nn
  have htn_t2 : traceNorm ((Φ_blk 1 1 - σ 1) ⊗ₖ blk 1 1) ≤ max δ_0 δ_1 * (blk 1 1).trace.re := by
    calc traceNorm ((Φ_blk 1 1 - σ 1) ⊗ₖ blk 1 1)
        ≤ traceNorm (Φ_blk 1 1 - σ 1) * traceNorm (blk 1 1) := thermal_traceNorm_kronecker_le _ _
      _ = traceNorm (Φ_blk 1 1 - σ 1) * (blk 1 1).trace.re := by rw [htn11]
      _ ≤ max δ_0 δ_1 * (blk 1 1).trace.re :=
          mul_le_mul_of_nonneg_right (h1.trans (le_max_right _ _)) hp1_nn
  have htn_t3 : traceNorm (Φ_blk 0 1 ⊗ₖ blk 0 1) ≤ δ_off * (1 / 2) := by
    have hoff_nn : 0 ≤ δ_off := (traceNorm_nonneg_all _).trans hoff
    calc traceNorm (Φ_blk 0 1 ⊗ₖ blk 0 1)
        ≤ traceNorm (Φ_blk 0 1) * traceNorm (blk 0 1) := thermal_traceNorm_kronecker_le _ _
      _ ≤ δ_off * (1 / 2) := mul_le_mul hoff (by linarith) (traceNorm_nonneg_all _) hoff_nn
  have htn_t4 : traceNorm (Φ_blk 1 0 ⊗ₖ blk 1 0) ≤ δ_off * (1 / 2) := by
    have hoff_nn : 0 ≤ δ_off := (traceNorm_nonneg_all _).trans hoff
    calc traceNorm (Φ_blk 1 0 ⊗ₖ blk 1 0)
        ≤ traceNorm (Φ_blk 1 0) * traceNorm (blk 1 0) := thermal_traceNorm_kronecker_le _ _
      _ = traceNorm (Φ_blk 0 1) * traceNorm (blk 1 0) := by rw [htn10_Φ]
      _ ≤ δ_off * (1 / 2) := mul_le_mul hoff (by linarith) (traceNorm_nonneg_all _) hoff_nn
  rw [hdiff]
  calc traceNorm (((Φ_blk 0 0 - σ 0) ⊗ₖ blk 0 0 + (Φ_blk 1 1 - σ 1) ⊗ₖ blk 1 1) +
          (Φ_blk 0 1 ⊗ₖ blk 0 1 + Φ_blk 1 0 ⊗ₖ blk 1 0))
      ≤ traceNorm ((Φ_blk 0 0 - σ 0) ⊗ₖ blk 0 0 + (Φ_blk 1 1 - σ 1) ⊗ₖ blk 1 1) +
        traceNorm (Φ_blk 0 1 ⊗ₖ blk 0 1 + Φ_blk 1 0 ⊗ₖ blk 1 0) := traceNorm_add_le _ _
    _ ≤ (traceNorm ((Φ_blk 0 0 - σ 0) ⊗ₖ blk 0 0) + traceNorm ((Φ_blk 1 1 - σ 1) ⊗ₖ blk 1 1)) +
        (traceNorm (Φ_blk 0 1 ⊗ₖ blk 0 1) + traceNorm (Φ_blk 1 0 ⊗ₖ blk 1 0)) :=
        add_le_add (traceNorm_add_le _ _) (traceNorm_add_le _ _)
    _ ≤ (max δ_0 δ_1 * (blk 0 0).trace.re + max δ_0 δ_1 * (blk 1 1).trace.re) +
        (δ_off * (1 / 2) + δ_off * (1 / 2)) :=
        add_le_add (add_le_add htn_t1 htn_t2) (add_le_add htn_t3 htn_t4)
    _ = max δ_0 δ_1 + δ_off := by
        have hsum_m : max δ_0 δ_1 * (blk 0 0).trace.re + max δ_0 δ_1 * (blk 1 1).trace.re =
            max δ_0 δ_1 * ((blk 0 0).trace.re + (blk 1 1).trace.re) := by ring
        rw [hsum_m, hp_sum]; ring

/-- Composing with ANY CPTP radiation-only decoder `𝒟 : KrausFamily B O K` preserves both the
arbitrary-reference trace-norm comparison AND the measure-and-prepare structure
(`app_f.tex:504-505`). -/
theorem thermal_heat_aligned_eb_decoder_preserved
    {B O R K : Type*} [Fintype B] [DecidableEq B] [Fintype O] [DecidableEq O]
    [Fintype R] [DecidableEq R] [Fintype K] [DecidableEq K]
    (𝒟 : KrausFamily B O K)
    (Φ_blk : Fin 2 → Fin 2 → Matrix B B ℂ) (σ : Fin 2 → Matrix B B ℂ)
    (hconj : Φ_blk 1 0 = (Φ_blk 0 1)ᴴ)
    (δ_0 δ_1 δ_off : ℝ)
    (h0 : traceNorm (Φ_blk 0 0 - σ 0) ≤ δ_0)
    (h1 : traceNorm (Φ_blk 1 1 - σ 1) ≤ δ_1)
    (hoff : traceNorm (Φ_blk 0 1) ≤ δ_off)
    (X : Matrix (Fin 2 × R) (Fin 2 × R) ℂ) (hX : X.PosSemidef) (hXtr : X.trace = 1) :
    let D_op : K → Matrix (O × R) (B × R) ℂ := fun k => 𝒟.op k ⊗ₖ (1 : Matrix R R ℂ)
    krausMap D_op (ebChannelWithRef σ X) = ebChannelWithRef (fun a => krausMap 𝒟.op (σ a)) X ∧
    traceNorm (krausMap D_op (qubitChannelWithRef Φ_blk X) -
      ebChannelWithRef (fun a => krausMap 𝒟.op (σ a)) X) ≤ max δ_0 δ_1 + δ_off := by
  dsimp only
  let D_op : K → Matrix (O × R) (B × R) ℂ := fun k => 𝒟.op k ⊗ₖ (1 : Matrix R R ℂ)
  have hkr_mul : ∀ (M : Matrix O B ℂ) (S : Matrix B B ℂ) (N : Matrix R R ℂ),
      (M ⊗ₖ (1 : Matrix R R ℂ)) * (S ⊗ₖ N) * (M ⊗ₖ (1 : Matrix R R ℂ))ᴴ =
      (M * S * Mᴴ) ⊗ₖ N := by
    intro M S N
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
    ext ⟨o1, r1⟩ ⟨o2, r2⟩
    simp only [Matrix.mul_apply, Matrix.kronecker_apply, Matrix.one_apply, Fintype.sum_prod_type]
    have hinner : ∀ x : B, ∀ y : R,
        (∑ b : B, ∑ r : R,
          (if r1 = r then M o1 b * 1 else 0) * (S b x * N r y)) =
        (∑ b : B, M o1 b * S b x) * N r1 y := by
      intro x y
      rw [Finset.sum_comm]
      rw [Finset.sum_eq_single r1]
      · simp only [↓reduceIte, mul_one, Finset.sum_mul]
        refine Finset.sum_congr rfl fun b _ => by ring
      · intro r _ hr; simp [Ne.symm hr]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hlhs :
        (∑ x : B, ∑ y : R,
          (∑ b : B, ∑ r : R, M o1 b * (if r1 = r then 1 else 0) * (S b x * N r y)) *
            (Mᴴ x o2 * (if y = r2 then 1 else 0))) =
        (∑ x : B, (∑ b : B, M o1 b * S b x) * Mᴴ x o2) * N r1 r2 := by
      have hstep1 : ∀ x : B, ∀ y : R,
          (∑ b : B, ∑ r : R, M o1 b * (if r1 = r then 1 else 0) * (S b x * N r y)) =
          (∑ b : B, M o1 b * S b x) * N r1 y := by
        intro x y
        simpa [mul_ite] using hinner x y
      simp_rw [hstep1]
      rw [Finset.sum_comm]
      rw [Finset.sum_eq_single r2]
      · simp only [↓reduceIte, mul_one]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => by ring
      · intro y _ hy; simp [hy]
      · intro h; exact absurd (Finset.mem_univ _) h
    simpa [mul_ite] using hlhs
  have heb_eq : krausMap D_op (ebChannelWithRef σ X) =
      ebChannelWithRef (fun a => krausMap 𝒟.op (σ a)) X := by
    unfold krausMap ebChannelWithRef
    have hlin : ∀ k : K,
        D_op k * (∑ a : Fin 2, σ a ⊗ₖ fun r1 r2 => X (a, r1) (a, r2)) * (D_op k)ᴴ =
        ∑ a : Fin 2, (𝒟.op k * σ a * (𝒟.op k)ᴴ) ⊗ₖ (fun r1 r2 => X (a, r1) (a, r2)) := by
      intro k
      rw [Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun a _ => hkr_mul (𝒟.op k) (σ a) _
    simp_rw [hlin]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    ext ⟨o1, r1⟩ ⟨o2, r2⟩
    simp [Matrix.sum_apply, Finset.sum_mul]
  have hgram : ∑ k : K, (D_op k)ᴴ * D_op k ≤ (1 : ℝ) • (1 : Matrix (B × R) (B × R) ℂ) := by
    have heq : ∑ k : K, (D_op k)ᴴ * D_op k = 1 := by
      have h1 : ∀ k : K, (D_op k)ᴴ * D_op k = ((𝒟.op k)ᴴ * 𝒟.op k) ⊗ₖ (1 : Matrix R R ℂ) := by
        intro k
        dsimp [D_op]
        rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
        ext ⟨b1, r1⟩ ⟨b2, r2⟩
        simp only [Matrix.mul_apply, Matrix.kronecker_apply, Matrix.one_apply, Fintype.sum_prod_type]
        rw [Finset.sum_comm]
        rw [Finset.sum_eq_single r1]
        · by_cases hr : r1 = r2
          · subst hr; simp
          · simp [hr]
        · intro r _ hr; simp [Ne.symm hr]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [h1]
      ext ⟨b1, r1⟩ ⟨b2, r2⟩
      simp only [Matrix.sum_apply, Matrix.kronecker_apply, Matrix.one_apply, Prod.ext_iff]
      rw [← Finset.sum_mul]
      have hcomp := congrFun (congrFun 𝒟.complete b1) b2
      simp only [Matrix.sum_apply, Matrix.one_apply] at hcomp
      rw [hcomp]
      by_cases hb : b1 = b2 <;> by_cases hr : r1 = r2 <;> simp [hb, hr]
    rw [heq, one_smul]
  have hsub : krausMap D_op (qubitChannelWithRef Φ_blk X) - krausMap D_op (ebChannelWithRef σ X) =
      krausMap D_op (qubitChannelWithRef Φ_blk X - ebChannelWithRef σ X) := by
    unfold krausMap
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => by
      rw [Matrix.mul_sub, Matrix.sub_mul]
  refine ⟨heb_eq, ?_⟩
  rw [← heb_eq, hsub]
  have hcontr := bohr_rectangular_kraus_trace_norm_bound D_op zero_le_one hgram
    (qubitChannelWithRef Φ_blk X - ebChannelWithRef σ X)
  rw [one_mul] at hcontr
  exact hcontr.trans (thermal_heat_aligned_eb_channel_distance Φ_blk σ hconj δ_0 δ_1 δ_off h0 h1 hoff X hX hXtr)

/-! ### 3. Exact `≤ 1/2` Bell-overlap ceiling for arbitrary EB channels & uniform exponential clock window -/

/-- Exact `≤ 1/2` Bell-overlap ceiling for EVERY measure-and-prepare (entanglement-breaking)
channel `Ψ(X) = ∑_k Tr(E_k X) τ_k` (`E_k ≥ 0`, `∑_k E_k = 1`, `τ_k` densities on `Fin 2`):
applying `Ψ ⊗ id_2` to the maximally entangled Bell state `|Φ⁺⟩⟨Φ⁺|` yields Bell overlap
`Re Tr(Π_Bell * (Ψ ⊗ id_2)(Π_Bell)) ≤ 1/2`. -/
theorem thermal_eb_channel_bell_overlap_le_half
    {K : Type*} [Fintype K]
    (E : K → Matrix (Fin 2) (Fin 2) ℂ) (τ : K → Density (Fin 2))
    (hE_psd : ∀ k, (E k).PosSemidef) (hE_sum : ∑ k : K, E k = 1) :
    let out_bell : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
      ∑ k : K, ((1 / 2 : ℂ) • (τ k).matrix) ⊗ₖ (E k)ᵀ
    (Matrix.trace (thermalBellProjector * out_bell)).re ≤ 1 / 2 := by
  dsimp only
  set out_bell : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
    ∑ k : K, ((1 / 2 : ℂ) • (τ k).matrix) ⊗ₖ (E k)ᵀ
  have hterm (k : K) :
      (Matrix.trace (thermalBellProjector * (((1 / 2 : ℂ) • (τ k).matrix) ⊗ₖ (E k)ᵀ))).re =
        (1 / 4 : ℝ) * (Matrix.trace ((τ k).matrix * E k)).re := by
    have htrC :
        Matrix.trace (thermalBellProjector * (((1 / 2 : ℂ) • (τ k).matrix) ⊗ₖ (E k)ᵀ)) =
        (1 / 4 : ℂ) * Matrix.trace ((τ k).matrix * E k) := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, thermalBellProjector, Matrix.of_apply,
        Matrix.kronecker_apply, Matrix.smul_apply, Matrix.transpose_apply, smul_eq_mul,
        Fintype.sum_prod_type, Fin.sum_univ_two]
      norm_num; ring
    rw [htrC, Complex.mul_re]
    norm_num
  have htr_le (k : K) : (Matrix.trace ((τ k).matrix * E k)).re ≤ (E k).trace.re := by
    have hI_sub : ((1 : Matrix (Fin 2) (Fin 2) ℂ) - (τ k).matrix).PosSemidef := by
      have hspec := (τ k).positive.isHermitian.spectral_theorem
      let U := (τ k).positive.isHermitian.eigenvectorUnitary
      let d : Fin 2 → ℝ := (τ k).positive.isHermitian.eigenvalues
      have hd_nn (i : Fin 2) : 0 ≤ d i := (τ k).positive.eigenvalues_nonneg i
      have hd_sum : ∑ i : Fin 2, d i = 1 := by
        have h := congrArg Complex.re ((τ k).positive.isHermitian.trace_eq_sum_eigenvalues.symm.trans (τ k).trace_one)
        simpa [d, Complex.re_sum] using h
      have hd_le1 (i : Fin 2) : d i ≤ 1 := by
        rw [← hd_sum]; exact Finset.single_le_sum (fun j _ => hd_nn j) (Finset.mem_univ i)
      have hdiag_psd : (Matrix.diagonal (fun i : Fin 2 => ((1 - d i : ℝ) : ℂ))).PosSemidef := by
        rw [Matrix.posSemidef_diagonal_iff]
        intro i
        exact RCLike.nonneg_iff.mpr ⟨by simp only [RCLike.re_to_complex, Complex.ofReal_re]; linarith [hd_le1 i], rfl⟩
      have hconj : (1 : Matrix (Fin 2) (Fin 2) ℂ) - (τ k).matrix =
          U.val * Matrix.diagonal (fun i : Fin 2 => ((1 - d i : ℝ) : ℂ)) * U.valᴴ := by
        have hU1 : (1 : Matrix (Fin 2) (Fin 2) ℂ) = U.val * 1 * U.valᴴ := by
          rw [Matrix.mul_one]; exact (Unitary.coe_mul_star_self U).symm
        conv_lhs => rw [hU1, hspec]
        rw [Unitary.conjStarAlgAut_apply]
        change U.val * 1 * U.valᴴ - U.val * Matrix.diagonal (RCLike.ofReal ∘ d) * U.valᴴ = _
        rw [← Matrix.sub_mul, ← Matrix.mul_sub]
        congr 1; congr 1
        ext i j
        by_cases h : i = j <;> simp [h, d]
      rw [hconj]
      simpa [Matrix.conjTranspose_conjTranspose] using
        hdiag_psd.conjTranspose_mul_mul_same U.valᴴ
    set Rk := CFC.sqrt (E k)
    have hRk_herm : Rk.IsHermitian :=
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian
    have hRk_sq : Rk * Rkᴴ = E k := by
      rw [hRk_herm.eq]; exact CFC.sqrt_mul_sqrt_self _ (Matrix.nonneg_iff_posSemidef.mpr (hE_psd k))
    have hdiff_nn : 0 ≤ (Matrix.trace (((1 : Matrix (Fin 2) (Fin 2) ℂ) - (τ k).matrix) * E k)).re := by
      have htr : Matrix.trace (((1 : Matrix (Fin 2) (Fin 2) ℂ) - (τ k).matrix) * E k) =
          Matrix.trace (Rkᴴ * ((1 : Matrix (Fin 2) (Fin 2) ℂ) - (τ k).matrix) * Rk) := by
        rw [← hRk_sq, ← Matrix.mul_assoc, Matrix.trace_mul_comm _ Rkᴴ, Matrix.mul_assoc]
      rw [htr, Matrix.trace, Complex.re_sum]
      refine Finset.sum_nonneg fun i _ => ?_
      exact (RCLike.nonneg_iff.mp ((hI_sub.conjTranspose_mul_mul_same Rk).diag_nonneg (i := i))).1
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Complex.sub_re] at hdiff_nn
    linarith
  have htr_sum : (Matrix.trace (thermalBellProjector * out_bell)).re =
      ∑ k : K, (1 / 4 : ℝ) * (Matrix.trace ((τ k).matrix * E k)).re := by
    dsimp [out_bell]
    rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
    exact Finset.sum_congr rfl fun k _ => hterm k
  rw [htr_sum]
  calc ∑ k : K, (1 / 4 : ℝ) * (Matrix.trace ((τ k).matrix * E k)).re
      ≤ ∑ k : K, (1 / 4 : ℝ) * (E k).trace.re :=
        Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (htr_le k) (by norm_num)
    _ = (1 / 4 : ℝ) * (∑ k : K, (E k).trace.re) := (Finset.mul_sum _ _ _).symm
    _ = (1 / 4 : ℝ) * ((∑ k : K, E k).trace).re := by rw [Matrix.trace_sum, Complex.re_sum]
    _ = 1 / 2 := by
        rw [hE_sum]
        simp only [Matrix.trace, Matrix.diag, Matrix.one_apply_eq, Fin.sum_univ_two,
          Complex.add_re, Complex.one_re]
        norm_num

/-- Bell-overlap ceiling for ANY CPTP radiation-only decoder `𝒟` composed with a heat-aligned
channel `Φ` close to the measure-and-prepare comparison `Φ_EB`:
`Re Tr(Π_Bell * ((𝒟 ∘ Φ) ⊗ id_2)(Π_Bell)) ≤ 1/2 + (max δ_0 δ_1 + δ_off) / 2`. -/
theorem thermal_decoded_heat_aligned_bell_overlap_bound
    {B K : Type*} [Fintype B] [DecidableEq B] [Fintype K] [DecidableEq K]
    (𝒟 : KrausFamily B (Fin 2) K)
    (Φ_blk : Fin 2 → Fin 2 → Matrix B B ℂ) (σ : Fin 2 → Density B)
    (hconj : Φ_blk 1 0 = (Φ_blk 0 1)ᴴ)
    (htr0 : (Φ_blk 0 0).trace = 1) (htr1 : (Φ_blk 1 1).trace = 1)
    (δ_0 δ_1 δ_off : ℝ)
    (h0 : traceNorm (Φ_blk 0 0 - (σ 0).matrix) ≤ δ_0)
    (h1 : traceNorm (Φ_blk 1 1 - (σ 1).matrix) ≤ δ_1)
    (hoff : traceNorm (Φ_blk 0 1) ≤ δ_off) :
    let D_op : K → Matrix (Fin 2 × Fin 2) (B × Fin 2) ℂ := fun k => 𝒟.op k ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)
    (Matrix.trace (thermalBellProjector * krausMap D_op (qubitChannelWithRef Φ_blk thermalBellProjector))).re ≤
      1 / 2 + (max δ_0 δ_1 + δ_off) / 2 := by
  dsimp only
  let D_op : K → Matrix (Fin 2 × Fin 2) (B × Fin 2) ℂ := fun k => 𝒟.op k ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)
  -- thermalBellProjector is PSD with trace 1
  have hBell_psd : thermalBellProjector.PosSemidef := by
    let v : Fin 2 × Fin 2 → ℂ := fun p => if p.1 = p.2 then ((1 / Real.sqrt 2 : ℝ) : ℂ) else 0
    have hfac : thermalBellProjector = Matrix.vecMulVec v (star v) := by
      ext p q
      simp only [thermalBellProjector, Matrix.of_apply, Matrix.vecMulVec_apply, Pi.star_apply, v]
      by_cases hp : p.1 = p.2 <;> by_cases hq : q.1 = q.2 <;> simp [hp, hq]
      rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv,
        Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    rw [hfac]
    exact Matrix.posSemidef_vecMulVec_self_star v
  have hBell_tr : thermalBellProjector.trace = 1 := by
    simp only [Matrix.trace, Matrix.diag, thermalBellProjector, Matrix.of_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two]
    norm_num
  obtain ⟨heb_eq, htn⟩ := thermal_heat_aligned_eb_decoder_preserved 𝒟 Φ_blk (fun a => (σ a).matrix)
    hconj δ_0 δ_1 δ_off h0 h1 hoff thermalBellProjector hBell_psd hBell_tr
  -- Decoded σ a is a Density (Fin 2)
  have hτ_dens (a : Fin 2) : (krausMap 𝒟.op (σ a).matrix).PosSemidef ∧
      (krausMap 𝒟.op (σ a).matrix).trace = 1 := by
    constructor
    · unfold krausMap
      refine Finset.sum_induction (fun k : K => 𝒟.op k * (σ a).matrix * (𝒟.op k)ᴴ)
        (fun M : Matrix (Fin 2) (Fin 2) ℂ => M.PosSemidef)
        (fun _ _ ha hb => ha.add hb) Matrix.PosSemidef.zero fun k _ => ?_
      simpa [Matrix.conjTranspose_conjTranspose] using
        (σ a).positive.conjTranspose_mul_mul_same (𝒟.op k)ᴴ
    · unfold krausMap
      rw [Matrix.trace_sum]
      have hc (k : K) : (𝒟.op k * (σ a).matrix * (𝒟.op k)ᴴ).trace =
          ((𝒟.op k)ᴴ * 𝒟.op k * (σ a).matrix).trace := by rw [Matrix.trace_mul_cycle]
      simp_rw [hc, ← Matrix.trace_sum, ← Finset.sum_mul, 𝒟.complete, Matrix.one_mul, (σ a).trace_one]
  let τ : Fin 2 → Density (Fin 2) := fun a =>
    { matrix := krausMap 𝒟.op (σ a).matrix
      positive := (hτ_dens a).1
      trace_one := (hτ_dens a).2 }
  let E : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := fun a =>
    Matrix.of fun i j => if i = a ∧ j = a then 1 else 0
  have hE_psd (a : Fin 2) : (E a).PosSemidef := by
    have hdiag : E a = Matrix.diagonal (fun i : Fin 2 => if i = a then (1 : ℂ) else 0) := by
      ext i j; fin_cases a <;> fin_cases i <;> fin_cases j <;> simp [E]
    rw [hdiag, Matrix.posSemidef_diagonal_iff]
    intro i; split_ifs <;> simp
  have hE_sum : ∑ a : Fin 2, E a = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [E, Fin.sum_univ_two]
  have heb_bell_eq : ebChannelWithRef (fun a => krausMap 𝒟.op (σ a).matrix) thermalBellProjector =
      ∑ a : Fin 2, ((1 / 2 : ℂ) • (τ a).matrix) ⊗ₖ (E a)ᵀ := by
    ext ⟨o1, r1⟩ ⟨o2, r2⟩
    simp only [ebChannelWithRef, Matrix.sum_apply, Matrix.kronecker_apply, Matrix.smul_apply,
      Matrix.transpose_apply, thermalBellProjector, Matrix.of_apply, smul_eq_mul, E, τ]
    refine Finset.sum_congr rfl fun a _ => ?_
    fin_cases a <;> fin_cases r1 <;> fin_cases r2 <;> simp <;> ring
  have hEB_half :
      (Matrix.trace (thermalBellProjector *
        ebChannelWithRef (fun a => krausMap 𝒟.op (σ a).matrix) thermalBellProjector)).re ≤ 1 / 2 := by
    rw [heb_bell_eq]
    exact thermal_eb_channel_bell_overlap_le_half E τ hE_psd hE_sum
  -- Trace difference bound via (Π_Bell - (1/2) I) having operator norm ≤ 1/2 (since Π_Bell^2 = Π_Bell)
  set Δ := krausMap D_op (qubitChannelWithRef Φ_blk thermalBellProjector) -
    ebChannelWithRef (fun a => krausMap 𝒟.op (σ a).matrix) thermalBellProjector
  have hD_comp : ∑ k : K, (D_op k)ᴴ * D_op k = 1 := by
    have h1 : ∀ k : K, (D_op k)ᴴ * D_op k = ((𝒟.op k)ᴴ * 𝒟.op k) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      intro k
      dsimp [D_op]
      rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
      ext ⟨b1, r1⟩ ⟨b2, r2⟩
      simp only [Matrix.mul_apply, Matrix.kronecker_apply, Matrix.one_apply, Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      rw [Finset.sum_eq_single r1]
      · by_cases hr : r1 = r2
        · subst hr; simp
        · simp [hr]
      · intro r _ hr; simp [Ne.symm hr]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [h1]
    ext ⟨b1, r1⟩ ⟨b2, r2⟩
    simp only [Matrix.sum_apply, Matrix.kronecker_apply, Matrix.one_apply, Prod.ext_iff]
    rw [← Finset.sum_mul]
    have hcomp := congrFun (congrFun 𝒟.complete b1) b2
    simp only [Matrix.sum_apply, Matrix.one_apply] at hcomp
    rw [hcomp]
    by_cases hb : b1 = b2 <;> by_cases hr : r1 = r2 <;> simp [hb, hr]
  have htr_D (M : Matrix (B × Fin 2) (B × Fin 2) ℂ) : (krausMap D_op M).trace = M.trace := by
    unfold krausMap
    rw [Matrix.trace_sum]
    have hc (k : K) : (D_op k * M * (D_op k)ᴴ).trace = ((D_op k)ᴴ * D_op k * M).trace := by
      rw [Matrix.trace_mul_cycle]
    simp_rw [hc, ← Matrix.trace_sum, ← Finset.sum_mul, hD_comp, Matrix.one_mul]
  have hΔ_tr : Δ.trace = 0 := by
    dsimp [Δ]
    rw [← heb_eq, Matrix.trace_sub, htr_D, htr_D]
    have htr_Φ : (qubitChannelWithRef Φ_blk thermalBellProjector).trace = 1 := by
      unfold qubitChannelWithRef
      rw [Matrix.trace_sum]
      simp_rw [Matrix.trace_sum, Matrix.trace_kronecker]
      have h00 : Matrix.trace (fun r1 r2 : Fin 2 => thermalBellProjector (0, r1) (0, r2)) = 1 / 2 := by
        simp [Matrix.trace, Matrix.diag, thermalBellProjector]
      have h11 : Matrix.trace (fun r1 r2 : Fin 2 => thermalBellProjector (1, r1) (1, r2)) = 1 / 2 := by
        simp [Matrix.trace, Matrix.diag, thermalBellProjector]
      have h01 : Matrix.trace (fun r1 r2 : Fin 2 => thermalBellProjector (0, r1) (1, r2)) = 0 := by
        simp [Matrix.trace, Matrix.diag, thermalBellProjector]
      have h10 : Matrix.trace (fun r1 r2 : Fin 2 => thermalBellProjector (1, r1) (0, r2)) = 0 := by
        simp [Matrix.trace, Matrix.diag, thermalBellProjector]
      simp only [Fin.sum_univ_two, h00, h11, h01, h10, htr0, htr1]
      ring
    have htr_EB : (ebChannelWithRef (fun a => (σ a).matrix) thermalBellProjector).trace = 1 := by
      unfold ebChannelWithRef
      rw [Matrix.trace_sum]
      simp_rw [Matrix.trace_kronecker]
      have h00 : Matrix.trace (fun r1 r2 : Fin 2 => thermalBellProjector (0, r1) (0, r2)) = 1 / 2 := by
        simp [Matrix.trace, Matrix.diag, thermalBellProjector]
      have h11 : Matrix.trace (fun r1 r2 : Fin 2 => thermalBellProjector (1, r1) (1, r2)) = 1 / 2 := by
        simp [Matrix.trace, Matrix.diag, thermalBellProjector]
      simp only [Fin.sum_univ_two, h00, h11, (σ 0).trace_one, (σ 1).trace_one]
      ring
    rw [htr_Φ, htr_EB, sub_self]
  -- Operator norm of S = 2 * Π_Bell - 1 is 1 since S^H * S = 1 (reflection unitary!)
  let S : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := (2 : ℂ) • thermalBellProjector - 1
  have hS_unitary : Sᴴ * S = 1 := by
    ext p q
    rcases p with ⟨p1, p2⟩; rcases q with ⟨q1, q2⟩
    fin_cases p1 <;> fin_cases p2 <;> fin_cases q1 <;> fin_cases q2 <;>
      norm_num [S, thermalBellProjector, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Fintype.sum_prod_type, Fin.sum_univ_two]
  have hS_norm : ‖S‖ ≤ 1 := by
    have hU : S ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ := by
      rw [Matrix.mem_unitaryGroup_iff']
      exact hS_unitary
    exact matrix_unitary_norm_le_one ⟨S, hU⟩
  have hdiff_le : (Matrix.trace (thermalBellProjector * Δ)).re ≤ (1 / 2 : ℝ) * traceNorm Δ := by
    have htr_S : Matrix.trace (S * Δ) = (2 : ℂ) * Matrix.trace (thermalBellProjector * Δ) := by
      dsimp [S]
      rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_sub, Matrix.trace_smul,
        hΔ_tr, sub_zero, smul_eq_mul]
    have hre_S : (Matrix.trace (S * Δ)).re = 2 * (Matrix.trace (thermalBellProjector * Δ)).re := by
      rw [htr_S, Complex.mul_re]; norm_num
    have hpair := (trace_pair_le_traceNorm S Δ).trans
      (mul_le_of_le_one_left (traceNorm_nonneg_all Δ) hS_norm)
    linarith
  have hsplit : (Matrix.trace (thermalBellProjector *
        krausMap D_op (qubitChannelWithRef Φ_blk thermalBellProjector))).re =
      (Matrix.trace (thermalBellProjector *
        ebChannelWithRef (fun a => krausMap 𝒟.op (σ a).matrix) thermalBellProjector)).re +
      (Matrix.trace (thermalBellProjector * Δ)).re := by
    dsimp [Δ]
    rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
    ring
  linarith

/-- Exponential window containment (`app_o.tex:1112-1114`, `app_f.tex:503-504`):
for EVERY polynomial clock bound `C * μ^p` (`C ≥ 0`, `p : ℕ`), eventually
`C * μ^p ≤ Real.exp (Real.pi ^ 2 * μ / 4)` as `μ → ∞` (in particular covering the cooling
scales `μ^{22}` and `μ^{44}` from `prop:thermal` (i)). -/
theorem thermal_exp_window_eventually_contains_poly (C : ℝ) (p : ℕ) :
    ∀ᶠ μ : ℝ in atTop, C * μ ^ p ≤ Real.exp (Real.pi ^ 2 * μ / 4) := by
  set c : ℝ := Real.pi ^ 2 / 4
  have hc : 0 < c := by dsimp [c]; positivity
  have hbase : Tendsto (fun x : ℝ => x ^ p * Real.exp (-x)) atTop (𝓝 0) :=
    Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero p
  have hcomp : Tendsto (fun μ : ℝ => (c * μ) ^ p * Real.exp (-(c * μ))) atTop (𝓝 0) :=
    hbase.comp (Filter.Tendsto.const_mul_atTop hc tendsto_id)
  have hlim : Tendsto (fun μ : ℝ => (C * μ ^ p) / Real.exp (c * μ)) atTop (𝓝 0) := by
    have hmul := hcomp.const_mul (C / c ^ p)
    rw [mul_zero] at hmul
    refine hmul.congr fun μ => ?_
    rw [mul_pow, Real.exp_neg]
    have hcp : c ^ p ≠ 0 := pow_ne_zero p hc.ne'
    field_simp [hcp, (Real.exp_pos (c * μ)).ne']
  have hev := hlim.eventually (gt_mem_nhds zero_lt_one)
  filter_upwards [hev] with μ hμ
  have hexp_pos : 0 < Real.exp (c * μ) := Real.exp_pos _
  have hle : C * μ ^ p ≤ Real.exp (c * μ) := by
    have h1 := (div_lt_one hexp_pos).mp hμ
    linarith
  have harg : c * μ = Real.pi ^ 2 * μ / 4 := by dsimp [c]; ring
  rwa [harg] at hle

/-- Uniform exponential-window entanglement-breaking convergence (`prop:thermal` (ii),
`app_o.tex:1112-1114, 1132-1133`, `app_f.tex:500-505`):
if a family of heat-aligned qubit-to-bath channels `Φ μ t` (with Choi blocks `Φ_blk μ t` and
measure-and-prepare comparisons `σ μ t`) satisfies uniform diagonal comparison and off-diagonal
nuclear-norm bounds `max δ_0(μ, t) δ_1(μ, t) + δ_off(μ, t) ≤ err(μ)` on the entire exponential
clock window `0 ≤ t ≤ exp(π² μ / 4)` with `err(μ) → 0` as `μ → ∞`, then for every `ε > 0`,
eventually in `μ`, simultaneously for ALL `t ∈ [0, exp(π² μ / 4)]`, ALL finite external references
`R`, ALL unit-trace PSD joint inputs `X`, and ALL CPTP radiation-only decoders `𝒟`:
1. `traceNorm ((Φ μ t ⊗ id_R)(X) - (Φ_EB μ t ⊗ id_R)(X)) ≤ ε`;
2. `traceNorm (((𝒟 ∘ Φ μ t) ⊗ id_R)(X) - ((𝒟 ∘ Φ_EB μ t) ⊗ id_R)(X)) ≤ ε`;
3. every polynomial clock `C * μ^p` eventually lies inside `[0, exp(π² μ / 4)]`. -/
theorem thermal_heat_aligned_uniform_exp_window_return
    (B : ℝ → Type*) [∀ μ, Fintype (B μ)] [∀ μ, DecidableEq (B μ)]
    (Φ_blk : ∀ μ : ℝ, ℝ → Fin 2 → Fin 2 → Matrix (B μ) (B μ) ℂ)
    (σ : ∀ μ : ℝ, ℝ → Fin 2 → Matrix (B μ) (B μ) ℂ)
    (hconj : ∀ μ t, Φ_blk μ t 1 0 = (Φ_blk μ t 0 1)ᴴ)
    (err : ℝ → ℝ) (herr_lim : Tendsto err atTop (𝓝 0))
    (hbound_win : ∀ μ t, 0 ≤ t → t ≤ Real.exp (Real.pi ^ 2 * μ / 4) →
      max (traceNorm (Φ_blk μ t 0 0 - σ μ t 0)) (traceNorm (Φ_blk μ t 1 1 - σ μ t 1)) +
        traceNorm (Φ_blk μ t 0 1) ≤ err μ)
    (C : ℝ) (p : ℕ) (hC : 0 ≤ C) :
    ∀ ε > 0, ∀ᶠ μ : ℝ in atTop,
      (0 ≤ C * μ ^ p ∧ C * μ ^ p ≤ Real.exp (Real.pi ^ 2 * μ / 4)) ∧
      (∀ t, 0 ≤ t → t ≤ Real.exp (Real.pi ^ 2 * μ / 4) →
        ∀ (R : Type) [Fintype R] [DecidableEq R]
          (X : Matrix (Fin 2 × R) (Fin 2 × R) ℂ), X.PosSemidef → X.trace = 1 →
          traceNorm (qubitChannelWithRef (Φ_blk μ t) X - ebChannelWithRef (σ μ t) X) ≤ ε ∧
          ∀ (O K : Type) [Fintype O] [DecidableEq O] [Fintype K] [DecidableEq K]
            (𝒟 : KrausFamily (B μ) O K),
            traceNorm (krausMap (fun k => 𝒟.op k ⊗ₖ (1 : Matrix R R ℂ))
                (qubitChannelWithRef (Φ_blk μ t) X) -
              ebChannelWithRef (fun a => krausMap 𝒟.op (σ μ t a)) X) ≤ ε) := by
  intro ε hε
  have hev_err : ∀ᶠ μ : ℝ in atTop, err μ ≤ ε :=
    (herr_lim.eventually (gt_mem_nhds hε)).mono fun _ h => h.le
  have hev_poly := thermal_exp_window_eventually_contains_poly C p
  have hev_pos : ∀ᶠ μ : ℝ in atTop, (0 : ℝ) ≤ μ := Filter.eventually_ge_atTop 0
  filter_upwards [hev_err, hev_poly, hev_pos] with μ hμ_err hμ_poly hμ_nn
  refine ⟨⟨mul_nonneg hC (pow_nonneg hμ_nn p), hμ_poly⟩, ?_⟩
  intro t ht0 ht_le R _ _ X hX hXtr
  have hwin := hbound_win μ t ht0 ht_le
  have hdist := thermal_heat_aligned_eb_channel_distance (Φ_blk μ t) (σ μ t) (hconj μ t)
    (traceNorm (Φ_blk μ t 0 0 - σ μ t 0)) (traceNorm (Φ_blk μ t 1 1 - σ μ t 1))
    (traceNorm (Φ_blk μ t 0 1)) le_rfl le_rfl le_rfl X hX hXtr
  refine ⟨hdist.trans (hwin.trans hμ_err), ?_⟩
  intro O K _ _ _ _ 𝒟
  have hdec := (thermal_heat_aligned_eb_decoder_preserved 𝒟 (Φ_blk μ t) (σ μ t) (hconj μ t)
    (traceNorm (Φ_blk μ t 0 0 - σ μ t 0)) (traceNorm (Φ_blk μ t 1 1 - σ μ t 1))
    (traceNorm (Φ_blk μ t 0 1)) le_rfl le_rfl le_rfl X hX hXtr).2
  exact hdec.trans (hwin.trans hμ_err)

#print axioms thermal_vac_coherence_purity_upper_bound
#print axioms thermal_vac_coherence_entropy_lower_bound
#print axioms thermal_vac_coherence_asymptotic_one_bit
#print axioms thermal_traceNorm_kronecker_le
#print axioms thermal_psd_offdiag_block_traceNorm_le
#print axioms thermal_heat_aligned_eb_channel_distance
#print axioms thermal_heat_aligned_eb_decoder_preserved
#print axioms thermal_eb_channel_bell_overlap_le_half
#print axioms thermal_decoded_heat_aligned_bell_overlap_bound
#print axioms thermal_exp_window_eventually_contains_poly
#print axioms thermal_heat_aligned_uniform_exp_window_return

end SixBirdsBH.Access.ThermalHeatAlignedBranch
