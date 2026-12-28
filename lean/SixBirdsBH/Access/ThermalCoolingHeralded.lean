import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Adjoint
import SixBirdsBH.Replica.Gravitational.BohrStreamingGateError

/-! Thermal KMS response, conserved-block cooling with release work, Duhamel early Bell-overlap
obstruction, and heralded outgoing instrument algebra for `prop:thermal` (i) and (iii).

Mechanizes the finite-dimensional and operator-analytic core of `prop:thermal` (i) and (iii)
(`paper/manuscript/appendices/app_o.tex:1123-1136`, `app_f.tex:461-495, 507-528`):
1. Physical-frequency KMS response on finite-dimensional right-Hamiltonian Gibbs states: entire
   strip holomorphicity of `z ↦ Tr(ρ_β A e^{izH_R} B e^{-izH_R})` and exact boundary shift
   `F(t + iβ) = Tr(ρ_β e^{itH_R} B e^{-itH_R} A)`, plus strict positivity of `Z = Tr(e^{-βH_R})`.
2. Conserved-block bath-energy floor (`E_{B,i} ≥ p E_{B,HH}` with vanishing cross-terms on any
   Hilbert space), exact constant `c_g^2 = ∫_1^3 (1/√2)^2 / ω dω = (ln 3)/2`, multimode bosonic
   annihilation domination derived by Cauchy–Schwarz from `H_B = ∑ k, ω_k a_k† a_k` together with
   the operator identity for `V_μ = B_μ ∘L (a_f + a_f†)` giving `|⟨ψ, V_μ ψ⟩| ≤ 2 c_g √E_B`
   (vanishing at bath vacuum with no additive constant), exact `512/32 = 16` budget yielding
   `2 |η_μ| c_g √E_{B,i} ≤ E_{B,i}/2`, release-work charge `≤ E_{B,i}/2`, and strict cooling
   `Δ⟨H_R⟩ ≤ -E_{B,i}/2 < 0`.
3. Finite-dimensional Duhamel unitary & vector-orbit comparison bounds (`‖U(t) - U_0(t)‖ ≤ |η| t`
   and orbit-norm `‖(U(t) - U_0(t)) x‖ ≤ |η| C t`), pure-state half-trace distance
   `traceNorm(|φ⟩⟨φ| - |χ⟩⟨χ|)/2 ≤ min 1 ‖φ - χ‖`, exact `1/4` Bell overlap on the constant-vacuum
   channel for every deterministic CPTP radiation-only decoder, and the complete early obstruction
   `F_Bell ≤ 1/4 + min 1 (|η_μ| t)` requiring ONLY the vacuum-sector norm bound
   `‖V (x ⊗ vac)‖ ≤ ‖x‖` (covering arbitrary finite-dimensional bosonic Fock truncations where
   the global operator norm `‖V‖` grows unboundedly with occupation cutoff).
4. Heralded outgoing instrument algebra: `r = 1 / (2 √(1 + h_0^2 + h_1^2))`, single success Kraus
   operator `K_succ = r(|0⟩ ⊗ A_0 + |1⟩ ⊗ A_1)` with `K_succᴴ * K_succ ≤ (1/4) • 1 ≤ 1`, exact
   CPTP completion `K_fail = √(1 - K_succᴴ * K_succ)`, arbitrary-reference diamond-norm error
   `≤ r^2 u` (`u = 2d + d^2 < τ/4 < 1`), strictly positive herald probability `p_succ ∈ r^2(1 ± u)`,
   and normalized post-selected half-trace distance `≤ u / (1 - u)` for every unknown input and
   arbitrary finite external reference.

Scope boundary: infinite-dimensional JT Schwarzian spectral construction, perturbative derivation
of the seed bath-energy floor `E_{B,HH} ≥ (r_*/8) η_c^{3/2} μ^{-70}` at `T_μ = η_c^{-1/2} μ^{22}`,
infinite-dimensional Fock-space self-adjoint extension / Stone theorem, and existence of late-time
outgoing cutoff operators `A_0, A_1` realizing `‖S - V_ideal‖ ≤ d` (via von Neumann algebra
generation and the hard-band outgoing polynomial span theorem) remain in the written analysis of
`app_f.tex` and enter here as explicit hypotheses where applicable. -/
noncomputable section

open Complex Filter MeasureTheory Matrix Finset SixBirdsBH.Replica.Scrambling
open SixBirdsBH.Replica.Gravitational SixBirdsQGGR SixBirdsBH.Recovery
open scoped BigOperators Matrix Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator ComplexInnerProductSpace

namespace SixBirdsBH.Access.ThermalCoolingHeralded

local instance {I : Type*} [Fintype I] [DecidableEq I] : NormedAlgebra ℚ (Matrix I I ℂ) :=
  NormedAlgebra.restrictScalars ℚ ℂ _

private theorem isometry_mulVec_inner {O I : Type*} [Fintype O] [DecidableEq O]
    [Fintype I] [DecidableEq I]
    (W : Matrix O I ℂ) (hW : Wᴴ * W = 1) (x y : EuclideanSpace ℂ I) :
    ⟪WithLp.toLp 2 (W *ᵥ x.ofLp), WithLp.toLp 2 (W *ᵥ y.ofLp)⟫ = ⟪x, y⟫ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply, Matrix.mulVec]
  calc
    ∑ o : O, (∑ j : I, W o j * y.ofLp j) * star (∑ i : I, W o i * x.ofLp i)
      = ∑ i : I, ∑ j : I, ((Wᴴ * W) i j) * (y.ofLp j * star (x.ofLp i)) := by
        have hterm (o : O) :
            (∑ j : I, W o j * y.ofLp j) * star (∑ i : I, W o i * x.ofLp i) =
              ∑ i : I, ∑ j : I, (Wᴴ i o * W o j) * (y.ofLp j * star (x.ofLp i)) := by
          rw [star_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [star_mul', Matrix.conjTranspose_apply]
          ring
        simp_rw [hterm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.sum_mul]
        congr 1
    _ = ∑ i : I, y.ofLp i * star (x.ofLp i) := by
        rw [hW]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hj; simp [Ne.symm hj]
        · simp

private theorem rect_traceNorm_le {O I : Type*} [Fintype O] [DecidableEq O]
    [Fintype I] [DecidableEq I]
    (A B_m : Matrix O I ℂ) (X : Matrix I I ℂ) :
    traceNorm (A * X * B_mᴴ) ≤ ‖A‖ * ‖B_m‖ * traceNorm X := by
  obtain ⟨T, hT, ht⟩ := traceNorm_attained (A * X * B_mᴴ)
  have hcyc : (T * (A * X * B_mᴴ)).trace = ((B_mᴴ * T * A) * X).trace := by
    calc
      (T * (A * X * B_mᴴ)).trace
        = ((T * A) * (X * B_mᴴ)).trace := by simp only [Matrix.mul_assoc]
      _ = ((X * B_mᴴ) * (T * A)).trace := Matrix.trace_mul_comm _ _
      _ = (X * (B_mᴴ * T * A)).trace := by simp only [Matrix.mul_assoc]
      _ = ((B_mᴴ * T * A) * X).trace := Matrix.trace_mul_comm _ _
  have hnorm : ‖B_mᴴ * T * A‖ ≤ ‖A‖ * ‖B_m‖ := by
    calc
      ‖B_mᴴ * T * A‖ ≤ ‖B_mᴴ * T‖ * ‖A‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (‖B_mᴴ‖ * ‖T‖) * ‖A‖ := mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg A)
      _ ≤ (‖B_m‖ * 1) * ‖A‖ := by
          rw [Matrix.l2_opNorm_conjTranspose]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hT (norm_nonneg B_m)) (norm_nonneg A)
      _ = ‖A‖ * ‖B_m‖ := by ring
  rw [← ht, hcyc]
  exact (trace_pair_le_traceNorm (B_mᴴ * T * A) X).trans
    (mul_le_mul_of_nonneg_right hnorm (traceNorm_nonneg_all X))

private theorem rect_one_kronecker_opNorm_le {Ref O I : Type*}
    [Fintype Ref] [DecidableEq Ref] [Fintype O] [DecidableEq O] [Fintype I] [DecidableEq I]
    (W : Matrix O I ℂ) :
    ‖(1 : Matrix Ref Ref ℂ) ⊗ₖ W‖ ≤ ‖W‖ := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg W) fun x => ?_
  change ‖Matrix.toLpLin 2 2 ((1 : Matrix Ref Ref ℂ) ⊗ₖ W) x‖ ≤ ‖W‖ * ‖x‖
  rw [Matrix.toLpLin_apply]
  have hsq : ‖WithLp.toLp 2 (((1 : Matrix Ref Ref ℂ) ⊗ₖ W) *ᵥ x.ofLp)‖ ^ 2 ≤
      (‖W‖ * ‖x‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type,
      Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ => ?_
    let xr : EuclideanSpace ℂ I := WithLp.toLp 2 fun i => x (r, i)
    have hfib : (∑ o : O, ‖(((1 : Matrix Ref Ref ℂ) ⊗ₖ W) *ᵥ x.ofLp) (r, o)‖ ^ 2) =
        ‖WithLp.toLp 2 (W *ᵥ xr.ofLp)‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun o _ => ?_
      congr 2
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kronecker_apply,
        Matrix.one_apply]
      rw [Finset.sum_eq_single r]
      · simp [xr]
      · intro r' _ hr'; simp [Ne.symm hr']
      · simp
    have hxr : ‖xr‖ ^ 2 = ∑ i : I, ‖x (r, i)‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
    have hbd : ‖WithLp.toLp 2 (W *ᵥ xr.ofLp)‖ ^ 2 ≤ ‖W‖ ^ 2 * ‖xr‖ ^ 2 := by
      have h1 : ‖WithLp.toLp 2 (W *ᵥ xr.ofLp)‖ ≤ ‖W‖ * ‖xr‖ := Matrix.l2_opNorm_mulVec W xr
      have h2 := mul_self_le_mul_self (norm_nonneg _) h1
      nlinarith
    rw [hfib, ← hxr]
    exact hbd
  nlinarith [norm_nonneg (WithLp.toLp 2 (((1 : Matrix Ref Ref ℂ) ⊗ₖ W) *ᵥ x.ofLp)),
    mul_nonneg (norm_nonneg W) (norm_nonneg x)]

/-! ### 1. Physical-frequency KMS response (`prop:thermal` (i), part 1) -/

/-- Partition function `Z(H_R, β) = Tr(exp(-β H_R))` for a finite-dimensional right Hamiltonian. -/
def thermalPartitionFn {I : Type*} [Fintype I] [DecidableEq I]
    (H_R : Matrix I I ℂ) (β : ℝ) : ℂ :=
  (NormedSpace.exp ((-(β : ℂ)) • H_R)).trace

/-- Gibbs density `ρ_β = Z⁻¹ exp(-β H_R)` on the right JT algebra. -/
def thermalGibbsMatrix {I : Type*} [Fintype I] [DecidableEq I]
    (H_R : Matrix I I ℂ) (β : ℝ) : Matrix I I ℂ :=
  (thermalPartitionFn H_R β)⁻¹ • NormedSpace.exp ((-(β : ℂ)) • H_R)

/-- Complex-time KMS correlation function `F_{A,B}(z) = Tr(ρ_β A e^{izH_R} B e^{-izH_R})`. -/
def thermalKmsCorr {I : Type*} [Fintype I] [DecidableEq I]
    (H_R : Matrix I I ℂ) (β : ℝ) (A B : Matrix I I ℂ) (z : ℂ) : ℂ :=
  (thermalGibbsMatrix H_R β * A *
    (NormedSpace.exp ((Complex.I * z) • H_R) * B *
      NormedSpace.exp ((-Complex.I * z) • H_R))).trace

private theorem matrix_exp_commute_smul {I : Type*} [Fintype I] [DecidableEq I]
    (H : Matrix I I ℂ) (c₁ c₂ : ℂ) :
    NormedSpace.exp (c₁ • H) * NormedSpace.exp (c₂ • H) =
      NormedSpace.exp ((c₁ + c₂) • H) := by
  have hcomm : Commute (c₁ • H) (c₂ • H) := by
    simp [Commute, SemiconjBy, smul_smul, mul_comm]
  rw [← NormedSpace.exp_add_of_commute hcomm, add_smul]

private theorem matrix_exp_neg_mul_self {I : Type*} [Fintype I] [DecidableEq I]
    (H : Matrix I I ℂ) (c : ℂ) :
    NormedSpace.exp ((-c) • H) * NormedSpace.exp (c • H) = 1 := by
  rw [matrix_exp_commute_smul, neg_add_cancel, zero_smul, NormedSpace.exp_zero]

private theorem matrix_exp_hermitian_conjTranspose {I : Type*} [Fintype I] [DecidableEq I]
    (H : Matrix I I ℂ) (hH : H.IsHermitian) (c : ℂ) :
    (NormedSpace.exp (c • H))ᴴ = NormedSpace.exp ((star c) • H) := by
  have hsum : HasSum (fun n : ℕ => (n.factorial : ℂ)⁻¹ • (c • H) ^ n) (NormedSpace.exp (c • H)) := by
    rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
    exact (NormedSpace.expSeries_summable' (𝕂 := ℂ) (c • H)).hasSum
  have hcont : Continuous (fun M : Matrix I I ℂ => Mᴴ) := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    exact continuous_star.comp ((continuous_apply i).comp (continuous_apply j))
  have hsumH : HasSum (fun n : ℕ => ((n.factorial : ℂ)⁻¹ • (c • H) ^ n)ᴴ)
      (NormedSpace.exp (c • H))ᴴ := by
    simpa only [Function.comp_def] using
      hsum.map (⟨⟨Matrix.conjTranspose, Matrix.conjTranspose_zero⟩, Matrix.conjTranspose_add⟩ :
        Matrix I I ℂ →+ Matrix I I ℂ) hcont
  have hterm (n : ℕ) :
      ((n.factorial : ℂ)⁻¹ • (c • H) ^ n)ᴴ = (n.factorial : ℂ)⁻¹ • ((star c) • H) ^ n := by
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_pow, Matrix.conjTranspose_smul, hH.eq]
    congr 1
    simp
  simp_rw [hterm] at hsumH
  have hsum2 : HasSum (fun n : ℕ => (n.factorial : ℂ)⁻¹ • ((star c) • H) ^ n)
      (NormedSpace.exp ((star c) • H)) := by
    rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
    exact (NormedSpace.expSeries_summable' (𝕂 := ℂ) ((star c) • H)).hasSum
  exact hsumH.unique hsum2

/-- For any Hermitian `H` and real `t`, `exp((-i t) • H)` is unitary (`Uᴴ * U = 1`, `U * Uᴴ = 1`). -/
theorem matrix_exp_unitary {I : Type*} [Fintype I] [DecidableEq I]
    (H : Matrix I I ℂ) (hH : H.IsHermitian) (t : ℝ) :
    let U := NormedSpace.exp ((-Complex.I * (t : ℂ)) • H)
    Uᴴ * U = 1 ∧ U * Uᴴ = 1 := by
  dsimp only
  have hstar : star (-Complex.I * (t : ℂ)) = Complex.I * (t : ℂ) := by
    simp [Complex.conj_I, Complex.conj_ofReal]
  rw [matrix_exp_hermitian_conjTranspose H hH, hstar]
  constructor
  · rw [matrix_exp_commute_smul]
    have h0 : Complex.I * (t : ℂ) + -Complex.I * (t : ℂ) = 0 := by ring
    rw [h0, zero_smul, NormedSpace.exp_zero]
  · rw [matrix_exp_commute_smul]
    have h0 : -Complex.I * (t : ℂ) + Complex.I * (t : ℂ) = 0 := by ring
    rw [h0, zero_smul, NormedSpace.exp_zero]

/-- For any Hermitian right Hamiltonian `H_R` on a nonempty finite-dimensional space, the Gibbs
partition function `Z = Tr(exp(-β H_R))` is real and strictly positive. -/
theorem thermal_partitionFn_pos {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    (H_R : Matrix I I ℂ) (hH : H_R.IsHermitian) (β : ℝ) :
    0 < (thermalPartitionFn H_R β).re ∧ (thermalPartitionFn H_R β).im = 0 ∧
      thermalPartitionFn H_R β ≠ 0 := by
  set M := NormedSpace.exp ((-(β : ℂ) / 2) • H_R)
  have hM_sa : Mᴴ = M := by
    rw [matrix_exp_hermitian_conjTranspose H_R hH]
    congr 1
    simp [Complex.conj_ofReal]
  have hsq : Mᴴ * M = NormedSpace.exp ((-(β : ℂ)) • H_R) := by
    rw [hM_sa, matrix_exp_commute_smul]
    congr 1; ring
  have hM_inv : M * NormedSpace.exp (((β : ℂ) / 2) • H_R) = 1 := by
    rw [matrix_exp_commute_smul]
    have h0 : -(β : ℂ) / 2 + (β : ℂ) / 2 = 0 := by ring
    rw [h0, zero_smul, NormedSpace.exp_zero]
  have hM_ne : M ≠ 0 := by
    intro h0
    rw [h0, Matrix.zero_mul] at hM_inv
    exact one_ne_zero hM_inv.symm
  have htr : thermalPartitionFn H_R β = ∑ i : I, ∑ j : I, ((‖M j i‖ ^ 2 : ℝ) : ℂ) := by
    unfold thermalPartitionFn
    rw [← hsq, Matrix.trace]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have him : (thermalPartitionFn H_R β).im = 0 := by
    rw [htr]
    simp only [Complex.im_sum, Complex.ofReal_im, Finset.sum_const_zero]
  have hre_eq : (thermalPartitionFn H_R β).re = ∑ i : I, ∑ j : I, ‖M j i‖ ^ 2 := by
    rw [htr]
    simp only [Complex.re_sum, Complex.ofReal_re]
  have hre_pos : 0 < (thermalPartitionFn H_R β).re := by
    rw [hre_eq]
    have hex : ∃ j i : I, M j i ≠ 0 := by
      by_contra hall
      push_neg at hall
      apply hM_ne
      ext j i; exact hall j i
    obtain ⟨j₀, i₀, hne⟩ := hex
    have hpos0 : 0 < ‖M j₀ i₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
    have hle1 : ‖M j₀ i₀‖ ^ 2 ≤ ∑ j : I, ‖M j i₀‖ ^ 2 :=
      Finset.single_le_sum (f := fun j => ‖M j i₀‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ j₀)
    have hle2 : (∑ j : I, ‖M j i₀‖ ^ 2) ≤ ∑ i : I, ∑ j : I, ‖M j i‖ ^ 2 :=
      Finset.single_le_sum (f := fun i => ∑ j : I, ‖M j i‖ ^ 2)
        (fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _) (Finset.mem_univ i₀)
    linarith
  have hne : thermalPartitionFn H_R β ≠ 0 := fun h0 => by
    rw [h0, Complex.zero_re] at hre_pos
    exact lt_irrefl 0 hre_pos
  exact ⟨hre_pos, him, hne⟩

/-- Physical-frequency KMS response theorem (`prop:thermal` (i)): for ANY finite-dimensional right
Hamiltonian `H_R` and inverse temperature `β : ℝ`, the correlation function
`F_{A,B}(z) = Tr(ρ_β A e^{i z H_R} B e^{-i z H_R})` is entire on `ℂ` (`Differentiable ℂ`) and
satisfies the exact KMS boundary identity `F_{A,B}(t + i β) = Tr(ρ_β e^{i t H_R} B e^{-i t H_R} A)`
for all `t : ℝ`. -/
theorem thermal_kms_holomorphic_and_boundary {I : Type*} [Fintype I] [DecidableEq I]
    (H_R : Matrix I I ℂ) (β : ℝ) (A B : Matrix I I ℂ) :
    Differentiable ℂ (thermalKmsCorr H_R β A B) ∧
    ∀ t : ℝ,
      thermalKmsCorr H_R β A B ((t : ℂ) + Complex.I * (β : ℂ)) =
        (thermalGibbsMatrix H_R β *
          (NormedSpace.exp ((Complex.I * (t : ℂ)) • H_R) * B *
            NormedSpace.exp ((-Complex.I * (t : ℂ)) • H_R)) * A).trace := by
  constructor
  · -- Entireness on ℂ
    have hexp_pos : Differentiable ℂ (fun z : ℂ => NormedSpace.exp ((Complex.I * z) • H_R)) := by
      intro z
      have h1 : HasDerivAt (fun w : ℂ => NormedSpace.exp (w • (Complex.I • H_R)))
          (NormedSpace.exp (z • (Complex.I • H_R)) * (Complex.I • H_R)) z :=
        hasDerivAt_exp_smul_const (Complex.I • H_R) z
      have heq : (fun w : ℂ => NormedSpace.exp ((Complex.I * w) • H_R)) =
          fun w : ℂ => NormedSpace.exp (w • (Complex.I • H_R)) := by
        funext w; rw [smul_smul, mul_comm]
      rw [heq]; exact h1.differentiableAt
    have hexp_neg : Differentiable ℂ (fun z : ℂ => NormedSpace.exp ((-Complex.I * z) • H_R)) := by
      intro z
      have h1 : HasDerivAt (fun w : ℂ => NormedSpace.exp (w • ((-Complex.I) • H_R)))
          (NormedSpace.exp (z • ((-Complex.I) • H_R)) * ((-Complex.I) • H_R)) z :=
        hasDerivAt_exp_smul_const ((-Complex.I) • H_R) z
      have heq : (fun w : ℂ => NormedSpace.exp ((-Complex.I * w) • H_R)) =
          fun w : ℂ => NormedSpace.exp (w • ((-Complex.I) • H_R)) := by
        funext w; rw [smul_smul, mul_comm]
      rw [heq]; exact h1.differentiableAt
    have hprod : Differentiable ℂ (fun z : ℂ =>
        thermalGibbsMatrix H_R β * A *
          (NormedSpace.exp ((Complex.I * z) • H_R) * B *
            NormedSpace.exp ((-Complex.I * z) • H_R))) :=
      (differentiable_const _).mul (((hexp_pos.mul (differentiable_const B)).mul hexp_neg))
    have htr : Differentiable ℂ (fun M : Matrix I I ℂ => M.trace) := by
      let L : Matrix I I ℂ →ₗ[ℂ] ℂ :=
        { toFun := Matrix.trace
          map_add' := Matrix.trace_add
          map_smul' := fun c M => by simp [Matrix.trace_smul] }
      intro M
      exact L.toContinuousLinearMap.differentiableAt
    exact fun z => (htr _).comp z (hprod z)
  · -- Exact KMS boundary shift at z = t + i β
    intro t
    unfold thermalKmsCorr thermalGibbsMatrix
    have h1 : Complex.I * ((t : ℂ) + Complex.I * (β : ℂ)) = -(β : ℂ) + Complex.I * (t : ℂ) := by
      calc
        Complex.I * ((t : ℂ) + Complex.I * (β : ℂ))
          = Complex.I * (t : ℂ) + (Complex.I * Complex.I) * (β : ℂ) := by ring
        _ = Complex.I * (t : ℂ) + (-1) * (β : ℂ) := by rw [Complex.I_mul_I]
        _ = -(β : ℂ) + Complex.I * (t : ℂ) := by ring
    have h2 : -Complex.I * ((t : ℂ) + Complex.I * (β : ℂ)) = -Complex.I * (t : ℂ) + (β : ℂ) := by
      calc
        -Complex.I * ((t : ℂ) + Complex.I * (β : ℂ))
          = -Complex.I * (t : ℂ) - (Complex.I * Complex.I) * (β : ℂ) := by ring
        _ = -Complex.I * (t : ℂ) - (-1) * (β : ℂ) := by rw [Complex.I_mul_I]
        _ = -Complex.I * (t : ℂ) + (β : ℂ) := by ring
    rw [h1, h2, ← matrix_exp_commute_smul H_R (-(β : ℂ)) (Complex.I * (t : ℂ)),
      ← matrix_exp_commute_smul H_R (-Complex.I * (t : ℂ)) (β : ℂ)]
    simp only [Matrix.smul_mul, Matrix.trace_smul]
    congr 1
    calc
      (NormedSpace.exp (-(β : ℂ) • H_R) * A *
          (NormedSpace.exp (-(β : ℂ) • H_R) * NormedSpace.exp ((Complex.I * (t : ℂ)) • H_R) *
            B * (NormedSpace.exp ((-Complex.I * (t : ℂ)) • H_R) *
              NormedSpace.exp ((β : ℂ) • H_R)))).trace
        = ((NormedSpace.exp (-(β : ℂ) • H_R) * A *
              NormedSpace.exp (-(β : ℂ) • H_R) * NormedSpace.exp ((Complex.I * (t : ℂ)) • H_R) *
              B * NormedSpace.exp ((-Complex.I * (t : ℂ)) • H_R)) *
            NormedSpace.exp ((β : ℂ) • H_R)).trace := by
            simp only [Matrix.mul_assoc]
      _ = (NormedSpace.exp ((β : ℂ) • H_R) *
            (NormedSpace.exp (-(β : ℂ) • H_R) * A *
              NormedSpace.exp (-(β : ℂ) • H_R) * NormedSpace.exp ((Complex.I * (t : ℂ)) • H_R) *
              B * NormedSpace.exp ((-Complex.I * (t : ℂ)) • H_R))).trace :=
            Matrix.trace_mul_comm _ _
      _ = ((NormedSpace.exp ((β : ℂ) • H_R) * NormedSpace.exp (-(β : ℂ) • H_R)) *
            (A * (NormedSpace.exp (-(β : ℂ) • H_R) * NormedSpace.exp ((Complex.I * (t : ℂ)) • H_R) *
              B * NormedSpace.exp ((-Complex.I * (t : ℂ)) • H_R)))).trace := by
            simp only [Matrix.mul_assoc]
      _ = (A * (NormedSpace.exp (-(β : ℂ) • H_R) * NormedSpace.exp ((Complex.I * (t : ℂ)) • H_R) *
              B * NormedSpace.exp ((-Complex.I * (t : ℂ)) • H_R))).trace := by
            rw [matrix_exp_commute_smul, add_neg_cancel, zero_smul, NormedSpace.exp_zero,
              Matrix.one_mul]
      _ = ((NormedSpace.exp (-(β : ℂ) • H_R) * NormedSpace.exp ((Complex.I * (t : ℂ)) • H_R) *
              B * NormedSpace.exp ((-Complex.I * (t : ℂ)) • H_R)) * A).trace :=
            Matrix.trace_mul_comm _ _
      _ = (NormedSpace.exp (-(β : ℂ) • H_R) *
            (NormedSpace.exp ((Complex.I * (t : ℂ)) • H_R) * B *
              NormedSpace.exp ((-Complex.I * (t : ℂ)) • H_R)) * A).trace := by
            simp only [Matrix.mul_assoc]

/-! ### 2. Conserved-block cooling, bosonic interaction domination & release work (`prop:thermal` (i)) -/

/-- Exact bath profile constant `c_g^2 = ∫_1^3 (1/√2)^2 / ω dω = (ln 3) / 2` from
`app_f.tex:464-465`. -/
theorem thermal_bath_profile_cg_sq :
    ∫ ω in (1 : ℝ)..3, (1 / Real.sqrt 2) ^ 2 / ω = Real.log 3 / 2 := by
  have hsq : (1 / Real.sqrt 2) ^ 2 = (1 / 2 : ℝ) := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  simp_rw [hsq, div_eq_mul_inv]
  rw [intervalIntegral.integral_const_mul]
  have h0 : (0 : ℝ) ∉ Set.uIcc (1 : ℝ) 3 := by
    rw [Set.uIcc_of_le (by norm_num : (1 : ℝ) ≤ 3)]
    simp
  rw [integral_inv h0, div_one]
  ring

/-- Conserved-block bath-energy floor (`app_f.tex:474-481`): if a self-adjoint projection `P`
(the `(+1, 0)` sector of `(Π, N_2)`) commutes with both the bath-energy operator `H_B ≥ 0` and
the full evolution `U`, then cross terms between `P`-supported and `(I - P)`-supported components
vanish identically, so every logical input `ψ = √p • ψ_HH + √(1-p) • ψ_perp` (`0 ≤ p ≤ 1`) has
bath energy at least `p` times the Hartle–Hawking seed bath energy. -/
theorem thermal_conserved_block_bath_floor
    {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]
    (P H_B U : ℋ →L[ℂ] ℋ)
    (hP_sa : ContinuousLinearMap.adjoint P = P)
    (hHB_comm : P ∘L H_B = H_B ∘L P)
    (hHB_pos : ∀ x : ℋ, 0 ≤ ⟪x, H_B x⟫.re)
    (hU_comm : P ∘L U = U ∘L P)
    (ψ_HH ψ_perp : ℋ) (hHH : P ψ_HH = ψ_HH) (hperp : P ψ_perp = 0)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    let ψ : ℋ := ((Real.sqrt p : ℝ) : ℂ) • ψ_HH + ((Real.sqrt (1 - p) : ℝ) : ℂ) • ψ_perp
    ⟪U ψ, H_B (U ψ)⟫.re =
      p * ⟪U ψ_HH, H_B (U ψ_HH)⟫.re + (1 - p) * ⟪U ψ_perp, H_B (U ψ_perp)⟫.re ∧
    p * ⟪U ψ_HH, H_B (U ψ_HH)⟫.re ≤ ⟪U ψ, H_B (U ψ)⟫.re := by
  dsimp only
  have hPU_HH : P (U ψ_HH) = U ψ_HH := by
    have h1 := congrArg (fun T : ℋ →L[ℂ] ℋ => T ψ_HH) hU_comm
    simpa [ContinuousLinearMap.comp_apply, hHH] using h1
  have hPU_perp : P (U ψ_perp) = 0 := by
    have h1 := congrArg (fun T : ℋ →L[ℂ] ℋ => T ψ_perp) hU_comm
    simpa [ContinuousLinearMap.comp_apply, hperp] using h1
  have hcross1 : ⟪U ψ_HH, H_B (U ψ_perp)⟫ = 0 := by
    rw [← hPU_HH, ← ContinuousLinearMap.adjoint_inner_right, hP_sa]
    have h1 : P (H_B (U ψ_perp)) = H_B (P (U ψ_perp)) := by
      simpa [ContinuousLinearMap.comp_apply] using congrArg (fun T => T (U ψ_perp)) hHB_comm
    rw [h1, hPU_perp, map_zero, inner_zero_right]
  have hcross2 : ⟪U ψ_perp, H_B (U ψ_HH)⟫ = 0 := by
    have h1 : H_B (U ψ_HH) = P (H_B (U ψ_HH)) := by
      have h2 := congrArg (fun T => T (U ψ_HH)) hHB_comm
      simpa [ContinuousLinearMap.comp_apply, hPU_HH] using h2.symm
    rw [h1, ← ContinuousLinearMap.adjoint_inner_left, hP_sa, hPU_perp, inner_zero_left]
  set α : ℂ := ((Real.sqrt p : ℝ) : ℂ)
  set β_c : ℂ := ((Real.sqrt (1 - p) : ℝ) : ℂ)
  have hα_sq : α * starRingEnd ℂ α = (p : ℂ) := by
    simp only [α, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hp0]
  have hβ_sq : β_c * starRingEnd ℂ β_c = ((1 - p : ℝ) : ℂ) := by
    simp only [β_c, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt (sub_nonneg.mpr hp1)]
  have hexp :
      ⟪U (α • ψ_HH + β_c • ψ_perp), H_B (U (α • ψ_HH + β_c • ψ_perp))⟫ =
        (p : ℂ) * ⟪U ψ_HH, H_B (U ψ_HH)⟫ + ((1 - p : ℝ) : ℂ) * ⟪U ψ_perp, H_B (U ψ_perp)⟫ := by
    simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      hcross1, hcross2, mul_zero, add_zero, zero_add]
    rw [← mul_assoc, ← mul_assoc, hα_sq, hβ_sq]
  have hre :
      ⟪U (α • ψ_HH + β_c • ψ_perp), H_B (U (α • ψ_HH + β_c • ψ_perp))⟫.re =
        p * ⟪U ψ_HH, H_B (U ψ_HH)⟫.re + (1 - p) * ⟪U ψ_perp, H_B (U ψ_perp)⟫.re := by
    rw [hexp]
    simp [Complex.add_re, Complex.mul_re]
  refine ⟨hre, ?_⟩
  have hnonneg : 0 ≤ (1 - p) * ⟪U ψ_perp, H_B (U ψ_perp)⟫.re :=
    mul_nonneg (sub_nonneg.mpr hp1) (hHB_pos (U ψ_perp))
  linarith

/-- Multimode bosonic annihilation domination and self-adjoint interaction bound (`app_f.tex:482`):
for ANY finite mode family `M`, positive frequencies `ω : M → ℝ`, smearing amplitudes `f : M → ℂ`,
bounded mode annihilation operators `a : M → (ℋ →L[ℂ] ℋ)`, self-adjoint body operator `B_μ`
(`adjoint B_μ = B_μ`, `‖B_μ‖ ≤ 1`) commuting with every `a k`, and unit vector `ψ` (`‖ψ‖ = 1`):
with `a_f = ∑ k, f k • a k`, bath energy `H_B = ∑ k, ω_k (a_k† a_k)`, interaction
`V_μ = B_μ (a_f + a_f†)`, `c_g = √(∑ k, ‖f k‖^2 / ω k)`, and `E_B = Re ⟪ψ, H_B ψ⟫`:
1. `0 ≤ E_B` and `Im ⟪ψ, H_B ψ⟫ = 0`;
2. Multimode Cauchy–Schwarz annihilation domination: `‖a_f ψ‖ ≤ c_g √E_B` (vanishing at vacuum);
3. Operator identity `⟪ψ, V_μ ψ⟫ = ⟪B_μ ψ, a_f ψ⟫ + ⟪a_f ψ, B_μ ψ⟫`, hence `Im ⟪ψ, V_μ ψ⟫ = 0`,
   `|Re ⟪ψ, V_μ ψ⟫| ≤ 2 c_g √E_B`, and `E_B = 0 → ⟪ψ, V_μ ψ⟫ = 0`. -/
theorem thermal_bosonic_interaction_domination
    {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]
    {M : Type*} [Fintype M]
    (ω : M → ℝ) (hω : ∀ k, 0 < ω k)
    (f : M → ℂ)
    (a : M → (ℋ →L[ℂ] ℋ))
    (B_μ : ℋ →L[ℂ] ℋ) (hB_sa : ContinuousLinearMap.adjoint B_μ = B_μ)
    (hB_norm : ‖B_μ‖ ≤ 1)
    (hcomm : ∀ k, B_μ ∘L (a k) = (a k) ∘L B_μ)
    (ψ : ℋ) (hψ : ‖ψ‖ = 1) :
    let a_f : ℋ →L[ℂ] ℋ := ∑ k : M, f k • a k
    let H_B : ℋ →L[ℂ] ℋ := ∑ k : M, ((ω k : ℂ) • (ContinuousLinearMap.adjoint (a k) ∘L a k))
    let V_μ : ℋ →L[ℂ] ℋ := B_μ ∘L (a_f + ContinuousLinearMap.adjoint a_f)
    let c_g : ℝ := Real.sqrt (∑ k : M, ‖f k‖ ^ 2 / ω k)
    let E_B : ℝ := ⟪ψ, H_B ψ⟫.re
    0 ≤ E_B ∧
    ⟪ψ, H_B ψ⟫.im = 0 ∧
    ‖a_f ψ‖ ≤ c_g * Real.sqrt E_B ∧
    ⟪ψ, V_μ ψ⟫.im = 0 ∧
    |⟪ψ, V_μ ψ⟫.re| ≤ 2 * c_g * Real.sqrt E_B ∧
    (E_B = 0 → ⟪ψ, V_μ ψ⟫ = 0) := by
  dsimp only
  set a_f : ℋ →L[ℂ] ℋ := ∑ k : M, f k • a k
  set H_B : ℋ →L[ℂ] ℋ := ∑ k : M, ((ω k : ℂ) • (ContinuousLinearMap.adjoint (a k) ∘L a k))
  set V_μ : ℋ →L[ℂ] ℋ := B_μ ∘L (a_f + ContinuousLinearMap.adjoint a_f)
  set c_g : ℝ := Real.sqrt (∑ k : M, ‖f k‖ ^ 2 / ω k)
  set E_B : ℝ := ⟪ψ, H_B ψ⟫.re
  -- 1. Evaluate ⟪ψ, H_B ψ⟫ = ∑ k, ω_k ‖a_k ψ‖^2 ∈ ℝ_{≥ 0}
  have hHB_eval : ⟪ψ, H_B ψ⟫ = ∑ k : M, ((ω k * ‖a k ψ‖ ^ 2 : ℝ) : ℂ) := by
    have hsum_apply : H_B ψ = ∑ k : M, (ω k : ℂ) • (ContinuousLinearMap.adjoint (a k)) (a k ψ) := by
      simp [H_B, ContinuousLinearMap.sum_apply]
    rw [hsum_apply, inner_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [inner_smul_right, ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
    simp only [RCLike.ofReal_eq_complex_ofReal]
    push_cast; ring
  have hEB_eq : E_B = ∑ k : M, ω k * ‖a k ψ‖ ^ 2 := by
    simp only [E_B, hHB_eval, Complex.re_sum, Complex.ofReal_re]
  have hEB_nonneg : 0 ≤ E_B := by
    rw [hEB_eq]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (hω k).le (sq_nonneg _)
  have hHB_im : ⟪ψ, H_B ψ⟫.im = 0 := by
    simp only [hHB_eval, Complex.im_sum, Complex.ofReal_im, Finset.sum_const_zero]
  -- 2. Multimode Cauchy–Schwarz: ‖a_f ψ‖ ≤ c_g √E_B
  have h_ann : ‖a_f ψ‖ ≤ c_g * Real.sqrt E_B := by
    have hsum_af : a_f ψ = ∑ k : M, f k • a k ψ := by
      simp [a_f, ContinuousLinearMap.sum_apply]
    have htri : ‖a_f ψ‖ ≤ ∑ k : M, ‖f k‖ * ‖a k ψ‖ := by
      rw [hsum_af]
      calc
        ‖∑ k : M, f k • a k ψ‖ ≤ ∑ k : M, ‖f k • a k ψ‖ := norm_sum_le _ _
        _ = ∑ k : M, ‖f k‖ * ‖a k ψ‖ := by
            refine Finset.sum_congr rfl fun k _ => norm_smul (f k) (a k ψ)
    have hrew : (∑ k : M, ‖f k‖ * ‖a k ψ‖) =
        ∑ k : M, (‖f k‖ / Real.sqrt (ω k)) * (Real.sqrt (ω k) * ‖a k ψ‖) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      have hsq_pos : Real.sqrt (ω k) ≠ 0 := (Real.sqrt_pos.mpr (hω k)).ne'
      field_simp [hsq_pos]
    have hcs_sq :
        (∑ k : M, (‖f k‖ / Real.sqrt (ω k)) * (Real.sqrt (ω k) * ‖a k ψ‖)) ^ 2 ≤
        (∑ k : M, (‖f k‖ / Real.sqrt (ω k)) ^ 2) * (∑ k : M, (Real.sqrt (ω k) * ‖a k ψ‖) ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun k => ‖f k‖ / Real.sqrt (ω k)) (fun k => Real.sqrt (ω k) * ‖a k ψ‖)
    have hleft_sq : (∑ k : M, (‖f k‖ / Real.sqrt (ω k)) ^ 2) = ∑ k : M, ‖f k‖ ^ 2 / ω k := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [div_pow, Real.sq_sqrt (hω k).le]
    have hright_sq : (∑ k : M, (Real.sqrt (ω k) * ‖a k ψ‖) ^ 2) = E_B := by
      rw [hEB_eq]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_pow, Real.sq_sqrt (hω k).le]
    have hcg_nonneg : 0 ≤ ∑ k : M, ‖f k‖ ^ 2 / ω k :=
      Finset.sum_nonneg fun k _ => div_nonneg (sq_nonneg _) (hω k).le
    have hsq_le : (∑ k : M, ‖f k‖ * ‖a k ψ‖) ^ 2 ≤ (c_g * Real.sqrt E_B) ^ 2 := by
      rw [hrew, mul_pow, Real.sq_sqrt hcg_nonneg, Real.sq_sqrt hEB_nonneg]
      simpa only [hleft_sq, hright_sq] using hcs_sq
    have hsum_nonneg : 0 ≤ ∑ k : M, ‖f k‖ * ‖a k ψ‖ :=
      Finset.sum_nonneg fun k _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
    have hsum_le : (∑ k : M, ‖f k‖ * ‖a k ψ‖) ≤ c_g * Real.sqrt E_B := by
      have hcg_nn : 0 ≤ c_g := Real.sqrt_nonneg _
      nlinarith [mul_nonneg hcg_nn (Real.sqrt_nonneg E_B)]
    exact htri.trans hsum_le
  -- 3. Operator identity ⟪ψ, V_μ ψ⟫ = ⟪B_μ ψ, a_f ψ⟫ + ⟪a_f ψ, B_μ ψ⟫
  have hcomm_af : B_μ ∘L a_f = a_f ∘L B_μ := by
    ext x
    simp only [a_f, ContinuousLinearMap.comp_apply, ContinuousLinearMap.sum_apply,
      ContinuousLinearMap.smul_apply, map_sum, map_smul]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk := congrArg (fun T : ℋ →L[ℂ] ℋ => T x) (hcomm k)
    simpa only [ContinuousLinearMap.comp_apply] using congrArg (f k • ·) hk
  have hcomm_adj : B_μ ∘L ContinuousLinearMap.adjoint a_f =
      ContinuousLinearMap.adjoint a_f ∘L B_μ := by
    have hadj := congrArg ContinuousLinearMap.adjoint hcomm_af
    simp only [ContinuousLinearMap.adjoint_comp, hB_sa] at hadj
    exact hadj.symm
  have hV_eq : ⟪ψ, V_μ ψ⟫ = ⟪B_μ ψ, a_f ψ⟫ + ⟪a_f ψ, B_μ ψ⟫ := by
    have h1 : V_μ ψ = B_μ (a_f ψ) + (ContinuousLinearMap.adjoint a_f) (B_μ ψ) := by
      have h2 := congrArg (fun T : ℋ →L[ℂ] ℋ => T ψ) hcomm_adj
      simp only [V_μ, ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply, map_add] at *
      rw [h2]
    rw [h1, inner_add_right]
    congr 1
    · rw [← ContinuousLinearMap.adjoint_inner_left, hB_sa]
    · rw [ContinuousLinearMap.adjoint_inner_right]
  have hconj : ⟪a_f ψ, B_μ ψ⟫ = starRingEnd ℂ ⟪B_μ ψ, a_f ψ⟫ := by
    rw [inner_conj_symm]
  have him : ⟪ψ, V_μ ψ⟫.im = 0 := by
    rw [hV_eq, hconj, Complex.add_im, Complex.conj_im, add_neg_cancel]
  have hre : ⟪ψ, V_μ ψ⟫.re = 2 * ⟪B_μ ψ, a_f ψ⟫.re := by
    rw [hV_eq, hconj, Complex.add_re, Complex.conj_re]; ring
  have hBψ : ‖B_μ ψ‖ ≤ 1 := by
    calc
      ‖B_μ ψ‖ ≤ ‖B_μ‖ * ‖ψ‖ := B_μ.le_opNorm ψ
      _ ≤ 1 * 1 := mul_le_mul hB_norm hψ.le (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hcs : |⟪B_μ ψ, a_f ψ⟫.re| ≤ c_g * Real.sqrt E_B := by
    calc
      |⟪B_μ ψ, a_f ψ⟫.re| ≤ ‖⟪B_μ ψ, a_f ψ⟫‖ := Complex.abs_re_le_norm _
      _ ≤ ‖B_μ ψ‖ * ‖a_f ψ‖ := norm_inner_le_norm _ _
      _ ≤ 1 * (c_g * Real.sqrt E_B) :=
          mul_le_mul hBψ h_ann (norm_nonneg _) zero_le_one
      _ = c_g * Real.sqrt E_B := one_mul _
  have habs : |⟪ψ, V_μ ψ⟫.re| ≤ 2 * c_g * Real.sqrt E_B := by
    rw [hre, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  refine ⟨hEB_nonneg, hHB_im, h_ann, him, habs, ?_⟩
  intro h0
  rw [h0, Real.sqrt_zero, mul_zero] at habs
  have hre0 : ⟪ψ, V_μ ψ⟫.re = 0 := abs_nonpos_iff.mp (by linarith)
  exact Complex.ext hre0 him

/-- Exact cooling and release-work theorem (`prop:thermal` (i), `app_f.tex:480-488`):
under the exact manuscript scaling `|η_μ| = η_c μ^{-44}`, `μ ≥ 1`, `η_c ≤ (r_*/(512 c_g^2))^2`,
seed bath-energy floor `E_{B,HH} ≥ (r_*/8) η_c^{3/2} μ^{-70}`, logical weight `p ≥ 1/4`,
block floor `E_{B,i} ≥ p E_{B,HH}`, bosonic domination `|η_μ V_exp| ≤ 2 |η_μ| c_g √E_{B,i}`,
and energy conservation `H_R_final + E_{B,i} + η_μ V_exp = H_R_init`:
1. `E_{B,i} ≥ (r_*/32) η_c^{3/2} μ^{-70} > 0`;
2. `E_{B,i} / η_μ^2 ≥ 16 c_g^2`;
3. `2 |η_μ| c_g √E_{B,i} ≤ E_{B,i} / 2`;
4. Release work satisfies `|-η_μ V_exp| ≤ E_{B,i} / 2`;
5. Strict right-energy cooling: `H_R_final - H_R_init ≤ -E_{B,i} / 2 < 0`. -/
theorem thermal_cooling_and_release_work
    (r_star c_g μ η_c η_μ p E_B_HH E_Bi V_exp H_R_init H_R_final : ℝ)
    (hr : 0 < r_star) (hcg : 0 < c_g) (hμ : 1 ≤ μ) (hηc_pos : 0 < η_c)
    (hηc_ub : η_c ≤ (r_star / (512 * c_g ^ 2)) ^ 2)
    (hημ : |η_μ| = η_c * μ ^ (-44 : ℤ))
    (hp : (1 / 4 : ℝ) ≤ p)
    (hHH : (r_star / 8) * η_c ^ ((3 : ℝ) / 2) * μ ^ (-70 : ℤ) ≤ E_B_HH)
    (hblock : p * E_B_HH ≤ E_Bi)
    (hdom : |η_μ * V_exp| ≤ 2 * |η_μ| * c_g * Real.sqrt E_Bi)
    (hcons : H_R_final + E_Bi + η_μ * V_exp = H_R_init) :
    (r_star / 32) * η_c ^ ((3 : ℝ) / 2) * μ ^ (-70 : ℤ) ≤ E_Bi ∧
    0 < E_Bi ∧
    16 * c_g ^ 2 ≤ E_Bi / η_μ ^ 2 ∧
    2 * |η_μ| * c_g * Real.sqrt E_Bi ≤ E_Bi / 2 ∧
    |-η_μ * V_exp| ≤ E_Bi / 2 ∧
    H_R_final - H_R_init ≤ -E_Bi / 2 ∧
    H_R_final - H_R_init < 0 := by
  have hμ_pos : 0 < μ := by linarith
  have hηc_rpow_pos : 0 < η_c ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hηc_pos _
  have hμ70_pos : 0 < μ ^ (-70 : ℤ) := zpow_pos hμ_pos _
  have hfloor_pos : 0 < (r_star / 32) * η_c ^ ((3 : ℝ) / 2) * μ ^ (-70 : ℤ) := by positivity
  have hfloor : (r_star / 32) * η_c ^ ((3 : ℝ) / 2) * μ ^ (-70 : ℤ) ≤ E_Bi := by
    have hHH_pos : 0 ≤ (r_star / 8) * η_c ^ ((3 : ℝ) / 2) * μ ^ (-70 : ℤ) := by positivity
    calc
      (r_star / 32) * η_c ^ ((3 : ℝ) / 2) * μ ^ (-70 : ℤ)
        = (1 / 4) * ((r_star / 8) * η_c ^ ((3 : ℝ) / 2) * μ ^ (-70 : ℤ)) := by ring
      _ ≤ p * ((r_star / 8) * η_c ^ ((3 : ℝ) / 2) * μ ^ (-70 : ℤ)) :=
          mul_le_mul_of_nonneg_right hp hHH_pos
      _ ≤ p * E_B_HH := mul_le_mul_of_nonneg_left hHH (by linarith)
      _ ≤ E_Bi := hblock
  have hEBi_pos : 0 < E_Bi := lt_of_lt_of_le hfloor_pos hfloor
  have hημ_sq : η_μ ^ 2 = η_c ^ 2 * μ ^ (-88 : ℤ) := by
    have h1 : η_μ ^ 2 = |η_μ| ^ 2 := (sq_abs η_μ).symm
    rw [h1, hημ, mul_pow, ← zpow_natCast (μ ^ (-44 : ℤ)) 2, ← _root_.zpow_mul]
    norm_num
  have hημ_sq_pos : 0 < η_μ ^ 2 := by
    rw [hημ_sq]
    exact mul_pos (sq_pos_of_pos hηc_pos) (zpow_pos hμ_pos _)
  have hsqrt_ηc : Real.sqrt η_c ≤ r_star / (512 * c_g ^ 2) := by
    calc
      Real.sqrt η_c ≤ Real.sqrt ((r_star / (512 * c_g ^ 2)) ^ 2) := Real.sqrt_le_sqrt hηc_ub
      _ = r_star / (512 * c_g ^ 2) := Real.sqrt_sq (by positivity)
  have hsqrt_ηc_pos : 0 < Real.sqrt η_c := Real.sqrt_pos.mpr hηc_pos
  have hηc_32 : η_c ^ ((3 : ℝ) / 2) = η_c * Real.sqrt η_c := by
    rw [Real.sqrt_eq_rpow]
    conv_lhs => rw [show ((3 : ℝ) / 2) = 1 + (1 / 2 : ℝ) by norm_num]
    rw [Real.rpow_add hηc_pos, Real.rpow_one]
  have hμ_ge : (1 : ℝ) ≤ μ ^ (18 : ℤ) := one_le_zpow₀ hμ (by decide : (0 : ℤ) ≤ 18)
  have hratio : 16 * c_g ^ 2 ≤ E_Bi / η_μ ^ 2 := by
    rw [le_div_iff₀ hημ_sq_pos, hημ_sq]
    have h1 : 16 * c_g ^ 2 * Real.sqrt η_c ≤ r_star / 32 := by
      calc
        16 * c_g ^ 2 * Real.sqrt η_c
          ≤ 16 * c_g ^ 2 * (r_star / (512 * c_g ^ 2)) :=
            mul_le_mul_of_nonneg_left hsqrt_ηc (by positivity)
        _ = r_star / 32 := by field_simp [hcg.ne']; ring
    have h2 : η_c ^ 2 * μ ^ (-88 : ℤ) ≤ η_c * (Real.sqrt η_c) ^ 2 * μ ^ (-70 : ℤ) := by
      have hsq_s : (Real.sqrt η_c) ^ 2 = η_c := Real.sq_sqrt hηc_pos.le
      rw [hsq_s]
      have hpow : μ ^ (-88 : ℤ) ≤ μ ^ (-70 : ℤ) :=
        zpow_le_zpow_right₀ hμ (by decide : (-88 : ℤ) ≤ -70)
      have hmul := mul_le_mul_of_nonneg_left hpow (sq_nonneg η_c)
      simpa only [sq] using hmul
    calc
      16 * c_g ^ 2 * (η_c ^ 2 * μ ^ (-88 : ℤ))
        ≤ 16 * c_g ^ 2 * (η_c * (Real.sqrt η_c) ^ 2 * μ ^ (-70 : ℤ)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = (16 * c_g ^ 2 * Real.sqrt η_c) * (η_c * Real.sqrt η_c) * μ ^ (-70 : ℤ) := by ring
      _ ≤ (r_star / 32) * (η_c * Real.sqrt η_c) * μ ^ (-70 : ℤ) := by
          refine mul_le_mul_of_nonneg_right ?_ hμ70_pos.le
          exact mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (r_star / 32) * η_c ^ ((3 : ℝ) / 2) * μ ^ (-70 : ℤ) := by rw [hηc_32]
      _ ≤ E_Bi := hfloor
  have hdom_half : 2 * |η_μ| * c_g * Real.sqrt E_Bi ≤ E_Bi / 2 := by
    have hsq1 : (4 * |η_μ| * c_g) ^ 2 ≤ E_Bi := by
      have h1 := (le_div_iff₀ hημ_sq_pos).mp hratio
      have h2 : (4 * |η_μ| * c_g) ^ 2 = 16 * c_g ^ 2 * η_μ ^ 2 := by
        rw [mul_pow, mul_pow, sq_abs]; ring
      linarith
    have h4 : 4 * |η_μ| * c_g ≤ Real.sqrt E_Bi := by
      calc
        4 * |η_μ| * c_g = Real.sqrt ((4 * |η_μ| * c_g) ^ 2) :=
          (Real.sqrt_sq (by positivity)).symm
        _ ≤ Real.sqrt E_Bi := Real.sqrt_le_sqrt hsq1
    have hmul := mul_le_mul_of_nonneg_right h4 (Real.sqrt_nonneg E_Bi)
    rw [Real.mul_self_sqrt hEBi_pos.le] at hmul
    linarith
  have hrel_work : |-η_μ * V_exp| ≤ E_Bi / 2 := by
    have heq : |-η_μ * V_exp| = |η_μ * V_exp| := by rw [neg_mul, abs_neg]
    rw [heq]
    exact hdom.trans hdom_half
  have hcool : H_R_final - H_R_init ≤ -E_Bi / 2 := by
    have hdiff : H_R_final - H_R_init = -E_Bi - η_μ * V_exp := by linarith
    have habs_le : -η_μ * V_exp ≤ E_Bi / 2 := (le_abs_self _).trans hrel_work
    linarith
  exact ⟨hfloor, hEBi_pos, hratio, hdom_half, hrel_work, hcool, by linarith⟩

/-! ### 3. Duhamel early Bell-overlap obstruction `≤ 1/4 + min(1, |η_μ| t)` (`prop:thermal` (i)) -/

private theorem matrix_exp_hasDerivAt_smul {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => NormedSpace.exp ((s : ℂ) • A))
      (A * NormedSpace.exp ((t : ℂ) • A)) t := by
  have hC : HasDerivAt (fun z : ℂ => NormedSpace.exp (z • A))
      (NormedSpace.exp ((t : ℂ) • A) * A) (t : ℂ) :=
    hasDerivAt_exp_smul_const A (t : ℂ)
  have hR : HasDerivAt (fun s : ℝ => NormedSpace.exp ((s : ℂ) • A))
      (NormedSpace.exp ((t : ℂ) • A) * A) t := by
    have hf := ((hC.hasFDerivAt.restrictScalars ℝ).comp t Complex.ofRealCLM.hasFDerivAt).hasDerivAt
    simpa [Function.comp_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply]
      using hf
  have hcomm : NormedSpace.exp ((t : ℂ) • A) * A = A * NormedSpace.exp ((t : ℂ) • A) := by
    have hsum : HasSum (fun n : ℕ => (n.factorial : ℂ)⁻¹ • ((t : ℂ) • A) ^ n)
        (NormedSpace.exp ((t : ℂ) • A)) := by
      rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
      exact (NormedSpace.expSeries_summable' (𝕂 := ℂ) ((t : ℂ) • A)).hasSum
    have hL := hsum.mul_right A
    have hR2 := hsum.mul_left A
    have hterm (n : ℕ) : ((n.factorial : ℂ)⁻¹ • ((t : ℂ) • A) ^ n) * A =
        A * ((n.factorial : ℂ)⁻¹ • ((t : ℂ) • A) ^ n) := by
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_pow]
      congr 2
      exact Commute.pow_left rfl n
    simp_rw [hterm] at hL
    exact hL.unique hR2
  rwa [hcomm] at hR

/-- Exact finite-dimensional Duhamel integral identity (no norm bound required on `V`). -/
private theorem matrix_duhamel_integral_eq {I : Type*} [Fintype I] [DecidableEq I]
    (H_0 V : Matrix I I ℂ) (η t : ℝ) :
    NormedSpace.exp ((-Complex.I * (t : ℂ)) • (H_0 + (η : ℂ) • V)) -
      NormedSpace.exp ((-Complex.I * (t : ℂ)) • H_0) =
    -(∫ s in (0 : ℝ)..t,
      NormedSpace.exp ((-Complex.I * ((t - s : ℝ) : ℂ)) • (H_0 + (η : ℂ) • V)) *
        ((Complex.I * (η : ℂ)) • V) *
        NormedSpace.exp ((-Complex.I * (s : ℂ)) • H_0)) := by
  set H : Matrix I I ℂ := H_0 + (η : ℂ) • V
  let f : ℝ → Matrix I I ℂ := fun s =>
    NormedSpace.exp ((-Complex.I * ((t - s : ℝ) : ℂ)) • H) *
      NormedSpace.exp ((-Complex.I * (s : ℂ)) • H_0)
  let g : ℝ → Matrix I I ℂ := fun s =>
    NormedSpace.exp ((-Complex.I * ((t - s : ℝ) : ℂ)) • H) *
      ((Complex.I * (η : ℂ)) • V) *
      NormedSpace.exp ((-Complex.I * (s : ℂ)) • H_0)
  have hderiv : ∀ s : ℝ, HasDerivAt f (g s) s := by
    intro s
    have hL0 := matrix_exp_hasDerivAt_smul ((-Complex.I) • H) (t - s)
    have hsub : HasDerivAt (fun x : ℝ => t - x) (-1) s := (hasDerivAt_id s).const_sub t
    have hL1 : HasDerivAt (fun x : ℝ => NormedSpace.exp ((-Complex.I * ((t - x : ℝ) : ℂ)) • H))
        ((-1 : ℝ) • (((-Complex.I) • H) *
          NormedSpace.exp ((-Complex.I * ((t - s : ℝ) : ℂ)) • H))) s := by
      have hc := hL0.scomp s hsub
      simpa only [Function.comp_def, smul_smul, mul_comm] using hc
    have hR1 : HasDerivAt (fun x : ℝ => NormedSpace.exp ((-Complex.I * (x : ℂ)) • H_0))
        (((-Complex.I) • H_0) * NormedSpace.exp ((-Complex.I * (s : ℂ)) • H_0)) s := by
      simpa only [smul_smul, mul_comm] using matrix_exp_hasDerivAt_smul ((-Complex.I) • H_0) s
    have hprod := hL1.mul hR1
    convert hprod using 1
    have hcommU1 : H * NormedSpace.exp ((-Complex.I * ((t - s : ℝ) : ℂ)) • H) =
        NormedSpace.exp ((-Complex.I * ((t - s : ℝ) : ℂ)) • H) * H := by
      have hsum : HasSum (fun n : ℕ => (n.factorial : ℂ)⁻¹ • ((-Complex.I * ((t - s : ℝ) : ℂ)) • H) ^ n)
          (NormedSpace.exp ((-Complex.I * ((t - s : ℝ) : ℂ)) • H)) := by
        rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
        exact (NormedSpace.expSeries_summable' (𝕂 := ℂ) _).hasSum
      have hL := hsum.mul_right H
      have hR := hsum.mul_left H
      have hterm (n : ℕ) : ((n.factorial : ℂ)⁻¹ • ((-Complex.I * ((t - s : ℝ) : ℂ)) • H) ^ n) * H =
          H * ((n.factorial : ℂ)⁻¹ • ((-Complex.I * ((t - s : ℝ) : ℂ)) • H) ^ n) := by
        simp only [Matrix.smul_mul, Matrix.mul_smul, smul_pow]
        congr 2; exact Commute.pow_left rfl n
      simp_rw [hterm] at hL
      exact (hL.unique hR).symm
    set U1 := NormedSpace.exp ((-Complex.I * ((t - s : ℝ) : ℂ)) • H)
    set U2 := NormedSpace.exp ((-Complex.I * (s : ℂ)) • H_0)
    have hneg1 : (-1 : ℝ) • (((-Complex.I) • H) * U1) = U1 * (Complex.I • H) := by
      rw [neg_smul, one_smul, Matrix.smul_mul, neg_smul, neg_neg, hcommU1, Matrix.mul_smul]
    rw [hneg1]
    change U1 * ((Complex.I * (η : ℂ)) • V) * U2 =
      U1 * (Complex.I • (H_0 + (η : ℂ) • V)) * U2 + U1 * (((-Complex.I) • H_0) * U2)
    simp only [Matrix.mul_assoc, Matrix.mul_smul, Matrix.smul_mul, smul_add,
      Matrix.add_mul, Matrix.mul_add]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, neg_mul]
    ring
  have hcont : Continuous g := by
    have hc1 : Continuous (fun s : ℝ => NormedSpace.exp ((-Complex.I * ((t - s : ℝ) : ℂ)) • H)) :=
      NormedSpace.exp_continuous.comp
        (((continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)))).smul
          continuous_const)
    have hc2 : Continuous (fun s : ℝ => NormedSpace.exp ((-Complex.I * (s : ℂ)) • H_0)) :=
      NormedSpace.exp_continuous.comp
        (((continuous_const.mul Complex.continuous_ofReal)).smul continuous_const)
    exact (hc1.mul continuous_const).mul hc2
  have hftc : (∫ s in (0 : ℝ)..t, g s) = f t - f 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hderiv s) (hcont.intervalIntegrable 0 t)
  have hft : f t = NormedSpace.exp ((-Complex.I * (t : ℂ)) • H_0) := by
    simp [f, sub_self, NormedSpace.exp_zero]
  have hf0 : f 0 = NormedSpace.exp ((-Complex.I * (t : ℂ)) • H) := by
    simp [f, sub_zero, NormedSpace.exp_zero]
  rw [hftc, hft, hf0, neg_sub]

/-- Duhamel unitary comparison bound (`app_f.tex:492`): for any finite-dimensional Hermitian
Hamiltonians `H_0, V` (`‖V‖ ≤ 1`), real coupling `η`, and clock `t ≥ 0`:
`‖exp(-i t (H_0 + η V)) - exp(-i t H_0)‖ ≤ |η| * t`. -/
theorem thermal_duhamel_unitary_bound {I : Type*} [Fintype I] [DecidableEq I]
    (H_0 V : Matrix I I ℂ) (hH0 : H_0.IsHermitian) (hV : V.IsHermitian)
    (hV_norm : ‖V‖ ≤ 1) (η t : ℝ) (ht : 0 ≤ t) :
    ‖NormedSpace.exp ((-Complex.I * (t : ℂ)) • (H_0 + (η : ℂ) • V)) -
      NormedSpace.exp ((-Complex.I * (t : ℂ)) • H_0)‖ ≤ |η| * t := by
  set H : Matrix I I ℂ := H_0 + (η : ℂ) • V
  have hH_sa : H.IsHermitian := by
    change (H_0 + (η : ℂ) • V)ᴴ = H_0 + (η : ℂ) • V
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hH0.eq, hV.eq, Complex.star_def,
      Complex.conj_ofReal]
  let g : ℝ → Matrix I I ℂ := fun s =>
    NormedSpace.exp ((-Complex.I * ((t - s : ℝ) : ℂ)) • H) *
      ((Complex.I * (η : ℂ)) • V) *
      NormedSpace.exp ((-Complex.I * (s : ℂ)) • H_0)
  have hdiff :
      NormedSpace.exp ((-Complex.I * (t : ℂ)) • H) -
        NormedSpace.exp ((-Complex.I * (t : ℂ)) • H_0) =
      -(∫ s in (0 : ℝ)..t, g s) := matrix_duhamel_integral_eq H_0 V η t
  have hg_norm (s : ℝ) : ‖g s‖ ≤ |η| := by
    set U1 := NormedSpace.exp ((-Complex.I * ((t - s : ℝ) : ℂ)) • H)
    set U2 := NormedSpace.exp ((-Complex.I * (s : ℂ)) • H_0)
    have hU1_u : U1 ∈ Matrix.unitaryGroup I ℂ := by
      rw [Matrix.mem_unitaryGroup_iff']
      exact (matrix_exp_unitary H hH_sa (t - s)).1
    have hU2_u : U2 ∈ Matrix.unitaryGroup I ℂ := by
      rw [Matrix.mem_unitaryGroup_iff']
      exact (matrix_exp_unitary H_0 hH0 s).1
    have hU1_le : ‖U1‖ ≤ 1 := matrix_unitary_norm_le_one ⟨U1, hU1_u⟩
    have hU2_le : ‖U2‖ ≤ 1 := matrix_unitary_norm_le_one ⟨U2, hU2_u⟩
    have hmid : ‖(Complex.I * (η : ℂ)) • V‖ ≤ |η| := by
      rw [norm_smul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg η) hV_norm
    calc
      ‖g s‖ = ‖U1 * ((Complex.I * (η : ℂ)) • V) * U2‖ := rfl
      _ ≤ ‖U1 * ((Complex.I * (η : ℂ)) • V)‖ * ‖U2‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (‖U1‖ * ‖(Complex.I * (η : ℂ)) • V‖) * ‖U2‖ :=
          mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg U2)
      _ ≤ (1 * |η|) * 1 := by
          refine mul_le_mul ?_ hU2_le (norm_nonneg _) (by positivity)
          exact mul_le_mul hU1_le hmid (norm_nonneg _) zero_le_one
      _ = |η| := by ring
  rw [hdiff, norm_neg]
  have hbound := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0 : ℝ)) (b := t) (C := |η|) (f := g) (fun s _ => hg_norm s)
  simpa [sub_zero, abs_of_nonneg ht] using hbound

/-- Vector-orbit Duhamel comparison bound (`app_f.tex:490-492`): for ANY finite-dimensional
Hermitian `H_0, V` (with NO global operator norm bound on `V`!), real `η`, `t ≥ 0`, vector `x`,
and constant `C ≥ 0`: if `‖V (e^{-is H_0} x)‖ ≤ C` for all `s ∈ [0, t]`, then
`‖(e^{-it (H_0 + η V)} - e^{-it H_0}) x‖ ≤ |η| * C * t`.
This covers arbitrary finite-dimensional bosonic Fock truncations of `V_μ = B_μ ⊗ (a(f) + a*(f))`
on the bath-vacuum orbit, where global `‖V_μ‖ ~ 2√N` diverges with occupation cutoff `N` while the
vacuum-orbit norm stays uniformly `≤ 1`. -/
theorem thermal_duhamel_vector_bound {I : Type*} [Fintype I] [DecidableEq I]
    (H_0 V : Matrix I I ℂ) (hH0 : H_0.IsHermitian) (hV : V.IsHermitian)
    (η t C : ℝ) (ht : 0 ≤ t)
    (x : EuclideanSpace ℂ I)
    (hV_orbit : ∀ s : ℝ, 0 ≤ s → s ≤ t →
      ‖WithLp.toLp 2 (V *ᵥ (NormedSpace.exp ((-Complex.I * (s : ℂ)) • H_0) *ᵥ x.ofLp))‖ ≤ C) :
    ‖WithLp.toLp 2 ((NormedSpace.exp ((-Complex.I * (t : ℂ)) • (H_0 + (η : ℂ) • V)) -
        NormedSpace.exp ((-Complex.I * (t : ℂ)) • H_0)) *ᵥ x.ofLp)‖ ≤ |η| * C * t := by
  set H : Matrix I I ℂ := H_0 + (η : ℂ) • V
  have hH_sa : H.IsHermitian := by
    change (H_0 + (η : ℂ) • V)ᴴ = H_0 + (η : ℂ) • V
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hH0.eq, hV.eq, Complex.star_def,
      Complex.conj_ofReal]
  let g : ℝ → Matrix I I ℂ := fun s =>
    NormedSpace.exp ((-Complex.I * ((t - s : ℝ) : ℂ)) • H) *
      ((Complex.I * (η : ℂ)) • V) *
      NormedSpace.exp ((-Complex.I * (s : ℂ)) • H_0)
  have hcont : Continuous g := by
    have hc1 : Continuous (fun s : ℝ => NormedSpace.exp ((-Complex.I * ((t - s : ℝ) : ℂ)) • H)) :=
      NormedSpace.exp_continuous.comp
        (((continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)))).smul
          continuous_const)
    have hc2 : Continuous (fun s : ℝ => NormedSpace.exp ((-Complex.I * (s : ℂ)) • H_0)) :=
      NormedSpace.exp_continuous.comp
        (((continuous_const.mul Complex.continuous_ofReal)).smul continuous_const)
    exact (hc1.mul continuous_const).mul hc2
  let evLin : Matrix I I ℂ →ₗ[ℂ] EuclideanSpace ℂ I :=
    { toFun := fun M => WithLp.toLp 2 (M *ᵥ x.ofLp)
      map_add' := fun M N => by
        ext i; simp [Matrix.add_mulVec]
      map_smul' := fun c M => by
        ext i; simp [Matrix.smul_mulVec] }
  let evCLM : Matrix I I ℂ →L[ℂ] EuclideanSpace ℂ I :=
    { toLinearMap := evLin
      cont := evLin.continuous_of_finiteDimensional }
  have hvec_int :
      WithLp.toLp 2 ((NormedSpace.exp ((-Complex.I * (t : ℂ)) • H) -
          NormedSpace.exp ((-Complex.I * (t : ℂ)) • H_0)) *ᵥ x.ofLp) =
        -(∫ s in (0 : ℝ)..t, evCLM (g s)) := by
    have hdiff := congrArg evCLM (matrix_duhamel_integral_eq H_0 V η t)
    rw [map_neg, ← evCLM.intervalIntegral_comp_comm (hcont.intervalIntegrable 0 t)] at hdiff
    exact hdiff
  rw [hvec_int, norm_neg]
  have hnorm_le : ∀ s ∈ Set.uIoc (0 : ℝ) t, ‖evCLM (g s)‖ ≤ |η| * C := by
    intro s hs
    rw [Set.uIoc_of_le ht] at hs
    set U1 := NormedSpace.exp ((-Complex.I * ((t - s : ℝ) : ℂ)) • H)
    set U2 := NormedSpace.exp ((-Complex.I * (s : ℂ)) • H_0)
    have hU1_u : U1 ∈ Matrix.unitaryGroup I ℂ := by
      rw [Matrix.mem_unitaryGroup_iff']
      exact (matrix_exp_unitary H hH_sa (t - s)).1
    have hU1_le : ‖U1‖ ≤ 1 := matrix_unitary_norm_le_one ⟨U1, hU1_u⟩
    have hstep : evCLM (g s) =
        WithLp.toLp 2 (U1 *ᵥ (((Complex.I * (η : ℂ)) •
          WithLp.toLp 2 (V *ᵥ (U2 *ᵥ x.ofLp)) : EuclideanSpace ℂ I).ofLp)) := by
      ext i
      change ((U1 * ((Complex.I * (η : ℂ)) • V) * U2) *ᵥ x.ofLp) i = _
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.smul_mulVec]
      rfl
    rw [hstep]
    have h1 := Matrix.l2_opNorm_mulVec U1
      ((Complex.I * (η : ℂ)) • WithLp.toLp 2 (V *ᵥ (U2 *ᵥ x.ofLp)))
    have h2 : ‖(Complex.I * (η : ℂ)) • WithLp.toLp 2 (V *ᵥ (U2 *ᵥ x.ofLp))‖ ≤ |η| * C := by
      rw [norm_smul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hV_orbit s hs.1.le hs.2) (abs_nonneg η)
    calc
      ‖WithLp.toLp 2 (U1 *ᵥ (((Complex.I * (η : ℂ)) •
          WithLp.toLp 2 (V *ᵥ (U2 *ᵥ x.ofLp)) : EuclideanSpace ℂ I).ofLp))‖
        ≤ ‖U1‖ * ‖(Complex.I * (η : ℂ)) • WithLp.toLp 2 (V *ᵥ (U2 *ᵥ x.ofLp))‖ := h1
      _ ≤ 1 * (|η| * C) :=
          mul_le_mul hU1_le h2 (norm_nonneg _) zero_le_one
      _ = |η| * C := one_mul _
  have hbound := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0 : ℝ)) (b := t) (C := |η| * C) (f := fun s => evCLM (g s)) hnorm_le
  simpa [sub_zero, abs_of_nonneg ht, mul_assoc] using hbound

/-- Trace norm of any rank-1 matrix `vecMulVec u (star v)` is bounded by `‖u‖ * ‖v‖`
(in `EuclideanSpace ℂ J`). -/
theorem thermal_rank_one_traceNorm_le {J : Type*} [Fintype J] [DecidableEq J]
    (u v : EuclideanSpace ℂ J) :
    traceNorm (Matrix.vecMulVec u (star v)) ≤ ‖u‖ * ‖v‖ := by
  obtain ⟨T, hT, ht⟩ := traceNorm_attained (Matrix.vecMulVec u (star v))
  rw [← ht]
  set w : EuclideanSpace ℂ J := WithLp.toLp 2 (T *ᵥ (u : J → ℂ))
  have htr : Matrix.trace (T * Matrix.vecMulVec u (star v)) = ⟪v, w⟫ := by
    rw [Matrix.trace, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.star_apply, dotProduct,
      w, Matrix.mulVec]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hw_norm : ‖w‖ ≤ ‖T‖ * ‖u‖ := Matrix.l2_opNorm_mulVec T u
  calc
    (Matrix.trace (T * Matrix.vecMulVec u (star v))).re
      = ⟪v, w⟫.re := by rw [htr]
    _ ≤ ‖⟪v, w⟫‖ := Complex.re_le_norm _
    _ ≤ ‖v‖ * ‖w‖ := norm_inner_le_norm v w
    _ ≤ ‖v‖ * (‖T‖ * ‖u‖) := mul_le_mul_of_nonneg_left hw_norm (norm_nonneg v)
    _ ≤ ‖v‖ * (1 * ‖u‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hT (norm_nonneg u)) (norm_nonneg v)
    _ = ‖u‖ * ‖v‖ := by ring

/-- Pure-state half-trace distance bound (`app_f.tex:493`): for ANY two unit vectors
`φ, χ : EuclideanSpace ℂ J`, `traceNorm (|φ⟩⟨φ| - |χ⟩⟨χ|) / 2 ≤ min 1 ‖φ - χ‖`. -/
theorem thermal_pure_state_half_trace_norm_le {J : Type*} [Fintype J] [DecidableEq J]
    (φ χ : EuclideanSpace ℂ J) (hφ : ‖φ‖ = 1) (hχ : ‖χ‖ = 1) :
    traceNorm (Matrix.vecMulVec φ (star φ) - Matrix.vecMulVec χ (star χ)) / 2 ≤
      min 1 ‖φ - χ‖ := by
  refine le_min ?_ ?_
  · -- ≤ 1 via triangle inequality
    have hsub : Matrix.vecMulVec φ (star φ) - Matrix.vecMulVec χ (star χ) =
        Matrix.vecMulVec φ (star φ) + Matrix.vecMulVec (-χ : EuclideanSpace ℂ J) (star χ) := by
      ext i j; simp [Matrix.vecMulVec_apply, sub_eq_add_neg]
    rw [hsub]
    have h1 := traceNorm_add_le (Matrix.vecMulVec φ (star φ))
      (Matrix.vecMulVec (-χ : EuclideanSpace ℂ J) (star χ))
    have h2 := thermal_rank_one_traceNorm_le φ φ
    have h3 := thermal_rank_one_traceNorm_le (-χ) χ
    rw [hφ] at h2
    rw [norm_neg, hχ] at h3
    linarith
  · -- ≤ ‖φ - χ‖ via |φ⟩⟨φ| - |χ⟩⟨χ| = |φ - χ⟩⟨φ| + |χ⟩⟨φ - χ|
    have hsplit : Matrix.vecMulVec φ (star φ) - Matrix.vecMulVec χ (star χ) =
        Matrix.vecMulVec (φ - χ : EuclideanSpace ℂ J) (star φ) +
        Matrix.vecMulVec χ (star (φ - χ : EuclideanSpace ℂ J)) := by
      ext i j
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.vecMulVec_apply, Pi.star_apply,
        WithLp.ofLp_sub, Pi.sub_apply, star_sub]
      ring
    rw [hsplit]
    have h1 := traceNorm_add_le (Matrix.vecMulVec (φ - χ : EuclideanSpace ℂ J) (star φ))
      (Matrix.vecMulVec χ (star (φ - χ : EuclideanSpace ℂ J)))
    have h2 := thermal_rank_one_traceNorm_le (φ - χ) φ
    have h3 := thermal_rank_one_traceNorm_le χ (φ - χ)
    rw [hφ] at h2
    rw [hχ] at h3
    linarith

/-- Standard Bell projector `Π_Bell = |Φ⁺⟩⟨Φ⁺|` on `Fin 2 × Fin 2`. -/
def thermalBellProjector : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.of fun p q =>
    if p.1 = p.2 ∧ q.1 = q.2 then (1 / 2 : ℂ) else 0

/-- Exact `1/4` Bell overlap of EVERY deterministic CPTP radiation-only decoder on the constant
vacuum channel (`app_f.tex:494`): for any `𝒟 : KrausFamily R (Fin 2) K` and unit vacuum state
`vac : EuclideanSpace ℂ R`, the Bell overlap of `(I_Ref ⊗ 𝒟)((I_Ref / 2) ⊗ |vac⟩⟨vac|)` is `1/4`. -/
theorem thermal_constant_vacuum_bell_overlap_quarter
    {R K : Type*} [Fintype R] [DecidableEq R] [Fintype K] [DecidableEq K]
    (𝒟 : KrausFamily R (Fin 2) K)
    (vac : EuclideanSpace ℂ R) (hvac : ‖vac‖ = 1) :
    let ρ_vac : Matrix (Fin 2 × R) (Fin 2 × R) ℂ :=
      ((1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ⊗ₖ Matrix.vecMulVec vac (star vac)
    (Matrix.trace (thermalBellProjector * krausMap (𝒟.withReference (Fin 2)).op ρ_vac)).re =
      1 / 4 := by
  dsimp only
  set ρ_R : Matrix R R ℂ := Matrix.vecMulVec vac (star vac)
  set σ : Matrix (Fin 2) (Fin 2) ℂ := krausMap 𝒟.op ρ_R
  have htr_vac : ρ_R.trace = 1 := by
    have hsq : ∑ r : R, ‖vac r‖ ^ 2 = 1 := by
      have h1 := EuclideanSpace.norm_sq_eq vac
      rw [hvac, one_pow] at h1
      simpa using h1.symm
    have htrC : ρ_R.trace = (∑ r : R, ((‖vac r‖ ^ 2 : ℝ) : ℂ)) := by
      simp only [ρ_R, Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply, Pi.star_apply]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [htrC, ← Complex.ofReal_sum, hsq, Complex.ofReal_one]
  have htr_σ : σ.trace = 1 := by
    unfold σ krausMap
    rw [Matrix.trace_sum]
    have hcycle (k : K) :
        (𝒟.op k * ρ_R * (𝒟.op k)ᴴ).trace = ((𝒟.op k)ᴴ * 𝒟.op k * ρ_R).trace := by
      rw [Matrix.trace_mul_cycle]
    simp_rw [hcycle, ← Matrix.trace_sum, ← Finset.sum_mul, 𝒟.complete, Matrix.one_mul, htr_vac]
  have hfactor :
      krausMap (𝒟.withReference (Fin 2)).op
        (((1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ⊗ₖ ρ_R) =
      ((1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ⊗ₖ σ := by
    ext ⟨r₁, d₁⟩ ⟨r₂, d₂⟩
    simp only [krausMap, σ, KrausFamily.withReference, Matrix.sum_apply, Matrix.kronecker_apply,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Matrix.mul_apply, Matrix.kronecker_apply, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      Fintype.sum_prod_type]
    have h1 : ∀ a : Fin 2, ∀ b : R,
        (∑ c : Fin 2, ∑ d : R,
          (if r₁ = c then (1 : ℂ) else 0) * 𝒟.op k d₁ d *
            ((1 / 2 : ℂ) * (if c = a then (1 : ℂ) else 0) * ρ_R d b)) =
        (if r₁ = a then (1 / 2 : ℂ) else 0) * ∑ d : R, 𝒟.op k d₁ d * ρ_R d b := by
      intro a b
      rw [Finset.sum_eq_single r₁]
      · simp only [↓reduceIte, one_mul, Finset.mul_sum]
        by_cases h : r₁ = a
        · subst h; simp only [↓reduceIte, mul_one]; refine Finset.sum_congr rfl fun d _ => by ring
        · simp [h]
      · intro c _ hc; simp [Ne.symm hc]
      · simp
    simp_rw [h1]
    rw [Finset.sum_eq_single r₂]
    · simp only [↓reduceIte, one_mul]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hr : r₁ = r₂ <;> simp [hr, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    · intro a _ ha; simp [ha]
    · simp
  rw [hfactor]
  -- Evaluate Tr(Π_Bell * ((1/2) I ⊗ σ)) = (1/4) Tr(σ) = 1/4
  have htr_prod :
      (Matrix.trace (thermalBellProjector *
        (((1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ⊗ₖ σ))) = (1 / 4 : ℂ) * σ.trace := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type,
      thermalBellProjector, Matrix.of_apply, Matrix.kronecker_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, Fin.sum_univ_two]
    norm_num
    ring
  rw [htr_prod, htr_σ, mul_one]
  norm_num

/-- For any Hermitian traceless difference `Δ` (`Δᴴ = Δ`, `Δ.trace = 0`), the Bell-projector
expectation satisfies `(Tr(Π_Bell * Δ)).re ≤ traceNorm Δ / 2`. -/
theorem bell_projector_trace_diff_le_half_traceNorm
    (Δ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (hΔ_tr : Δ.trace = 0) :
    (Matrix.trace (thermalBellProjector * Δ)).re ≤ traceNorm Δ / 2 := by
  set T : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
    (2 : ℂ) • thermalBellProjector - 1
  have hT_herm : Tᴴ = T := by
    ext ⟨a, b⟩ ⟨c, d⟩
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
      simp [T, thermalBellProjector]
  have hT_sq : T * T = 1 := by
    ext ⟨a, b⟩ ⟨c, d⟩
    simp only [T, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sub_apply, Matrix.smul_apply,
      thermalBellProjector, Matrix.of_apply, Matrix.one_apply, smul_eq_mul, Fin.sum_univ_two]
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> norm_num
  have hT_u : T ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    change Tᴴ * T = 1
    rw [hT_herm, hT_sq]
  have hT_norm : ‖T‖ ≤ 1 := matrix_unitary_norm_le_one ⟨T, hT_u⟩
  have hident : Matrix.trace (thermalBellProjector * Δ) = (1 / 2 : ℂ) * Matrix.trace (T * Δ) := by
    have hP : thermalBellProjector = (1 / 2 : ℂ) • (T + 1) := by
      ext p q; simp [T]
    rw [hP, Matrix.smul_mul, Matrix.trace_smul, Matrix.add_mul, Matrix.trace_add, Matrix.one_mul,
      hΔ_tr, add_zero, smul_eq_mul]
  have hre : (Matrix.trace (thermalBellProjector * Δ)).re = (Matrix.trace (T * Δ)).re / 2 := by
    rw [hident]
    simp [div_eq_mul_inv, mul_comm]
  rw [hre]
  have hpair := trace_pair_le_traceNorm T Δ
  have hle : (Matrix.trace (T * Δ)).re ≤ traceNorm Δ :=
    hpair.trans (mul_le_of_le_one_left (traceNorm_nonneg_all Δ) hT_norm)
  linarith

private theorem matrix_exp_kron_sum {B R : Type*} [Fintype B] [DecidableEq B]
    [Fintype R] [DecidableEq R] (H_B : Matrix B B ℂ) (H_R : Matrix R R ℂ) (c : ℂ) :
    NormedSpace.exp (c • (H_B ⊗ₖ (1 : Matrix R R ℂ) + (1 : Matrix B B ℂ) ⊗ₖ H_R)) =
      NormedSpace.exp (c • H_B) ⊗ₖ NormedSpace.exp (c • H_R) := by
  have hcomm : Commute ((c • H_B) ⊗ₖ (1 : Matrix R R ℂ))
      ((1 : Matrix B B ℂ) ⊗ₖ (c • H_R)) := by
    simp [Commute, SemiconjBy, ← Matrix.mul_kronecker_mul]
  have hsmul : c • (H_B ⊗ₖ (1 : Matrix R R ℂ) + (1 : Matrix B B ℂ) ⊗ₖ H_R) =
      (c • H_B) ⊗ₖ (1 : Matrix R R ℂ) + (1 : Matrix B B ℂ) ⊗ₖ (c • H_R) := by
    simp only [smul_add, Matrix.smul_kronecker, Matrix.kronecker_smul]
  have hexp_kron_L (M : Matrix B B ℂ) :
      NormedSpace.exp (M ⊗ₖ (1 : Matrix R R ℂ)) = NormedSpace.exp M ⊗ₖ (1 : Matrix R R ℂ) := by
    have hsum : HasSum (fun n : ℕ => (n.factorial : ℂ)⁻¹ • M ^ n) (NormedSpace.exp M) := by
      rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ)]; exact (NormedSpace.expSeries_summable' (𝕂 := ℂ) M).hasSum
    let φL : Matrix B B ℂ →ₗ[ℂ] Matrix (B × R) (B × R) ℂ :=
      { toFun := fun X => X ⊗ₖ (1 : Matrix R R ℂ)
        map_add' := fun X Y => Matrix.add_kronecker X Y _
        map_smul' := fun a X => by simp [Matrix.smul_kronecker] }
    have hmap := hsum.map φL.toAddMonoidHom φL.continuous_of_finiteDimensional
    have hpow (n : ℕ) : (M ⊗ₖ (1 : Matrix R R ℂ)) ^ n = (M ^ n) ⊗ₖ (1 : Matrix R R ℂ) := by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ, pow_succ, ih, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
    have hterm (n : ℕ) :
        φL.toAddMonoidHom ((n.factorial : ℂ)⁻¹ • M ^ n) =
          (n.factorial : ℂ)⁻¹ • (M ⊗ₖ (1 : Matrix R R ℂ)) ^ n := by
      change ((n.factorial : ℂ)⁻¹ • M ^ n) ⊗ₖ (1 : Matrix R R ℂ) = _
      rw [hpow, Matrix.smul_kronecker]
    simp_rw [Function.comp_def] at hmap
    have hmap' : HasSum (fun n : ℕ => (n.factorial : ℂ)⁻¹ • (M ⊗ₖ (1 : Matrix R R ℂ)) ^ n)
        (NormedSpace.exp M ⊗ₖ (1 : Matrix R R ℂ)) := by
      simpa only [hterm] using hmap
    have hsum2 : HasSum (fun n : ℕ => (n.factorial : ℂ)⁻¹ • (M ⊗ₖ (1 : Matrix R R ℂ)) ^ n)
        (NormedSpace.exp (M ⊗ₖ (1 : Matrix R R ℂ))) := by
      rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ)]; exact (NormedSpace.expSeries_summable' (𝕂 := ℂ) _).hasSum
    exact hsum2.unique hmap'
  have hexp_kron_R (N : Matrix R R ℂ) :
      NormedSpace.exp ((1 : Matrix B B ℂ) ⊗ₖ N) = (1 : Matrix B B ℂ) ⊗ₖ NormedSpace.exp N := by
    have hsum : HasSum (fun n : ℕ => (n.factorial : ℂ)⁻¹ • N ^ n) (NormedSpace.exp N) := by
      rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ)]; exact (NormedSpace.expSeries_summable' (𝕂 := ℂ) N).hasSum
    let φR : Matrix R R ℂ →ₗ[ℂ] Matrix (B × R) (B × R) ℂ :=
      { toFun := fun X => (1 : Matrix B B ℂ) ⊗ₖ X
        map_add' := fun X Y => Matrix.kronecker_add _ X Y
        map_smul' := fun a X => by simp [Matrix.kronecker_smul] }
    have hmap := hsum.map φR.toAddMonoidHom φR.continuous_of_finiteDimensional
    have hpow (n : ℕ) : ((1 : Matrix B B ℂ) ⊗ₖ N) ^ n = (1 : Matrix B B ℂ) ⊗ₖ (N ^ n) := by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ, pow_succ, ih, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
    have hterm (n : ℕ) :
        φR.toAddMonoidHom ((n.factorial : ℂ)⁻¹ • N ^ n) =
          (n.factorial : ℂ)⁻¹ • ((1 : Matrix B B ℂ) ⊗ₖ N) ^ n := by
      change (1 : Matrix B B ℂ) ⊗ₖ ((n.factorial : ℂ)⁻¹ • N ^ n) = _
      rw [hpow, Matrix.kronecker_smul]
    simp_rw [Function.comp_def] at hmap
    have hmap' : HasSum (fun n : ℕ => (n.factorial : ℂ)⁻¹ • ((1 : Matrix B B ℂ) ⊗ₖ N) ^ n)
        ((1 : Matrix B B ℂ) ⊗ₖ NormedSpace.exp N) := by
      simpa only [hterm] using hmap
    have hsum2 : HasSum (fun n : ℕ => (n.factorial : ℂ)⁻¹ • ((1 : Matrix B B ℂ) ⊗ₖ N) ^ n)
        (NormedSpace.exp ((1 : Matrix B B ℂ) ⊗ₖ N)) := by
      rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ)]; exact (NormedSpace.expSeries_summable' (𝕂 := ℂ) _).hasSum
    exact hsum2.unique hmap'
  rw [hsmul, NormedSpace.exp_add_of_commute hcomm, hexp_kron_L, hexp_kron_R,
    ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]

private theorem matrix_exp_eigenvector {R : Type*} [Fintype R] [DecidableEq R]
    (H_R : Matrix R R ℂ) (vac : R → ℂ) (lam c : ℂ)
    (heig : H_R *ᵥ vac = lam • vac) :
    NormedSpace.exp (c • H_R) *ᵥ vac = Complex.exp (c * lam) • vac := by
  have hpow (n : ℕ) : ((c • H_R) ^ n) *ᵥ vac = ((c * lam) ^ n) • vac := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, Matrix.smul_mulVec,
        heig, smul_smul, smul_smul, pow_succ']
      congr 1; ring
  have hsum : HasSum (fun n : ℕ => (n.factorial : ℂ)⁻¹ • (c • H_R) ^ n)
      (NormedSpace.exp (c • H_R)) := by
    rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ)]; exact (NormedSpace.expSeries_summable' (𝕂 := ℂ) _).hasSum
  ext r
  let ev_r : Matrix R R ℂ →ₗ[ℂ] ℂ :=
    { toFun := fun M => (M *ᵥ vac) r
      map_add' := fun M N => by simp [Matrix.add_mulVec]
      map_smul' := fun a M => by simp [Matrix.smul_mulVec] }
  have hmap := hsum.map ev_r.toAddMonoidHom ev_r.continuous_of_finiteDimensional
  have hterm (n : ℕ) :
      ev_r.toAddMonoidHom ((n.factorial : ℂ)⁻¹ • (c • H_R) ^ n) =
        ((c * lam) ^ n / (n.factorial : ℂ)) * vac r := by
    change (((n.factorial : ℂ)⁻¹ • (c • H_R) ^ n) *ᵥ vac) r = _
    rw [Matrix.smul_mulVec, hpow n]
    simp [div_eq_inv_mul, mul_assoc]
  simp_rw [Function.comp_def] at hmap
  have hmap' : HasSum (fun n : ℕ => ((c * lam) ^ n / (n.factorial : ℂ)) * vac r)
      ((NormedSpace.exp (c • H_R) *ᵥ vac) r) := by
    simpa only [hterm] using hmap
  have hexp_sum : HasSum (fun n : ℕ => ((c * lam) ^ n / (n.factorial : ℂ)) * vac r)
      (Complex.exp (c * lam) * vac r) := by
    have h1 : HasSum (fun n : ℕ => (c * lam) ^ n / (n.factorial : ℂ))
        (Complex.exp (c * lam)) := by
      simpa [Complex.exp_eq_exp_ℂ] using NormedSpace.expSeries_div_hasSum_exp (c * lam)
    exact h1.mul_right (vac r)
  exact hmap'.unique hexp_sum

private theorem thermal_early_bell_vec_err
    {B R : Type*} [Fintype B] [DecidableEq B] [Fintype R] [DecidableEq R]
    (H_B : Matrix B B ℂ) (hHB : H_B.IsHermitian)
    (H_R : Matrix R R ℂ) (hHR : H_R.IsHermitian)
    (V : Matrix (B × R) (B × R) ℂ) (hV : V.IsHermitian)
    (vac : EuclideanSpace ℂ R) (E_vac : ℝ)
    (hvac_eig : H_R *ᵥ (vac : R → ℂ) = (E_vac : ℂ) • (vac : R → ℂ))
    (hV_vac : ∀ x : EuclideanSpace ℂ B,
      ‖WithLp.toLp 2 (V *ᵥ fun br : B × R => x br.1 * vac br.2)‖ ≤ ‖x‖)
    (ψ₀ ψ₁ : EuclideanSpace ℂ B) (hψ₀ : ‖ψ₀‖ = 1) (hψ₁ : ‖ψ₁‖ = 1)
    (η_μ t : ℝ) (ht : 0 ≤ t) :
    let H_0 : Matrix (B × R) (B × R) ℂ := H_B ⊗ₖ (1 : Matrix R R ℂ) + (1 : Matrix B B ℂ) ⊗ₖ H_R
    let U_t : Matrix (B × R) (B × R) ℂ :=
      NormedSpace.exp ((-Complex.I * (t : ℂ)) • (H_0 + (η_μ : ℂ) • V))
    let U0_t : Matrix (B × R) (B × R) ℂ := NormedSpace.exp ((-Complex.I * (t : ℂ)) • H_0)
    let Φ_init : EuclideanSpace ℂ (Fin 2 × (B × R)) :=
      WithLp.toLp 2 fun p =>
        ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((if p.1 = 0 then ψ₀ p.2.1 else ψ₁ p.2.1) * vac p.2.2)
    ‖WithLp.toLp 2 (((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ U_t) *ᵥ Φ_init.ofLp) -
      WithLp.toLp 2 (((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ U0_t) *ᵥ Φ_init.ofLp)‖ ≤ |η_μ| * t := by
  dsimp only
  set H_0 : Matrix (B × R) (B × R) ℂ := H_B ⊗ₖ (1 : Matrix R R ℂ) + (1 : Matrix B B ℂ) ⊗ₖ H_R
  set U_t : Matrix (B × R) (B × R) ℂ :=
    NormedSpace.exp ((-Complex.I * (t : ℂ)) • (H_0 + (η_μ : ℂ) • V))
  set U0_t : Matrix (B × R) (B × R) ℂ := NormedSpace.exp ((-Complex.I * (t : ℂ)) • H_0)
  set Φ_init : EuclideanSpace ℂ (Fin 2 × (B × R)) :=
    WithLp.toLp 2 fun p =>
      ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((if p.1 = 0 then ψ₀ p.2.1 else ψ₁ p.2.1) * vac p.2.2)
  set Φ_act : EuclideanSpace ℂ (Fin 2 × (B × R)) :=
    WithLp.toLp 2 (((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ U_t) *ᵥ Φ_init.ofLp)
  set Φ_free : EuclideanSpace ℂ (Fin 2 × (B × R)) :=
    WithLp.toLp 2 (((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ U0_t) *ᵥ Φ_init.ofLp)
  have hH0_sa : H_0.IsHermitian := by
    change (H_B ⊗ₖ (1 : Matrix R R ℂ) + (1 : Matrix B B ℂ) ⊗ₖ H_R)ᴴ = _
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one, Matrix.conjTranspose_one, hHB.eq, hHR.eq]
  have hbranch (ψ : EuclideanSpace ℂ B) (hψ : ‖ψ‖ = 1) :
      ‖WithLp.toLp 2 ((U_t - U0_t) *ᵥ fun br : B × R => ψ br.1 * vac br.2)‖ ≤ |η_μ| * t := by
    have hduh := thermal_duhamel_vector_bound H_0 V hH0_sa hV η_μ t 1 ht
      (WithLp.toLp 2 fun br : B × R => ψ br.1 * vac br.2) ?_
    · simpa only [mul_one] using hduh
    · intro s _ _
      set UBs := NormedSpace.exp ((-Complex.I * (s : ℂ)) • H_B)
      set φs : ℂ := Complex.exp (-Complex.I * (s : ℂ) * (E_vac : ℂ))
      have hφs_norm : ‖φs‖ = 1 := by
        rw [Complex.norm_exp]; simp
      have hUBs_norm : ‖WithLp.toLp 2 (UBs *ᵥ ψ.ofLp)‖ = 1 := by
        have hsq : ‖WithLp.toLp 2 (UBs *ᵥ ψ.ofLp)‖ ^ 2 = ‖ψ‖ ^ 2 := by
          have hinner := isometry_mulVec_inner UBs (matrix_exp_unitary H_B hHB s).1 ψ ψ
          rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at hinner
          exact_mod_cast hinner
        rw [hψ, one_pow] at hsq
        nlinarith [norm_nonneg (WithLp.toLp 2 (UBs *ᵥ ψ.ofLp))]
      have hU0_act :
          NormedSpace.exp ((-Complex.I * (s : ℂ)) • H_0) *ᵥ (fun br : B × R => ψ br.1 * vac br.2) =
            φs • (fun br : B × R => (UBs *ᵥ ψ.ofLp) br.1 * vac br.2) := by
        ext ⟨b, r⟩
        rw [matrix_exp_kron_sum H_B H_R (-Complex.I * (s : ℂ))]
        simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kronecker_apply,
          Pi.smul_apply, smul_eq_mul]
        have hsep :
            (∑ b' : B, ∑ r' : R, UBs b b' * NormedSpace.exp ((-Complex.I * (s : ℂ)) • H_R) r r' *
              (ψ b' * vac r')) =
            (∑ b' : B, UBs b b' * ψ b') *
              (∑ r' : R, NormedSpace.exp ((-Complex.I * (s : ℂ)) • H_R) r r' * vac r') := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun b' _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r' _ => by ring
        rw [hsep]
        have hr_eq : (∑ r' : R, NormedSpace.exp ((-Complex.I * (s : ℂ)) • H_R) r r' * vac r') =
            φs * vac r := by
          simpa [Matrix.mulVec, dotProduct, φs] using
            congrFun (matrix_exp_eigenvector H_R vac (E_vac : ℂ) (-Complex.I * (s : ℂ)) hvac_eig) r
        rw [hr_eq]; ring
      have hV_act :
          WithLp.toLp 2 (V *ᵥ (NormedSpace.exp ((-Complex.I * (s : ℂ)) • H_0) *ᵥ
            (fun br : B × R => ψ br.1 * vac br.2))) =
            φs • WithLp.toLp 2 (V *ᵥ fun br : B × R =>
              (WithLp.toLp 2 (UBs *ᵥ ψ.ofLp) : EuclideanSpace ℂ B) br.1 * vac br.2) := by
        rw [hU0_act, Matrix.mulVec_smul]
        rfl
      rw [hV_act, norm_smul, hφs_norm, one_mul]
      exact (hV_vac (WithLp.toLp 2 (UBs *ᵥ ψ.ofLp))).trans hUBs_norm.le
  have hsq : ‖Φ_act - Φ_free‖ ^ 2 ≤ (|η_μ| * t) ^ 2 := by
    have hcoord (i : Fin 2) (br : B × R) :
        (Φ_act - Φ_free) (i, br) =
          ((1 / Real.sqrt 2 : ℝ) : ℂ) *
            ((U_t - U0_t) *ᵥ fun br' : B × R =>
              (if i = 0 then ψ₀ br'.1 else ψ₁ br'.1) * vac br'.2) br := by
      simp only [Φ_act, Φ_free, WithLp.ofLp_sub, Pi.sub_apply, Matrix.mulVec, dotProduct,
        Fintype.sum_prod_type, Matrix.kronecker_apply, Matrix.one_apply, Φ_init, Matrix.sub_apply]
      rw [Finset.sum_eq_single i, Finset.sum_eq_single i]
      · simp only [↓reduceIte, one_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun b' _ => ?_
        refine Finset.sum_congr rfl fun r' _ => by ring
      · intro i' _ hi'; simp [Ne.symm hi']
      · simp
      · intro i' _ hi'; simp [Ne.symm hi']
      · simp
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Fin.sum_univ_two]
    have hfib (i : Fin 2) :
        (∑ br : B × R, ‖(Φ_act - Φ_free) (i, br)‖ ^ 2) =
          (1 / 2 : ℝ) * ‖WithLp.toLp 2 ((U_t - U0_t) *ᵥ fun br' : B × R =>
            (if i = 0 then ψ₀ br'.1 else ψ₁ br'.1) * vac br'.2)‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun br _ => ?_
      rw [hcoord i br, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by positivity : (0 : ℝ) < 1 / Real.sqrt 2), mul_pow,
        show (1 / Real.sqrt 2) ^ 2 = (1 / 2 : ℝ) by rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]]
    rw [hfib 0, hfib 1]
    simp only [↓reduceIte, show (1 : Fin 2) ≠ 0 by decide]
    have h0_sq : ‖WithLp.toLp 2 ((U_t - U0_t) *ᵥ fun br' : B × R => ψ₀ br'.1 * vac br'.2)‖ ^ 2 ≤
        (|η_μ| * t) ^ 2 := by
      have h := mul_self_le_mul_self (norm_nonneg _) (hbranch ψ₀ hψ₀)
      nlinarith
    have h1_sq : ‖WithLp.toLp 2 ((U_t - U0_t) *ᵥ fun br' : B × R => ψ₁ br'.1 * vac br'.2)‖ ^ 2 ≤
        (|η_μ| * t) ^ 2 := by
      have h := mul_self_le_mul_self (norm_nonneg _) (hbranch ψ₁ hψ₁)
      nlinarith
    linarith
  nlinarith [norm_nonneg (Φ_act - Φ_free), mul_nonneg (abs_nonneg η_μ) ht]

/-- Complete early Bell-overlap obstruction (`prop:thermal` (i), `app_f.tex:489-495`):
for ANY finite-dimensional body `B` and radiation `R`, free Hamiltonian `H_0 = H_B ⊗ I_R + I_B ⊗ H_R`
leaving the bath vacuum `|vac⟩_R` invariant (`H_R |vac⟩ = E_vac |vac⟩`), Hermitian interaction `V`
bounded ONLY on the bath-vacuum sector (`∀ x : EuclideanSpace ℂ B, ‖V (x ⊗ vac)‖ ≤ ‖x‖` — NO global
norm bound on `V`, covering arbitrary finite-dimensional bosonic Fock truncations), real coupling
`η_μ`, clock `t ≥ 0`, orthonormal encoded body states `ψ₀, ψ₁` (`‖ψ₀‖ = ‖ψ₁‖ = 1`, `⟪ψ₀, ψ₁⟫ = 0`),
and ANY deterministic CPTP radiation-only decoder `𝒟 : KrausFamily R (Fin 2) K`:
the Bell overlap of the coupled evolution `(1_Ref ⊗ (𝒟 ∘ Tr_B ∘ U(t))) |Φ⁺⟩⟨Φ⁺|` is at most
`1/4 + min 1 (|η_μ| * t)`. -/
theorem thermal_early_bell_overlap_bound
    {B R K : Type*} [Fintype B] [DecidableEq B] [Fintype R] [DecidableEq R]
    [Fintype K] [DecidableEq K]
    (H_B : Matrix B B ℂ) (hHB : H_B.IsHermitian)
    (H_R : Matrix R R ℂ) (hHR : H_R.IsHermitian)
    (V : Matrix (B × R) (B × R) ℂ) (hV : V.IsHermitian)
    (vac : EuclideanSpace ℂ R) (hvac : ‖vac‖ = 1) (E_vac : ℝ)
    (hvac_eig : H_R *ᵥ (vac : R → ℂ) = (E_vac : ℂ) • (vac : R → ℂ))
    (hV_vac : ∀ x : EuclideanSpace ℂ B,
      ‖WithLp.toLp 2 (V *ᵥ fun br : B × R => x br.1 * vac br.2)‖ ≤ ‖x‖)
    (ψ₀ ψ₁ : EuclideanSpace ℂ B) (hψ₀ : ‖ψ₀‖ = 1) (hψ₁ : ‖ψ₁‖ = 1) (horth : ⟪ψ₀, ψ₁⟫ = 0)
    (η_μ t : ℝ) (ht : 0 ≤ t)
    (𝒟 : KrausFamily R (Fin 2) K) :
    let H_0 : Matrix (B × R) (B × R) ℂ := H_B ⊗ₖ (1 : Matrix R R ℂ) + (1 : Matrix B B ℂ) ⊗ₖ H_R
    let U_t : Matrix (B × R) (B × R) ℂ :=
      NormedSpace.exp ((-Complex.I * (t : ℂ)) • (H_0 + (η_μ : ℂ) • V))
    let Φ_init : EuclideanSpace ℂ (Fin 2 × (B × R)) :=
      WithLp.toLp 2 fun p =>
        ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((if p.1 = 0 then ψ₀ p.2.1 else ψ₁ p.2.1) * vac p.2.2)
    let Φ_act : EuclideanSpace ℂ (Fin 2 × (B × R)) :=
      WithLp.toLp 2 (((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ U_t) *ᵥ (Φ_init : Fin 2 × (B × R) → ℂ))
    let discB : KrausFamily (B × R) (Fin 2) (B × K) :=
      { op := fun bk => Matrix.of fun d br => if br.1 = bk.1 then 𝒟.op bk.2 d br.2 else 0
        complete := by
          ext ⟨b₁, r₁⟩ ⟨b₂, r₂⟩
          simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
            Matrix.of_apply, Fintype.sum_prod_type, Matrix.one_apply]
          by_cases hb : b₁ = b₂
          · subst hb
            rw [Finset.sum_eq_single b₁]
            · simp only [↓reduceIte, Prod.mk.injEq, true_and]
              have h1 := congrFun (congrFun 𝒟.complete r₁) r₂
              simpa only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
                Matrix.one_apply] using h1
            · intro b' _ hb'; simp [Ne.symm hb']
            · simp
          · simp only [Prod.mk.injEq, hb, false_and, ↓reduceIte]
            refine Finset.sum_eq_zero fun b' _ => Finset.sum_eq_zero fun k _ =>
              Finset.sum_eq_zero fun d _ => ?_
            by_cases h1 : b₁ = b'
            · have h2 : b₂ ≠ b' := fun h => hb (h1.trans h.symm)
              simp [h1, h2]
            · simp [h1] }
    let ρ_out : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
      krausMap (discB.withReference (Fin 2)).op (Matrix.vecMulVec Φ_act (star Φ_act))
    (Matrix.trace (thermalBellProjector * ρ_out)).re ≤ 1 / 4 + min 1 (|η_μ| * t) := by
  dsimp only
  set H_0 : Matrix (B × R) (B × R) ℂ := H_B ⊗ₖ (1 : Matrix R R ℂ) + (1 : Matrix B B ℂ) ⊗ₖ H_R
  set U_t : Matrix (B × R) (B × R) ℂ :=
    NormedSpace.exp ((-Complex.I * (t : ℂ)) • (H_0 + (η_μ : ℂ) • V))
  set U0_t : Matrix (B × R) (B × R) ℂ :=
    NormedSpace.exp ((-Complex.I * (t : ℂ)) • H_0)
  set Φ_init : EuclideanSpace ℂ (Fin 2 × (B × R)) :=
    WithLp.toLp 2 fun p =>
      ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((if p.1 = 0 then ψ₀ p.2.1 else ψ₁ p.2.1) * vac p.2.2)
  set Φ_act : EuclideanSpace ℂ (Fin 2 × (B × R)) :=
    WithLp.toLp 2 (((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ U_t) *ᵥ (Φ_init : Fin 2 × (B × R) → ℂ))
  set Φ_free : EuclideanSpace ℂ (Fin 2 × (B × R)) :=
    WithLp.toLp 2 (((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ U0_t) *ᵥ (Φ_init : Fin 2 × (B × R) → ℂ))
  have hH0_sa : H_0.IsHermitian := by
    change (H_B ⊗ₖ (1 : Matrix R R ℂ) + (1 : Matrix B B ℂ) ⊗ₖ H_R)ᴴ = _
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one, Matrix.conjTranspose_one, hHB.eq, hHR.eq]
  have hH_sa : (H_0 + (η_μ : ℂ) • V).IsHermitian := by
    change (H_0 + (η_μ : ℂ) • V)ᴴ = _
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hH0_sa.eq, hV.eq, Complex.star_def,
      Complex.conj_ofReal]
  -- 1. Normalization of Φ_init, Φ_act, Φ_free
  have hΦ_init_norm : ‖Φ_init‖ = 1 := by
    have hsq : ‖Φ_init‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      have h0 : ∑ b : B, ‖ψ₀ b‖ ^ 2 = 1 := by
        have h := EuclideanSpace.norm_sq_eq ψ₀; rw [hψ₀, one_pow] at h; simpa using h.symm
      have h1 : ∑ b : B, ‖ψ₁ b‖ ^ 2 = 1 := by
        have h := EuclideanSpace.norm_sq_eq ψ₁; rw [hψ₁, one_pow] at h; simpa using h.symm
      have hv : ∑ r : R, ‖vac r‖ ^ 2 = 1 := by
        have h := EuclideanSpace.norm_sq_eq vac; rw [hvac, one_pow] at h; simpa using h.symm
      simp only [Φ_init, Fintype.sum_prod_type, Fin.sum_univ_two, ↓reduceIte,
        show (1 : Fin 2) ≠ 0 by decide, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by positivity : (0 : ℝ) < 1 / Real.sqrt 2), mul_pow,
        show (1 / Real.sqrt 2) ^ 2 = (1 / 2 : ℝ) by rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]]
      have hsum (ψ : EuclideanSpace ℂ B) (hψ : ∑ b : B, ‖ψ b‖ ^ 2 = 1) :
          ∑ b : B, ∑ r : R, (1 / 2 : ℝ) * (‖ψ b‖ ^ 2 * ‖vac r‖ ^ 2) = 1 / 2 := by
        calc
          ∑ b : B, ∑ r : R, (1 / 2 : ℝ) * (‖ψ b‖ ^ 2 * ‖vac r‖ ^ 2)
            = (1 / 2 : ℝ) * ((∑ b : B, ‖ψ b‖ ^ 2) * (∑ r : R, ‖vac r‖ ^ 2)) := by
              simp only [Finset.mul_sum, Finset.sum_mul]
              rw [Finset.sum_comm]
          _ = 1 / 2 := by rw [hψ, hv, mul_one, mul_one]
      rw [hsum ψ₀ h0, hsum ψ₁ h1]; norm_num
    nlinarith [norm_nonneg Φ_init]
  have hunitary_vec_norm (U : Matrix (B × R) (B × R) ℂ) (hU : Uᴴ * U = 1)
      (x : EuclideanSpace ℂ (Fin 2 × (B × R))) :
      ‖WithLp.toLp 2 (((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ U) *ᵥ (x : Fin 2 × (B × R) → ℂ))‖ = ‖x‖ := by
    set W : Matrix (Fin 2 × (B × R)) (Fin 2 × (B × R)) ℂ := (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ U
    have hW : Wᴴ * W = 1 := by
      simp only [W, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
        ← Matrix.mul_kronecker_mul, Matrix.one_mul, hU, Matrix.one_kronecker_one]
    have hsq : ‖WithLp.toLp 2 (W *ᵥ (x : Fin 2 × (B × R) → ℂ))‖ ^ 2 = ‖x‖ ^ 2 := by
      have hinner := isometry_mulVec_inner W hW x x
      rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at hinner
      exact_mod_cast hinner
    nlinarith [norm_nonneg (WithLp.toLp 2 (W *ᵥ (x : Fin 2 × (B × R) → ℂ))), norm_nonneg x]
  have hΦ_act_norm : ‖Φ_act‖ = 1 :=
    (hunitary_vec_norm U_t (matrix_exp_unitary _ hH_sa t).1 Φ_init).trans hΦ_init_norm
  have hΦ_free_norm : ‖Φ_free‖ = 1 :=
    (hunitary_vec_norm U0_t (matrix_exp_unitary _ hH0_sa t).1 Φ_init).trans hΦ_init_norm
  -- 2. Free evolution factorizes U0(t) = U_B(t) ⊗ U_R(t) and preserves |vac⟩ up to scalar phase
  have hU0_factor :
      U0_t = NormedSpace.exp ((-Complex.I * (t : ℂ)) • H_B) ⊗ₖ
        NormedSpace.exp ((-Complex.I * (t : ℂ)) • H_R) :=
    matrix_exp_kron_sum H_B H_R (-Complex.I * (t : ℂ))
  have hexpR_vac :
      NormedSpace.exp ((-Complex.I * (t : ℂ)) • H_R) *ᵥ (vac : R → ℂ) =
        Complex.exp (-Complex.I * (t : ℂ) * (E_vac : ℂ)) • (vac : R → ℂ) :=
    matrix_exp_eigenvector H_R vac (E_vac : ℂ) (-Complex.I * (t : ℂ)) hvac_eig
  -- 3. Vacuum-sector vector Duhamel bound ‖Φ_act - Φ_free‖ ≤ |η_μ| * t (no global ‖V‖ bound!)
  have hvec_err : ‖Φ_act - Φ_free‖ ≤ |η_μ| * t :=
    thermal_early_bell_vec_err H_B hHB H_R hHR V hV vac E_vac hvac_eig hV_vac ψ₀ ψ₁ hψ₀ hψ₁ η_μ t ht
  -- Define the channel discB (trace out B then apply 𝒟) and evaluate on Φ_free
  set discB : KrausFamily (B × R) (Fin 2) (B × K) :=
    { op := fun bk => Matrix.of fun d br => if br.1 = bk.1 then 𝒟.op bk.2 d br.2 else 0
      complete := by
        ext ⟨b₁, r₁⟩ ⟨b₂, r₂⟩
        simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Matrix.of_apply, Fintype.sum_prod_type, Matrix.one_apply]
        by_cases hb : b₁ = b₂
        · subst hb
          rw [Finset.sum_eq_single b₁]
          · simp only [↓reduceIte, Prod.mk.injEq, true_and]
            have h1 := congrFun (congrFun 𝒟.complete r₁) r₂
            simpa only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
              Matrix.one_apply] using h1
          · intro b' _ hb'; simp [Ne.symm hb']
          · simp
        · simp only [Prod.mk.injEq, hb, false_and, ↓reduceIte]
          refine Finset.sum_eq_zero fun b' _ => Finset.sum_eq_zero fun k _ =>
            Finset.sum_eq_zero fun d _ => ?_
          by_cases h1 : b₁ = b'
          · have h2 : b₂ ≠ b' := fun h => hb (h1.trans h.symm)
            simp [h1, h2]
          · simp [h1] }
  set ρ_act_out := krausMap (discB.withReference (Fin 2)).op (Matrix.vecMulVec Φ_act (star Φ_act))
  set ρ_free_out := krausMap (discB.withReference (Fin 2)).op (Matrix.vecMulVec Φ_free (star Φ_free))
  -- Show ρ_free_out equals (1_Ref ⊗ 𝒟)((I/2) ⊗ |vac⟩⟨vac|)
  have hfree_eq :
      ρ_free_out = krausMap (𝒟.withReference (Fin 2)).op
        (((1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ⊗ₖ Matrix.vecMulVec vac (star vac)) := by
    set U_B := NormedSpace.exp ((-Complex.I * (t : ℂ)) • H_B)
    set φ : ℂ := Complex.exp (-Complex.I * (t : ℂ) * (E_vac : ℂ))
    have hφ_mul : φ * star φ = 1 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.norm_exp]
      have hre : (-Complex.I * (t : ℂ) * (E_vac : ℂ)).re = 0 := by simp
      rw [hre, Real.exp_zero]; norm_num
    have hUB_u : U_Bᴴ * U_B = 1 := (matrix_exp_unitary H_B hHB t).1
    have hΦ_free_val (i : Fin 2) (b : B) (r : R) :
        Φ_free (i, (b, r)) =
          ((1 / Real.sqrt 2 : ℝ) : ℂ) *
            ((U_B *ᵥ (if i = 0 then (ψ₀ : B → ℂ) else (ψ₁ : B → ℂ))) b * (φ * vac r)) := by
      simp only [Φ_free, hU0_factor, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
        Matrix.kronecker_apply, Matrix.one_apply, Φ_init]
      rw [Finset.sum_eq_single i]
      · simp only [↓reduceIte, one_mul]
        have hsep :
            ∑ b' : B, ∑ r' : R,
              (U_B b b' * NormedSpace.exp ((-Complex.I * (t : ℂ)) • H_R) r r') *
                (((1 / Real.sqrt 2 : ℝ) : ℂ) *
                  ((if i = 0 then ψ₀ b' else ψ₁ b') * vac r')) =
            ((1 / Real.sqrt 2 : ℝ) : ℂ) *
              ((∑ b' : B, U_B b b' * (if i = 0 then ψ₀ b' else ψ₁ b')) *
                (∑ r' : R, NormedSpace.exp ((-Complex.I * (t : ℂ)) • H_R) r r' * vac r')) := by
          rw [Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun b' _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun r' _ => by ring
        rw [hsep]
        have hr_eq : (∑ r' : R, NormedSpace.exp ((-Complex.I * (t : ℂ)) • H_R) r r' * vac r') =
            φ * vac r := by
          simpa [Matrix.mulVec, dotProduct, φ] using congrFun hexpR_vac r
        rw [hr_eq]
        split_ifs <;> rfl
      · intro i' _ hi'; simp [Ne.symm hi']
      · simp
    -- Inner product of evolved body states ⟨U_B ψ_i, U_B ψ_j⟩ = δ_{ij}
    have hbody_gram (i j : Fin 2) :
        (∑ b : B, (U_B *ᵥ (if i = 0 then (ψ₀ : B → ℂ) else (ψ₁ : B → ℂ))) b *
          star ((U_B *ᵥ (if j = 0 then (ψ₀ : B → ℂ) else (ψ₁ : B → ℂ))) b)) =
        if i = j then 1 else 0 := by
      set vi : EuclideanSpace ℂ B := if i = 0 then ψ₀ else ψ₁
      set vj : EuclideanSpace ℂ B := if j = 0 then ψ₀ else ψ₁
      have hinner :
          (∑ b : B, (U_B *ᵥ (if i = 0 then (ψ₀ : B → ℂ) else (ψ₁ : B → ℂ))) b *
            star ((U_B *ᵥ (if j = 0 then (ψ₀ : B → ℂ) else (ψ₁ : B → ℂ))) b)) =
          ⟪vj, vi⟫ := by
        have h1 := isometry_mulVec_inner U_B hUB_u vj vi
        rw [← h1, EuclideanSpace.inner_eq_star_dotProduct]
        simp only [dotProduct, Pi.star_apply, vi, vj]
        refine Finset.sum_congr rfl fun b _ => by
          by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp [hi, hj]
      rw [hinner]
      have h00 : ⟪ψ₀, ψ₀⟫ = 1 := by rw [inner_self_eq_norm_sq_to_K, hψ₀]; norm_num
      have h11 : ⟪ψ₁, ψ₁⟫ = 1 := by rw [inner_self_eq_norm_sq_to_K, hψ₁]; norm_num
      have h10 : ⟪ψ₁, ψ₀⟫ = 0 := by rw [← inner_conj_symm, horth, map_zero]
      by_cases hi : i = 0 <;> by_cases hj : j = 0
      · subst hi; subst hj; simpa [vi, vj] using h00
      · subst hi
        simp only [vi, vj, ↓reduceIte, hj, Ne.symm hj]
        exact h10
      · subst hj
        simp only [vi, vj, ↓reduceIte, hi]
        exact horth
      · have hi1 : i = 1 := by omega
        have hj1 : j = 1 := by omega
        subst hi1; subst hj1; simpa [vi, vj] using h11
    ext ⟨i₁, d₁⟩ ⟨i₂, d₂⟩
    simp only [ρ_free_out, krausMap, KrausFamily.withReference, discB, Matrix.of_apply,
      Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one, Matrix.conjTranspose_apply, Matrix.kronecker_apply,
      Matrix.one_apply, Matrix.vecMulVec_apply, Pi.star_apply, Matrix.smul_apply, smul_eq_mul,
      Fintype.sum_prod_type]
    -- Collapse sums on Fin 2 and B on LHS, and on Fin 2 on RHS
    have hL_term (b : B) (k : K) :
        (∑ a : Fin 2, ∑ b' : B, ∑ r' : R,
          (∑ c : Fin 2, ∑ b'' : B, ∑ r'' : R,
            (if i₁ = c then (1 : ℂ) else 0) * (if b'' = b then 𝒟.op k d₁ r'' else 0) *
              (Φ_free (c, (b'', r'')) * star (Φ_free (a, (b', r'))))) *
          ((if a = i₂ then (1 : ℂ) else 0) * star (if b' = b then 𝒟.op k d₂ r' else 0))) =
        (∑ r'' : R, 𝒟.op k d₁ r'' * Φ_free (i₁, (b, r''))) *
          star (∑ r' : R, 𝒟.op k d₂ r' * Φ_free (i₂, (b, r'))) := by
      rw [Finset.sum_eq_single i₂]
      · rw [Finset.sum_eq_single b]
        · simp only [↓reduceIte, one_mul]
          have hinner (r' : R) :
              (∑ c : Fin 2, ∑ b'' : B, ∑ r'' : R,
                (if i₁ = c then (1 : ℂ) else 0) * (if b'' = b then 𝒟.op k d₁ r'' else 0) *
                  (Φ_free (c, (b'', r'')) * star (Φ_free (i₂, (b, r'))))) =
              (∑ r'' : R, 𝒟.op k d₁ r'' * Φ_free (i₁, (b, r''))) * star (Φ_free (i₂, (b, r'))) := by
            rw [Finset.sum_eq_single i₁]
            · rw [Finset.sum_eq_single b]
              · simp only [↓reduceIte, one_mul, Finset.sum_mul]
                refine Finset.sum_congr rfl fun r'' _ => by ring
              · intro b'' _ hb''; simp [hb'']
              · simp
            · intro c _ hc; simp [Ne.symm hc]
            · simp
          simp_rw [hinner, star_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun r' _ => by
            rw [star_mul']; ring
        · intro b' _ hb'; simp [hb']
        · simp
      · intro a _ ha; simp [ha]
      · simp
    simp_rw [hL_term]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    -- Factor out body sum ∑ b and use hbody_gram i₁ i₂
    have hL_k :
        (∑ b : B, (∑ r'' : R, 𝒟.op k d₁ r'' * Φ_free (i₁, (b, r''))) *
            star (∑ r' : R, 𝒟.op k d₂ r' * Φ_free (i₂, (b, r')))) =
        (if i₁ = i₂ then (1 / 2 : ℂ) else 0) *
          ((∑ r'' : R, 𝒟.op k d₁ r'' * vac r'') * star (∑ r' : R, 𝒟.op k d₂ r' * vac r')) := by
      have hfactor_b (b : B) :
          (∑ r'' : R, 𝒟.op k d₁ r'' * Φ_free (i₁, (b, r''))) *
            star (∑ r' : R, 𝒟.op k d₂ r' * Φ_free (i₂, (b, r'))) =
          ((1 / 2 : ℂ) *
            ((U_B *ᵥ (if i₁ = 0 then (ψ₀ : B → ℂ) else (ψ₁ : B → ℂ))) b *
              star ((U_B *ᵥ (if i₂ = 0 then (ψ₀ : B → ℂ) else (ψ₁ : B → ℂ))) b))) *
          ((∑ r'' : R, 𝒟.op k d₁ r'' * vac r'') * star (∑ r' : R, 𝒟.op k d₂ r' * vac r')) := by
        simp_rw [hΦ_free_val]
        have hs1 :
            (∑ r'' : R, 𝒟.op k d₁ r'' *
              (((1 / Real.sqrt 2 : ℝ) : ℂ) *
                ((U_B *ᵥ (if i₁ = 0 then (ψ₀ : B → ℂ) else (ψ₁ : B → ℂ))) b * (φ * vac r'')))) =
            ((1 / Real.sqrt 2 : ℝ) : ℂ) *
              (U_B *ᵥ (if i₁ = 0 then (ψ₀ : B → ℂ) else (ψ₁ : B → ℂ))) b * φ *
              (∑ r'' : R, 𝒟.op k d₁ r'' * vac r'') := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r'' _ => by ring
        have hs2 :
            (∑ r' : R, 𝒟.op k d₂ r' *
              (((1 / Real.sqrt 2 : ℝ) : ℂ) *
                ((U_B *ᵥ (if i₂ = 0 then (ψ₀ : B → ℂ) else (ψ₁ : B → ℂ))) b * (φ * vac r')))) =
            ((1 / Real.sqrt 2 : ℝ) : ℂ) *
              (U_B *ᵥ (if i₂ = 0 then (ψ₀ : B → ℂ) else (ψ₁ : B → ℂ))) b * φ *
              (∑ r' : R, 𝒟.op k d₂ r' * vac r') := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r' _ => by ring
        have hstar_half : star ((1 / Real.sqrt 2 : ℝ) : ℂ) = ((1 / Real.sqrt 2 : ℝ) : ℂ) := by
          rw [Complex.star_def, Complex.conj_ofReal]
        rw [hs1, hs2, star_mul', star_mul', star_mul', hstar_half]
        have hhalf : ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by
          rw [← Complex.ofReal_mul]
          have : (1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2) = 1 / 2 := by
            rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num)]
          rw [this]; norm_num
        calc
          ((1 / Real.sqrt 2 : ℝ) : ℂ) *
              (U_B *ᵥ (if i₁ = 0 then (ψ₀ : B → ℂ) else (ψ₁ : B → ℂ))) b * φ *
              (∑ r'' : R, 𝒟.op k d₁ r'' * vac r'') *
              (((1 / Real.sqrt 2 : ℝ) : ℂ) *
                star ((U_B *ᵥ (if i₂ = 0 then (ψ₀ : B → ℂ) else (ψ₁ : B → ℂ))) b) *
                star φ *
                star (∑ r' : R, 𝒟.op k d₂ r' * vac r'))
            = (((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ)) * (φ * star φ) *
                ((U_B *ᵥ (if i₁ = 0 then (ψ₀ : B → ℂ) else (ψ₁ : B → ℂ))) b *
                  star ((U_B *ᵥ (if i₂ = 0 then (ψ₀ : B → ℂ) else (ψ₁ : B → ℂ))) b)) *
                ((∑ r'' : R, 𝒟.op k d₁ r'' * vac r'') * star (∑ r' : R, 𝒟.op k d₂ r' * vac r')) := by
              ring
          _ = _ := by rw [hhalf, hφ_mul, mul_one]
      simp_rw [hfactor_b, ← Finset.sum_mul, ← Finset.mul_sum, hbody_gram i₁ i₂]
      by_cases hi : i₁ = i₂ <;> simp [hi]
    rw [hL_k]
    -- Collapse RHS sum on Fin 2
    rw [Finset.sum_eq_single i₂]
    · simp only [↓reduceIte, one_mul]
      have hR_inner (r' : R) :
          (∑ c : Fin 2, ∑ r'' : R,
            (if i₁ = c then (1 : ℂ) else 0) * 𝒟.op k d₁ r'' *
              ((1 / 2 : ℂ) * (if c = i₂ then (1 : ℂ) else 0) * (vac r'' * star (vac r')))) =
          (if i₁ = i₂ then (1 / 2 : ℂ) else 0) *
            (∑ r'' : R, 𝒟.op k d₁ r'' * vac r'') * star (vac r') := by
        rw [Finset.sum_eq_single i₁]
        · simp only [↓reduceIte, one_mul]
          by_cases h : i₁ = i₂
          · subst h; simp only [↓reduceIte, mul_one, Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun r'' _ => by ring
          · simp [h]
        · intro c _ hc; simp [Ne.symm hc]
        · simp
      simp_rw [hR_inner]
      rw [star_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r' _ => ?_
      rw [star_mul']; ring
    · intro a _ ha; simp [ha]
    · simp
  -- 4. Exact 1/4 for ρ_free_out and half-trace-norm bound for ρ_act_out - ρ_free_out
  have hfree_quarter : (Matrix.trace (thermalBellProjector * ρ_free_out)).re = 1 / 4 := by
    rw [hfree_eq]
    exact thermal_constant_vacuum_bell_overlap_quarter 𝒟 vac hvac
  have htr_act : ρ_act_out.trace = 1 := by
    unfold ρ_act_out krausMap
    rw [Matrix.trace_sum]
    have hcyc (bk : B × K) :
        ((discB.withReference (Fin 2)).op bk * Matrix.vecMulVec Φ_act (star Φ_act) *
          ((discB.withReference (Fin 2)).op bk)ᴴ).trace =
        (((discB.withReference (Fin 2)).op bk)ᴴ * (discB.withReference (Fin 2)).op bk *
          Matrix.vecMulVec Φ_act (star Φ_act)).trace := Matrix.trace_mul_cycle _ _ _
    simp_rw [hcyc, ← Matrix.trace_sum, ← Finset.sum_mul, (discB.withReference (Fin 2)).complete,
      Matrix.one_mul]
    have hsq : ∑ p : Fin 2 × (B × R), ‖Φ_act p‖ ^ 2 = 1 := by
      have h := EuclideanSpace.norm_sq_eq Φ_act; rw [hΦ_act_norm, one_pow] at h; simpa using h.symm
    have htrC : (Matrix.vecMulVec Φ_act (star Φ_act)).trace =
        ∑ p : Fin 2 × (B × R), ((‖Φ_act p‖ ^ 2 : ℝ) : ℂ) := by
      simp only [Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply, Pi.star_apply]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [htrC, ← Complex.ofReal_sum, hsq, Complex.ofReal_one]
  have htr_free : ρ_free_out.trace = 1 := by
    unfold ρ_free_out krausMap
    rw [Matrix.trace_sum]
    have hcyc (bk : B × K) :
        ((discB.withReference (Fin 2)).op bk * Matrix.vecMulVec Φ_free (star Φ_free) *
          ((discB.withReference (Fin 2)).op bk)ᴴ).trace =
        (((discB.withReference (Fin 2)).op bk)ᴴ * (discB.withReference (Fin 2)).op bk *
          Matrix.vecMulVec Φ_free (star Φ_free)).trace := Matrix.trace_mul_cycle _ _ _
    simp_rw [hcyc, ← Matrix.trace_sum, ← Finset.sum_mul, (discB.withReference (Fin 2)).complete,
      Matrix.one_mul]
    have hsq : ∑ p : Fin 2 × (B × R), ‖Φ_free p‖ ^ 2 = 1 := by
      have h := EuclideanSpace.norm_sq_eq Φ_free; rw [hΦ_free_norm, one_pow] at h; simpa using h.symm
    have htrC : (Matrix.vecMulVec Φ_free (star Φ_free)).trace =
        ∑ p : Fin 2 × (B × R), ((‖Φ_free p‖ ^ 2 : ℝ) : ℂ) := by
      simp only [Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply, Pi.star_apply]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [htrC, ← Complex.ofReal_sum, hsq, Complex.ofReal_one]
  have hdiff_tr : (ρ_act_out - ρ_free_out).trace = 0 := by
    rw [Matrix.trace_sub, htr_act, htr_free, sub_self]
  have hdiff_bell := bell_projector_trace_diff_le_half_traceNorm (ρ_act_out - ρ_free_out) hdiff_tr
  have hdiff_lin : ρ_act_out - ρ_free_out =
      krausMap (discB.withReference (Fin 2)).op
        (Matrix.vecMulVec Φ_act (star Φ_act) - Matrix.vecMulVec Φ_free (star Φ_free)) := by
    unfold ρ_act_out ρ_free_out krausMap
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun bk _ => by
      rw [Matrix.mul_sub, Matrix.sub_mul]
  have hcontract :
      traceNorm (ρ_act_out - ρ_free_out) ≤
        traceNorm (Matrix.vecMulVec Φ_act (star Φ_act) - Matrix.vecMulVec Φ_free (star Φ_free)) := by
    rw [hdiff_lin]
    have hGram : (∑ bk, ((discB.withReference (Fin 2)).op bk)ᴴ * (discB.withReference (Fin 2)).op bk) ≤
        (1 : ℝ) • (1 : Matrix (Fin 2 × (B × R)) (Fin 2 × (B × R)) ℂ) := by
      rw [(discB.withReference (Fin 2)).complete, one_smul]
    simpa only [one_mul] using bohr_rectangular_kraus_trace_norm_bound
      (discB.withReference (Fin 2)).op zero_le_one hGram _
  have hpure := thermal_pure_state_half_trace_norm_le Φ_act Φ_free hΦ_act_norm hΦ_free_norm
  have hmin_le : min 1 ‖Φ_act - Φ_free‖ ≤ min 1 (|η_μ| * t) := min_le_min_left 1 hvec_err
  have hsplit :
      (Matrix.trace (thermalBellProjector * ρ_act_out)).re =
        (Matrix.trace (thermalBellProjector * ρ_free_out)).re +
          (Matrix.trace (thermalBellProjector * (ρ_act_out - ρ_free_out))).re := by
    rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]; ring
  linarith

/-! ### 4. Heralded outgoing instrument algebra & arbitrary-accuracy return (`prop:thermal` (iii)) -/

/-- Nominal heralded amplitude `r = 1 / (2 √(1 + h₀² + h₁²))` from `app_f.tex:518`. -/
def thermalHeraldScale (h₀ h₁ : ℝ) : ℝ :=
  1 / (2 * Real.sqrt (1 + h₀ ^ 2 + h₁ ^ 2))

theorem thermalHeraldScale_pos (h₀ h₁ : ℝ) : 0 < thermalHeraldScale h₀ h₁ := by
  unfold thermalHeraldScale
  have h1 : 0 < 1 + h₀ ^ 2 + h₁ ^ 2 := by nlinarith [sq_nonneg h₀, sq_nonneg h₁]
  positivity

/-- Single success Kraus operator `K_succ = r (|0⟩ ⊗ A₀ + |1⟩ ⊗ A₁)` mapping `R → Fin 2 × R`. -/
def thermalHeraldSuccKraus {R : Type*} [Fintype R] [DecidableEq R]
    (h₀ h₁ : ℝ) (A₀ A₁ : Matrix R R ℂ) : Matrix (Fin 2 × R) R ℂ :=
  Matrix.of fun ir r' =>
    ((thermalHeraldScale h₀ h₁ : ℝ) : ℂ) * (if ir.1 = 0 then A₀ ir.2 r' else A₁ ir.2 r')

/-- Exact CPTP completion of the heralded outgoing instrument (`app_f.tex:518-521`):
for ANY bounded outgoing operators `A₀, A₁` (`‖A₀‖ ≤ h₀`, `‖A₁‖ ≤ h₁`),
`K_succᴴ * K_succ ≤ (1/4) • 1 ≤ 1`, so `K_fail = CFC.sqrt (1 - K_succᴴ * K_succ)` exists and
completes `{K_succ, K_fail}` into a trace-preserving instrument (`K_succᴴ * K_succ + K_failᴴ * K_fail = 1`). -/
theorem thermal_heralded_kraus_complete {R : Type*} [Fintype R] [DecidableEq R]
    (h₀ h₁ : ℝ) (hh₀ : 0 ≤ h₀) (hh₁ : 0 ≤ h₁)
    (A₀ A₁ : Matrix R R ℂ) (hA₀ : ‖A₀‖ ≤ h₀) (hA₁ : ‖A₁‖ ≤ h₁) :
    let K_succ := thermalHeraldSuccKraus h₀ h₁ A₀ A₁
    let M_rem : Matrix R R ℂ := 1 - K_succᴴ * K_succ
    let K_fail : Matrix R R ℂ := CFC.sqrt M_rem
    K_succᴴ * K_succ ≤ (1 / 4 : ℝ) • (1 : Matrix R R ℂ) ∧
    M_rem.PosSemidef ∧
    K_succᴴ * K_succ + K_failᴴ * K_fail = 1 := by
  dsimp only
  set r := thermalHeraldScale h₀ h₁
  set K_succ := thermalHeraldSuccKraus h₀ h₁ A₀ A₁
  have hr_pos : 0 < r := thermalHeraldScale_pos h₀ h₁
  have hKK_eq : K_succᴴ * K_succ = ((r ^ 2 : ℝ) : ℂ) • (A₀ᴴ * A₀ + A₁ᴴ * A₁) := by
    ext r₁ r₂
    simp only [K_succ, thermalHeraldSuccKraus, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.of_apply, Matrix.smul_apply, Matrix.add_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide, smul_eq_mul, star_mul', Complex.star_def,
      Complex.conj_ofReal]
    rw [mul_add, Finset.mul_sum, Finset.mul_sum]
    have hsq : ((r ^ 2 : ℝ) : ℂ) = (r : ℂ) * (r : ℂ) := by push_cast; ring
    rw [hsq]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => by ring
    · refine Finset.sum_congr rfl fun j _ => by ring
  have hA_psd (A : Matrix R R ℂ) (h : ℝ) (hh : 0 ≤ h) (hA : ‖A‖ ≤ h) :
      Aᴴ * A ≤ (h ^ 2 : ℝ) • (1 : Matrix R R ℂ) := by
    rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨by
      change ((h ^ 2 : ℝ) • (1 : Matrix R R ℂ) - Aᴴ * A)ᴴ = _
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
        Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      simp, ?_⟩
    intro x
    set v : EuclideanSpace ℂ R := WithLp.toLp 2 x
    have hnorm : ‖WithLp.toLp 2 (A *ᵥ x)‖ ≤ h * ‖v‖ :=
      (Matrix.l2_opNorm_mulVec A v).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg v))
    have hsq : ‖WithLp.toLp 2 (A *ᵥ x)‖ ^ 2 ≤ h ^ 2 * ‖v‖ ^ 2 := by
      have h2 := mul_self_le_mul_self (norm_nonneg _) hnorm
      nlinarith
    have hAv : star x ⬝ᵥ ((Aᴴ * A) *ᵥ x) = ((‖WithLp.toLp 2 (A *ᵥ x)‖ ^ 2 : ℝ) : ℂ) := by
      have h1 : ⟪WithLp.toLp 2 (A *ᵥ x), WithLp.toLp 2 (A *ᵥ x)⟫ =
          star x ⬝ᵥ ((Aᴴ * A) *ᵥ x) := by
        simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply, Matrix.mulVec]
        calc
          ∑ j : R, (∑ k : R, A j k * x k) * star (∑ i : R, A j i * x i)
            = ∑ i : R, star (x i) * ∑ k : R, (∑ j : R, Aᴴ i j * A j k) * x k := by
              have hterm (j : R) :
                  (∑ k : R, A j k * x k) * star (∑ i : R, A j i * x i) =
                    ∑ i : R, star (x i) * ∑ k : R, (Aᴴ i j * A j k) * x k := by
                rw [star_sum, Finset.sum_mul]
                simp_rw [Finset.mul_sum]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun i _ => ?_
                refine Finset.sum_congr rfl fun k _ => ?_
                rw [star_mul', Matrix.conjTranspose_apply]; ring
              simp_rw [hterm]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [← Finset.mul_sum]
              congr 1
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun k _ => by rw [← Finset.sum_mul]
          _ = ∑ i : R, star (x i) * ∑ k : R, (Aᴴ * A) i k * x k := by
              refine Finset.sum_congr rfl fun i _ => ?_
              congr 1
      rw [← h1, inner_self_eq_norm_sq_to_K]
      norm_cast
    have hIv : star x ⬝ᵥ (((h ^ 2 : ℝ) • (1 : Matrix R R ℂ)) *ᵥ x) =
        ((h ^ 2 * ‖v‖ ^ 2 : ℝ) : ℂ) := by
      rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul]
      have h1 : star x ⬝ᵥ x = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
        have h2 : ⟪v, v⟫ = star x ⬝ᵥ x := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
        rw [← h2, inner_self_eq_norm_sq_to_K]; norm_cast
      rw [h1, Complex.real_smul]
      push_cast; ring
    rw [Matrix.sub_mulVec, dotProduct_sub, hIv, hAv, ← Complex.ofReal_sub, RCLike.nonneg_iff]
    change 0 ≤ (((h ^ 2 * ‖v‖ ^ 2 - ‖WithLp.toLp 2 (A *ᵥ x)‖ ^ 2 : ℝ) : ℂ)).re ∧
      (((h ^ 2 * ‖v‖ ^ 2 - ‖WithLp.toLp 2 (A *ᵥ x)‖ ^ 2 : ℝ) : ℂ)).im = 0
    exact ⟨by rw [Complex.ofReal_re]; exact sub_nonneg.mpr hsq, Complex.ofReal_im _⟩
  have hsum_le : A₀ᴴ * A₀ + A₁ᴴ * A₁ ≤ (h₀ ^ 2 + h₁ ^ 2 : ℝ) • (1 : Matrix R R ℂ) := by
    rw [add_smul]
    exact add_le_add (hA_psd A₀ h₀ hh₀ hA₀) (hA_psd A₁ h₁ hh₁ hA₁)
  have hr2 : r ^ 2 * (h₀ ^ 2 + h₁ ^ 2) ≤ 1 / 4 := by
    have hden_pos : 0 < 1 + h₀ ^ 2 + h₁ ^ 2 := by nlinarith [sq_nonneg h₀, sq_nonneg h₁]
    have hr_sq : r ^ 2 = 1 / (4 * (1 + h₀ ^ 2 + h₁ ^ 2)) := by
      simp only [r, thermalHeraldScale, div_pow, one_pow, mul_pow, Real.sq_sqrt hden_pos.le]
      norm_num
    rw [hr_sq]
    rw [one_div_mul_eq_div, div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 4)]
    nlinarith
  have hKK_quarter : K_succᴴ * K_succ ≤ (1 / 4 : ℝ) • (1 : Matrix R R ℂ) := by
    have h1 : K_succᴴ * K_succ ≤ (r ^ 2 * (h₀ ^ 2 + h₁ ^ 2) : ℝ) • (1 : Matrix R R ℂ) := by
      rw [hKK_eq, SemigroupAction.mul_smul]
      have hcast : ((r ^ 2 : ℝ) : ℂ) • (A₀ᴴ * A₀ + A₁ᴴ * A₁) =
          (r ^ 2 : ℝ) • (A₀ᴴ * A₀ + A₁ᴴ * A₁) := rfl
      rw [hcast]
      exact smul_le_smul_of_nonneg_left hsum_le (sq_nonneg r)
    have h2 : (r ^ 2 * (h₀ ^ 2 + h₁ ^ 2) : ℝ) • (1 : Matrix R R ℂ) ≤
        (1 / 4 : ℝ) • (1 : Matrix R R ℂ) := by
      rw [Matrix.le_iff, ← sub_smul]
      exact Matrix.PosSemidef.one.smul (sub_nonneg.mpr hr2)
    exact h1.trans h2
  have hKK_one : K_succᴴ * K_succ ≤ (1 : Matrix R R ℂ) := by
    refine hKK_quarter.trans ?_
    have h1 : (1 / 4 : ℝ) • (1 : Matrix R R ℂ) ≤ (1 : ℝ) • (1 : Matrix R R ℂ) := by
      rw [Matrix.le_iff, ← sub_smul]
      exact Matrix.PosSemidef.one.smul (by norm_num)
    simpa only [one_smul] using h1
  have hM_psd : (1 - K_succᴴ * K_succ).PosSemidef := Matrix.le_iff.mp hKK_one
  have hKfail_herm : (CFC.sqrt (1 - K_succᴴ * K_succ))ᴴ = CFC.sqrt (1 - K_succᴴ * K_succ) :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian.eq
  have hcomp : K_succᴴ * K_succ +
      (CFC.sqrt (1 - K_succᴴ * K_succ))ᴴ * CFC.sqrt (1 - K_succᴴ * K_succ) = 1 := by
    rw [hKfail_herm, CFC.sqrt_mul_sqrt_self _ (Matrix.nonneg_iff_posSemidef.mpr hM_psd)]
    abel
  exact ⟨hKK_quarter, hM_psd, hcomp⟩

/-- Heralded tolerance arithmetic (`app_f.tex:523-524`): for `0 < τ ≤ 1/2` and `0 ≤ d ≤ τ/16`,
`u = 2 d + d^2` satisfies `u < τ / 4` and `u < 1`. -/
theorem thermal_heralded_tolerance_params {τ d : ℝ}
    (hτ0 : 0 < τ) (hτ1 : τ ≤ 1 / 2) (hd0 : 0 ≤ d) (hd1 : d ≤ τ / 16) :
    2 * d + d ^ 2 < τ / 4 ∧ 2 * d + d ^ 2 < 1 := by
  have hd_small : d ≤ 1 / 32 := by linarith
  have hsq : d ^ 2 ≤ d / 32 := by nlinarith
  constructor <;> linarith

/-- Complete heralded arbitrary-reference diamond-norm and post-selected half-trace accuracy theorem
(`prop:thermal` (iii), `app_f.tex:518-528`):
Given any finite body `B`, radiation `R`, external reference `Ref`, outgoing operators `A₀, A₁`,
parameters `h₀, h₁ : ℝ` with nominal scale `r = thermalHeraldScale h₀ h₁ > 0`, encoding map
`E_iso : Matrix (B × R) (Fin 2) ℂ`, fixed decoupled unit vector `χ₀ : EuclideanSpace ℂ (B × R)`
(`‖χ₀‖ = 1`), and ideal decoupled map `V_ideal (i, br) j = if i = j then χ₀ br else 0`:
if the rescaled heralded-plus-encoding map `S = (1/r) • ((I_B ⊗ K_succ) * E_iso)` satisfies
`‖S - V_ideal‖ ≤ d` (`d ≥ 0`) with `u = 2 d + d^2` (note that `thermal_heralded_kraus_complete`
supplies `K_succᴴ * K_succ ≤ (1/4) • 1` and exact CPTP completion whenever `‖Aᵢ‖ ≤ hᵢ` and `hᵢ ≥ 0`):
1. *Diamond-norm (arbitrary-reference trace-norm) error:* for EVERY `X : Matrix (Ref × Fin 2) (Ref × Fin 2) ℂ`,
   `traceNorm (Φ_succ X - (r^2 : ℂ) • X) ≤ r^2 * u * traceNorm X`;
2. *Strictly positive herald probability & normalized output accuracy:* when `u < 1`, for EVERY
   density matrix `ρ` on `Ref × Fin 2` (`ρ.PosSemidef`, `ρ.trace = 1`):
   - `p_succ = (Φ_succ ρ).trace.re` satisfies `0 < r^2 * (1 - u) ≤ p_succ ≤ r^2 * (1 + u)` and
     `(Φ_succ ρ).trace.im = 0`;
   - normalized output `ρ_out = (p_succ⁻¹ : ℂ) • Φ_succ ρ` satisfies
     `traceNorm (ρ_out - ρ) / 2 ≤ u / (1 - u)`. -/
theorem thermal_heralded_diamond_and_postselected_return
    {B R Ref : Type*} [Fintype B] [DecidableEq B] [Fintype R] [DecidableEq R]
    [Fintype Ref] [DecidableEq Ref]
    (h₀ h₁ : ℝ) (A₀ A₁ : Matrix R R ℂ)
    (E_iso : Matrix (B × R) (Fin 2) ℂ)
    (χ₀ : EuclideanSpace ℂ (B × R)) (hχ₀ : ‖χ₀‖ = 1)
    (d : ℝ) (hd : 0 ≤ d)
    (happrox :
      let K_full : Matrix (Fin 2 × (B × R)) (B × R) ℂ :=
        Matrix.of fun ibr br' =>
          if ibr.2.1 = br'.1 then thermalHeraldSuccKraus h₀ h₁ A₀ A₁ (ibr.1, ibr.2.2) br'.2 else 0
      let V_ideal : Matrix (Fin 2 × (B × R)) (Fin 2) ℂ :=
        Matrix.of fun ibr j => if ibr.1 = j then χ₀ ibr.2 else 0
      ‖((thermalHeraldScale h₀ h₁)⁻¹ : ℂ) • (K_full * E_iso) - V_ideal‖ ≤ d) :
    let r := thermalHeraldScale h₀ h₁
    let u := 2 * d + d ^ 2
    let K_full : Matrix (Fin 2 × (B × R)) (B × R) ℂ :=
      Matrix.of fun ibr br' =>
        if ibr.2.1 = br'.1 then thermalHeraldSuccKraus h₀ h₁ A₀ A₁ (ibr.1, ibr.2.2) br'.2 else 0
    -- Heralded success CP map on Ref × Fin 2 (tracing out B × R after applying 1_Ref ⊗ (K_full * E_iso))
    let Φ_succ : Matrix (Ref × Fin 2) (Ref × Fin 2) ℂ → Matrix (Ref × Fin 2) (Ref × Fin 2) ℂ :=
      fun X =>
        let M := ((1 : Matrix Ref Ref ℂ) ⊗ₖ (K_full * E_iso)) * X *
          ((1 : Matrix Ref Ref ℂ) ⊗ₖ (K_full * E_iso))ᴴ
        Matrix.of fun p q => ∑ br : B × R, M (p.1, (p.2, br)) (q.1, (q.2, br))
    (∀ X : Matrix (Ref × Fin 2) (Ref × Fin 2) ℂ,
      traceNorm (Φ_succ X - ((r ^ 2 : ℝ) : ℂ) • X) ≤ r ^ 2 * u * traceNorm X) ∧
    (u < 1 → ∀ ρ : Matrix (Ref × Fin 2) (Ref × Fin 2) ℂ, ρ.PosSemidef → ρ.trace = 1 →
      let p_succ := (Φ_succ ρ).trace.re
      0 < r ^ 2 * (1 - u) ∧
      r ^ 2 * (1 - u) ≤ p_succ ∧
      p_succ ≤ r ^ 2 * (1 + u) ∧
      (Φ_succ ρ).trace.im = 0 ∧
      traceNorm (((p_succ⁻¹ : ℝ) : ℂ) • Φ_succ ρ - ρ) / 2 ≤ u / (1 - u)) := by
  dsimp only
  set r := thermalHeraldScale h₀ h₁
  have hr_pos : 0 < r := thermalHeraldScale_pos h₀ h₁
  set u := 2 * d + d ^ 2
  set K_full : Matrix (Fin 2 × (B × R)) (B × R) ℂ :=
    Matrix.of fun ibr br' =>
      if ibr.2.1 = br'.1 then thermalHeraldSuccKraus h₀ h₁ A₀ A₁ (ibr.1, ibr.2.2) br'.2 else 0
  set V_ideal : Matrix (Fin 2 × (B × R)) (Fin 2) ℂ :=
    Matrix.of fun ibr j => if ibr.1 = j then χ₀ ibr.2 else 0
  set S : Matrix (Fin 2 × (B × R)) (Fin 2) ℂ := ((r⁻¹ : ℝ) : ℂ) • (K_full * E_iso)
  set Δ : Matrix (Fin 2 × (B × R)) (Fin 2) ℂ := S - V_ideal
  -- Rectangular partial-trace Kraus family tracing out B × R from Ref × (Fin 2 × (B × R)) to Ref × Fin 2
  set trBR : KrausFamily (Fin 2 × (B × R)) (Fin 2) (B × R) :=
    { op := fun br => Matrix.of fun i ibr => if ibr.1 = i ∧ ibr.2 = br then 1 else 0
      complete := by
        ext ⟨i₁, br₁⟩ ⟨i₂, br₂⟩
        simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Matrix.of_apply, Matrix.one_apply]
        rw [Finset.sum_eq_single br₁]
        · rw [Finset.sum_eq_single i₁]
          · by_cases h : i₂ = i₁ ∧ br₂ = br₁
            · obtain ⟨rfl, rfl⟩ := h; simp
            · have hne : (i₁, br₁) ≠ (i₂, br₂) := fun heq => by
                cases heq; exact h ⟨rfl, rfl⟩
              simp [h, hne]
          · intro i _ hi; simp [Ne.symm hi]
          · simp
        · intro br _ hbr; simp [Ne.symm hbr]
        · simp }
  -- Helper: Φ_succ X = krausMap (trBR.withReference Ref).op (W X Wᴴ)
  have hΦ_eq_kraus (W : Matrix (Fin 2 × (B × R)) (Fin 2) ℂ)
      (X : Matrix (Ref × Fin 2) (Ref × Fin 2) ℂ) :
      let M := ((1 : Matrix Ref Ref ℂ) ⊗ₖ W) * X * ((1 : Matrix Ref Ref ℂ) ⊗ₖ W)ᴴ
      (Matrix.of fun p q : Ref × Fin 2 => ∑ br : B × R, M (p.1, (p.2, br)) (q.1, (q.2, br))) =
        krausMap (trBR.withReference Ref).op M := by
    intro M
    ext ⟨r₁, i₁⟩ ⟨r₂, i₂⟩
    simp only [Matrix.of_apply, krausMap, Matrix.sum_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply]
    refine Finset.sum_congr rfl fun br _ => ?_
    rcases br with ⟨b, r⟩
    dsimp only [KrausFamily.withReference, trBR]
    simp only [Fintype.sum_prod_type, Matrix.kronecker_apply, Matrix.one_apply, Matrix.of_apply,
      Prod.mk.injEq]
    rw [Finset.sum_eq_single r₂]
    · rw [Finset.sum_eq_single i₂]
      · rw [Finset.sum_eq_single b]
        · rw [Finset.sum_eq_single r]
          · simp only [↓reduceIte, and_self, mul_one, star_one]
            rw [Finset.sum_eq_single r₁]
            · rw [Finset.sum_eq_single i₁]
              · rw [Finset.sum_eq_single b]
                · rw [Finset.sum_eq_single r]
                  · simp
                  · intro r' _ hr'; simp [hr']
                  · simp
                · intro b' _ hb'; simp [hb']
                · simp
              · intro i' _ hi'; simp [hi']
              · simp
            · intro r' _ hr'; simp [Ne.symm hr']
            · simp
          · intro r' _ hr'; simp [hr']
          · simp
        · intro b' _ hb'; simp [hb']
        · simp
      · intro i' _ hi'; simp [hi']
      · simp
    · intro r' _ hr'; simp [Ne.symm hr']
    · simp
  -- Show trBR( (1 ⊗ V_ideal) X (1 ⊗ V_ideal)ᴴ ) = X
  have hideal_trace (X : Matrix (Ref × Fin 2) (Ref × Fin 2) ℂ) :
      krausMap (trBR.withReference Ref).op
        (((1 : Matrix Ref Ref ℂ) ⊗ₖ V_ideal) * X * ((1 : Matrix Ref Ref ℂ) ⊗ₖ V_ideal)ᴴ) = X := by
    rw [← hΦ_eq_kraus V_ideal X]
    have hχ_sq : (∑ br : B × R, χ₀ br * star (χ₀ br)) = 1 := by
      have hsq : ∑ br : B × R, ‖χ₀ br‖ ^ 2 = 1 := by
        have h := EuclideanSpace.norm_sq_eq χ₀; rw [hχ₀, one_pow] at h; simpa using h.symm
      have hC : (∑ br : B × R, χ₀ br * star (χ₀ br)) = ∑ br : B × R, ((‖χ₀ br‖ ^ 2 : ℝ) : ℂ) := by
        refine Finset.sum_congr rfl fun br _ => ?_
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [hC, ← Complex.ofReal_sum, hsq, Complex.ofReal_one]
    ext ⟨r₁, i₁⟩ ⟨r₂, i₂⟩
    simp only [Matrix.of_apply]
    have hterm (br : B × R) :
        (((1 : Matrix Ref Ref ℂ) ⊗ₖ V_ideal) * X * ((1 : Matrix Ref Ref ℂ) ⊗ₖ V_ideal)ᴴ)
          (r₁, (i₁, br)) (r₂, (i₂, br)) =
        X (r₁, i₁) (r₂, i₂) * (χ₀ br * star (χ₀ br)) := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
        Matrix.conjTranspose_apply, Matrix.kronecker_apply, Matrix.one_apply, V_ideal,
        Matrix.of_apply, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single r₂]
      · rw [Finset.sum_eq_single i₂]
        · simp only [↓reduceIte, one_mul]
          rw [Finset.sum_eq_single r₁]
          · rw [Finset.sum_eq_single i₁]
            · simp only [↓reduceIte, one_mul]; ring
            · intro k _ hk; simp [Ne.symm hk]
            · simp
          · intro c _ hc; simp [Ne.symm hc]
          · simp
        · intro j _ hj; simp [Ne.symm hj]
        · simp
      · intro a _ ha; simp [ha]
      · simp
    simp_rw [hterm, ← Finset.mul_sum, hχ_sq, mul_one]
  have hV_iso : V_idealᴴ * V_ideal = 1 := by
    have hχ_sq : (∑ br : B × R, star (χ₀ br) * χ₀ br) = 1 := by
      have hsq : ∑ br : B × R, ‖χ₀ br‖ ^ 2 = 1 := by
        have h := EuclideanSpace.norm_sq_eq χ₀; rw [hχ₀, one_pow] at h; simpa using h.symm
      have hC : (∑ br : B × R, star (χ₀ br) * χ₀ br) = ∑ br : B × R, ((‖χ₀ br‖ ^ 2 : ℝ) : ℂ) := by
        refine Finset.sum_congr rfl fun br _ => ?_
        rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [hC, ← Complex.ofReal_sum, hsq, Complex.ofReal_one]
    ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, V_ideal, Matrix.of_apply,
      Matrix.one_apply]
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single i]
    · by_cases hij : i = j
      · subst hij; simpa [↓reduceIte] using hχ_sq
      · simp [hij]
    · intro k _ hk; simp [hk]
    · simp
  have hV_norm : ‖V_ideal‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
    rw [one_mul]
    change ‖Matrix.toLpLin 2 2 V_ideal x‖ ≤ ‖x‖
    rw [Matrix.toLpLin_apply]
    have hsq : ‖WithLp.toLp 2 (V_ideal *ᵥ x.ofLp)‖ ^ 2 = ‖x‖ ^ 2 := by
      have hinner := isometry_mulVec_inner V_ideal hV_iso x x
      rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at hinner
      exact_mod_cast hinner
    nlinarith [norm_nonneg (WithLp.toLp 2 (V_ideal *ᵥ x.ofLp)), norm_nonneg x]
  -- 1. Diamond-norm bound
  have hdiamond : ∀ X : Matrix (Ref × Fin 2) (Ref × Fin 2) ℂ,
      let M := ((1 : Matrix Ref Ref ℂ) ⊗ₖ (K_full * E_iso)) * X *
        ((1 : Matrix Ref Ref ℂ) ⊗ₖ (K_full * E_iso))ᴴ
      let Φ_X := Matrix.of fun p q : Ref × Fin 2 => ∑ br : B × R, M (p.1, (p.2, br)) (q.1, (q.2, br))
      traceNorm (Φ_X - ((r ^ 2 : ℝ) : ℂ) • X) ≤ r ^ 2 * u * traceNorm X := by
    intro X M Φ_X
    have hKE : K_full * E_iso = (r : ℂ) • (V_ideal + Δ) := by
      simp only [Δ, S, add_sub_cancel, smul_smul]
      rw [← Complex.ofReal_mul, mul_inv_cancel₀ hr_pos.ne', Complex.ofReal_one, one_smul]
    set V_R := (1 : Matrix Ref Ref ℂ) ⊗ₖ V_ideal
    set Δ_R := (1 : Matrix Ref Ref ℂ) ⊗ₖ Δ
    have hM_expand :
        M - ((r ^ 2 : ℝ) : ℂ) • (V_R * X * V_Rᴴ) =
          ((r ^ 2 : ℝ) : ℂ) • (Δ_R * X * V_Rᴴ + V_R * X * Δ_Rᴴ + Δ_R * X * Δ_Rᴴ) := by
      have h1 : (1 : Matrix Ref Ref ℂ) ⊗ₖ (K_full * E_iso) = (r : ℂ) • (V_R + Δ_R) := by
        rw [hKE, Matrix.kronecker_smul, Matrix.kronecker_add]
      have hr2C : star (r : ℂ) * (r : ℂ) = ((r ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.conj_ofReal]; push_cast; ring
      dsimp only [M]
      rw [h1, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
        smul_smul, hr2C]
      rw [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
      simp only [smul_add]
      abel
    have hΦ_diff :
        Φ_X - ((r ^ 2 : ℝ) : ℂ) • X =
          krausMap (trBR.withReference Ref).op
            (((r ^ 2 : ℝ) : ℂ) • (Δ_R * X * V_Rᴴ + V_R * X * Δ_Rᴴ + Δ_R * X * Δ_Rᴴ)) := by
      have h1 : Φ_X = krausMap (trBR.withReference Ref).op M := hΦ_eq_kraus (K_full * E_iso) X
      have h2 : ((r ^ 2 : ℝ) : ℂ) • X =
          krausMap (trBR.withReference Ref).op (((r ^ 2 : ℝ) : ℂ) • (V_R * X * V_Rᴴ)) := by
        conv_lhs => rw [← hideal_trace X]
        unfold krausMap
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun br _ => by
          simp only [Matrix.mul_smul, Matrix.smul_mul]
      rw [h1, h2, ← hM_expand]
      unfold krausMap
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun br _ => by
        rw [Matrix.mul_sub, Matrix.sub_mul]
    rw [hΦ_diff]
    have hGram : (∑ br, ((trBR.withReference Ref).op br)ᴴ * (trBR.withReference Ref).op br) ≤
        (1 : ℝ) • (1 : Matrix (Ref × (Fin 2 × (B × R))) (Ref × (Fin 2 × (B × R))) ℂ) := by
      rw [(trBR.withReference Ref).complete, one_smul]
    have hcontract :
        traceNorm (krausMap (trBR.withReference Ref).op
            (((r ^ 2 : ℝ) : ℂ) • (Δ_R * X * V_Rᴴ + V_R * X * Δ_Rᴴ + Δ_R * X * Δ_Rᴴ))) ≤
        traceNorm (((r ^ 2 : ℝ) : ℂ) • (Δ_R * X * V_Rᴴ + V_R * X * Δ_Rᴴ + Δ_R * X * Δ_Rᴴ)) := by
      simpa only [one_mul] using bohr_rectangular_kraus_trace_norm_bound
        (trBR.withReference Ref).op zero_le_one hGram _
    have hsmul_tn (c : ℝ) (hc : 0 ≤ c) (Y : Matrix (Ref × (Fin 2 × (B × R))) (Ref × (Fin 2 × (B × R))) ℂ) :
        traceNorm ((c : ℂ) • Y) ≤ c * traceNorm Y := by
      obtain ⟨T, hT, ht⟩ := traceNorm_attained ((c : ℂ) • Y)
      rw [← ht, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      exact mul_le_mul_of_nonneg_left
        ((trace_pair_le_traceNorm T Y).trans (mul_le_of_le_one_left (traceNorm_nonneg_all Y) hT)) hc
    have hVR_norm : ‖V_R‖ ≤ 1 :=
      (rect_one_kronecker_opNorm_le V_ideal).trans hV_norm
    have hΔ_le : ‖Δ‖ ≤ d := by
      simpa only [Δ, S, Complex.ofReal_inv] using happrox
    have hΔR_norm : ‖Δ_R‖ ≤ d :=
      (rect_one_kronecker_opNorm_le Δ).trans hΔ_le
    have ht1 : traceNorm (Δ_R * X * V_Rᴴ) ≤ d * traceNorm X := by
      calc
        traceNorm (Δ_R * X * V_Rᴴ) ≤ ‖Δ_R‖ * ‖V_R‖ * traceNorm X := rect_traceNorm_le Δ_R V_R X
        _ ≤ d * 1 * traceNorm X :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul hΔR_norm hVR_norm (norm_nonneg _) hd) (traceNorm_nonneg_all X)
        _ = d * traceNorm X := by rw [mul_one]
    have ht2 : traceNorm (V_R * X * Δ_Rᴴ) ≤ d * traceNorm X := by
      calc
        traceNorm (V_R * X * Δ_Rᴴ) ≤ ‖V_R‖ * ‖Δ_R‖ * traceNorm X := rect_traceNorm_le V_R Δ_R X
        _ ≤ 1 * d * traceNorm X :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul hVR_norm hΔR_norm (norm_nonneg _) zero_le_one) (traceNorm_nonneg_all X)
        _ = d * traceNorm X := by rw [one_mul]
    have ht3 : traceNorm (Δ_R * X * Δ_Rᴴ) ≤ d ^ 2 * traceNorm X := by
      calc
        traceNorm (Δ_R * X * Δ_Rᴴ) ≤ ‖Δ_R‖ * ‖Δ_R‖ * traceNorm X := rect_traceNorm_le Δ_R Δ_R X
        _ ≤ d * d * traceNorm X :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul hΔR_norm hΔR_norm (norm_nonneg _) hd) (traceNorm_nonneg_all X)
        _ = d ^ 2 * traceNorm X := by rw [sq]
    have hsum_tn :
        traceNorm (Δ_R * X * V_Rᴴ + V_R * X * Δ_Rᴴ + Δ_R * X * Δ_Rᴴ) ≤ u * traceNorm X := by
      have h1 := traceNorm_add_le (Δ_R * X * V_Rᴴ + V_R * X * Δ_Rᴴ) (Δ_R * X * Δ_Rᴴ)
      have h2 := traceNorm_add_le (Δ_R * X * V_Rᴴ) (V_R * X * Δ_Rᴴ)
      dsimp only [u]; linarith
    calc
      traceNorm (krausMap (trBR.withReference Ref).op
          (((r ^ 2 : ℝ) : ℂ) • (Δ_R * X * V_Rᴴ + V_R * X * Δ_Rᴴ + Δ_R * X * Δ_Rᴴ)))
        ≤ traceNorm (((r ^ 2 : ℝ) : ℂ) • (Δ_R * X * V_Rᴴ + V_R * X * Δ_Rᴴ + Δ_R * X * Δ_Rᴴ)) := hcontract
      _ ≤ r ^ 2 * traceNorm (Δ_R * X * V_Rᴴ + V_R * X * Δ_Rᴴ + Δ_R * X * Δ_Rᴴ) :=
          hsmul_tn (r ^ 2) (sq_nonneg r) _
      _ ≤ r ^ 2 * (u * traceNorm X) := mul_le_mul_of_nonneg_left hsum_tn (sq_nonneg r)
      _ = r ^ 2 * u * traceNorm X := by ring
  refine ⟨hdiamond, ?_⟩
  -- 2. Herald probability bounds and normalized post-selected half-trace distance
  intro hu1 ρ hρ_psd hρ_tr
  set Φ_ρ : Matrix (Ref × Fin 2) (Ref × Fin 2) ℂ :=
    Matrix.of fun p q => ∑ br : B × R,
      (((1 : Matrix Ref Ref ℂ) ⊗ₖ (K_full * E_iso)) * ρ *
        ((1 : Matrix Ref Ref ℂ) ⊗ₖ (K_full * E_iso))ᴴ) (p.1, (p.2, br)) (q.1, (q.2, br))
  have hρ_tn : traceNorm ρ = 1 := by
    have habs : CFC.abs ρ = ρ := by
      change CFC.sqrt (ρᴴ * ρ) = ρ
      rw [hρ_psd.isHermitian.eq]
      exact CFC.sqrt_mul_self ρ (Matrix.nonneg_iff_posSemidef.mpr hρ_psd)
    unfold traceNorm
    rw [habs, hρ_tr, Complex.one_re]
  have hΦ_psd : Φ_ρ.PosSemidef := by
    have h1 : Φ_ρ = krausMap (trBR.withReference Ref).op
        (((1 : Matrix Ref Ref ℂ) ⊗ₖ (K_full * E_iso)) * ρ *
          ((1 : Matrix Ref Ref ℂ) ⊗ₖ (K_full * E_iso))ᴴ) :=
      hΦ_eq_kraus (K_full * E_iso) ρ
    rw [h1]
    have hbig : (((1 : Matrix Ref Ref ℂ) ⊗ₖ (K_full * E_iso)) * ρ *
        ((1 : Matrix Ref Ref ℂ) ⊗ₖ (K_full * E_iso))ᴴ).PosSemidef :=
      hρ_psd.mul_mul_conjTranspose_same _
    unfold krausMap
    exact Matrix.nonneg_iff_posSemidef.mp
      (Finset.sum_nonneg fun br _ =>
        Matrix.nonneg_iff_posSemidef.mpr (hbig.mul_mul_conjTranspose_same _))
  have hΦ_im : Φ_ρ.trace.im = 0 := (RCLike.nonneg_iff.mp hΦ_psd.trace_nonneg).2
  set p_succ : ℝ := Φ_ρ.trace.re
  have hd_err : traceNorm (Φ_ρ - ((r ^ 2 : ℝ) : ℂ) • ρ) ≤ r ^ 2 * u := by
    simpa only [hρ_tn, mul_one] using hdiamond ρ
  have hp_diff : |p_succ - r ^ 2| ≤ r ^ 2 * u := by
    have htr_diff : (Φ_ρ - ((r ^ 2 : ℝ) : ℂ) • ρ).trace.re = p_succ - r ^ 2 := by
      rw [Matrix.trace_sub, Matrix.trace_smul, hρ_tr, smul_eq_mul, mul_one, Complex.sub_re,
        Complex.ofReal_re]
    have h1 : (Φ_ρ - ((r ^ 2 : ℝ) : ℂ) • ρ).trace.re ≤ traceNorm (Φ_ρ - ((r ^ 2 : ℝ) : ℂ) • ρ) := by
      simpa only [Matrix.one_mul] using
        (trace_pair_le_traceNorm (1 : Matrix (Ref × Fin 2) (Ref × Fin 2) ℂ) _).trans
          (mul_le_of_le_one_left (traceNorm_nonneg_all _)
            (matrix_unitary_norm_le_one (1 : Matrix.unitaryGroup (Ref × Fin 2) ℂ)))
    have h2 : -(Φ_ρ - ((r ^ 2 : ℝ) : ℂ) • ρ).trace.re ≤ traceNorm (Φ_ρ - ((r ^ 2 : ℝ) : ℂ) • ρ) := by
      have hneg : ‖-(1 : Matrix (Ref × Fin 2) (Ref × Fin 2) ℂ)‖ ≤ 1 := by
        rw [norm_neg]; exact matrix_unitary_norm_le_one (1 : Matrix.unitaryGroup (Ref × Fin 2) ℂ)
      have hp := trace_pair_le_traceNorm (-(1 : Matrix (Ref × Fin 2) (Ref × Fin 2) ℂ))
        (Φ_ρ - ((r ^ 2 : ℝ) : ℂ) • ρ)
      simpa only [Matrix.neg_mul, Matrix.one_mul, Matrix.trace_neg, Complex.neg_re] using
        hp.trans (mul_le_of_le_one_left (traceNorm_nonneg_all _) hneg)
    rw [htr_diff] at h1 h2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have h1mu_pos : 0 < 1 - u := sub_pos.mpr hu1
  have hr2_pos : 0 < r ^ 2 := sq_pos_of_pos hr_pos
  have hlb_pos : 0 < r ^ 2 * (1 - u) := mul_pos hr2_pos h1mu_pos
  have hp_lb : r ^ 2 * (1 - u) ≤ p_succ := by
    have := (abs_le.mp hp_diff).1; linarith
  have hp_ub : p_succ ≤ r ^ 2 * (1 + u) := by
    have := (abs_le.mp hp_diff).2; linarith
  have hp_pos : 0 < p_succ := lt_of_lt_of_le hlb_pos hp_lb
  -- Normalized half-trace distance ≤ u / (1 - u)
  have hnorm_dist : traceNorm (((p_succ⁻¹ : ℝ) : ℂ) • Φ_ρ - ρ) / 2 ≤ u / (1 - u) := by
    have hrewrite :
        ((p_succ⁻¹ : ℝ) : ℂ) • Φ_ρ - ρ =
          ((p_succ⁻¹ : ℝ) : ℂ) • ((Φ_ρ - ((r ^ 2 : ℝ) : ℂ) • ρ) +
            (((r ^ 2 - p_succ : ℝ) : ℂ) • ρ)) := by
      have hpC : (p_succ : ℂ) ≠ 0 := by exact_mod_cast hp_pos.ne'
      simp only [smul_add, smul_sub, smul_smul]
      ext i j
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      push_cast
      field_simp [hpC]
      ring
    have hsmul_tn (c : ℝ) (Y : Matrix (Ref × Fin 2) (Ref × Fin 2) ℂ) :
        traceNorm ((c : ℂ) • Y) ≤ |c| * traceNorm Y := by
      obtain ⟨T, hT, ht⟩ := traceNorm_attained ((c : ℂ) • Y)
      rw [← ht, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      by_cases hc : 0 ≤ c
      · rw [abs_of_nonneg hc]
        exact mul_le_mul_of_nonneg_left
          ((trace_pair_le_traceNorm T Y).trans (mul_le_of_le_one_left (traceNorm_nonneg_all Y) hT)) hc
      · push_neg at hc
        rw [abs_of_neg hc]
        have hnegT : ‖-T‖ ≤ 1 := by rw [norm_neg]; exact hT
        have hp := (trace_pair_le_traceNorm (-T) Y).trans
          (mul_le_of_le_one_left (traceNorm_nonneg_all Y) hnegT)
        simp only [Matrix.neg_mul, Matrix.trace_neg, Complex.neg_re] at hp
        have hmul := mul_le_mul_of_nonneg_left hp (by linarith : 0 ≤ -c)
        linarith
    rw [hrewrite]
    have h1 := hsmul_tn p_succ⁻¹ ((Φ_ρ - ((r ^ 2 : ℝ) : ℂ) • ρ) + (((r ^ 2 - p_succ : ℝ) : ℂ) • ρ))
    rw [abs_of_pos (inv_pos.mpr hp_pos)] at h1
    have h2 := traceNorm_add_le (Φ_ρ - ((r ^ 2 : ℝ) : ℂ) • ρ) (((r ^ 2 - p_succ : ℝ) : ℂ) • ρ)
    have h3 : traceNorm (((r ^ 2 - p_succ : ℝ) : ℂ) • ρ) ≤ r ^ 2 * u := by
      calc
        traceNorm (((r ^ 2 - p_succ : ℝ) : ℂ) • ρ)
          ≤ |r ^ 2 - p_succ| * traceNorm ρ := hsmul_tn _ ρ
        _ = |p_succ - r ^ 2| := by rw [abs_sub_comm, hρ_tn, mul_one]
        _ ≤ r ^ 2 * u := hp_diff
    have h4 : traceNorm (((p_succ⁻¹ : ℝ) : ℂ) •
        ((Φ_ρ - ((r ^ 2 : ℝ) : ℂ) • ρ) + (((r ^ 2 - p_succ : ℝ) : ℂ) • ρ))) ≤
        p_succ⁻¹ * (2 * (r ^ 2 * u)) := by
      calc
        _ ≤ p_succ⁻¹ * (traceNorm (Φ_ρ - ((r ^ 2 : ℝ) : ℂ) • ρ) +
              traceNorm (((r ^ 2 - p_succ : ℝ) : ℂ) • ρ)) :=
            h1.trans (mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hp_pos.le))
        _ ≤ p_succ⁻¹ * (r ^ 2 * u + r ^ 2 * u) :=
            mul_le_mul_of_nonneg_left (add_le_add hd_err h3) (inv_nonneg.mpr hp_pos.le)
        _ = p_succ⁻¹ * (2 * (r ^ 2 * u)) := by ring
    have hu_nonneg : 0 ≤ u := by dsimp [u]; positivity
    have h5 : p_succ⁻¹ * (r ^ 2 * u) ≤ u / (1 - u) := by
      rw [inv_mul_eq_div, div_le_div_iff₀ hp_pos h1mu_pos]
      have hmul := mul_le_mul_of_nonneg_right hp_lb hu_nonneg
      linarith
    linarith
  exact ⟨hlb_pos, hp_lb, hp_ub, hΦ_im, hnorm_dist⟩

#print axioms thermal_partitionFn_pos
#print axioms thermal_kms_holomorphic_and_boundary
#print axioms thermal_bath_profile_cg_sq
#print axioms thermal_conserved_block_bath_floor
#print axioms thermal_bosonic_interaction_domination
#print axioms thermal_cooling_and_release_work
#print axioms thermal_duhamel_unitary_bound
#print axioms thermal_duhamel_vector_bound
#print axioms thermal_rank_one_traceNorm_le
#print axioms thermal_pure_state_half_trace_norm_le
#print axioms thermal_constant_vacuum_bell_overlap_quarter
#print axioms thermal_early_bell_overlap_bound
#print axioms thermal_heralded_kraus_complete
#print axioms thermal_heralded_tolerance_params
#print axioms thermal_heralded_diamond_and_postselected_return

end SixBirdsBH.Access.ThermalCoolingHeralded
