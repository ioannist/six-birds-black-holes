import SixBirdsBH.Replica.Gravitational.ReplicaDiskLimit

/-!
# Single-Preparation Coupled Two-JT Disk-Sewing Master Return

Specializes the exact finite-matrix disk-overlap contraction, Klein parity cancellation, and
multi-simplex Dyson limit to the physical graded hopping preparation
`H = H₁ ⊗ 1 + 1 ⊗ H₂ + hopping (grade p₁) T₁ T₂ lam`, `z_t = β/2 + i t`, `Z_12 = Tr(exp(-β H))`,
reusing the accepted nuclear-norm, continuation, entropy, and `F_22` machinery of
`JtDysonAndEnsembleReturn` and `JtCoupledTfdReplica` without duplication:

1. `hoppingOpNormBill` and `hopping_leftFactor_rightFactor_bill`: explicit product operator-norm
   ceiling `w = 2 |lam| ∑_j ‖T₁ j‖ ‖T₂ j‖`.
2. `diskOverlapCycleSum`: canonical multi-simplex disk-overlap cycle sum for arbitrary complex
   evolution parameter `z`, truncation order `K`, and integer replica length `n + 1`.
3. `coupled_hopping_disk_sewing_master_return`: single-preparation master theorem delivering on
   ONE fixed interacting preparation `(H₁, H₂, p₁, p₂, T₁, T₂, lam, β, t, t')`:
   - `1R, 1L` boundary locality in factor `A` via `oppositeTwist`,
   - own interacting partition `Z_12 = Tr(exp(-β H))`, sandwich, and time invariance `Z_12(t') = Z_12(t)`,
   - positive normalized reduced density `ρ_A(t)` with spectral power sums `P(n + 1, t)`,
   - exact Klein-to-raw disk-word expansion (all-odd branches retained) and convergence
     `‖P_trunc(n, K) - P(n + 1, t)‖ ≤ (1 + ε_{K,t})^(2*(n+1)) - 1 → 0`, plus CFH/Hilbert cycle
     separation `(-1)^(n+1) * cfhClosingSign (n+1) = -1` and `(physicalPartialCycle A B (n+1))^(n+1) = 1`,
   - derived nuclear bound `∑ √p_i ≤ L`, continuation on `Re s > 1/2`, derivative `-S(ρ_A)` at `1`,
     entropy bound `0 ≤ S(ρ_A) ≤ 2 log L`, and integer-moment entropy polynomial bound,
   - same-source two-time `F_22(t, t')` with exact `Z_12^{-4}` denominator, explicit 8-overlap
     Klein-to-raw disk-word expansion at `(z_t, z_t')`, and controlled convergence `(1 + ε_K)^8 - 1 → 0`.
4. `coupled_hopping_entropy_poly_disk_word_tendsto`: convergence of `integerEntropyPoly K_deg`
   evaluated on the truncated disk-word real parts (using strictly `m ≥ 1`, no `P(0)`).
-/

noncomputable section

namespace SixBirdsBH.Replica.Gravitational.ReplicaSewing

open Matrix Finset Filter Topology SixBirdsQGGR
open SixBirdsBH.Replica SixBirdsBH.Replica.Gravitational.JtCoupledTfdReplica
open SixBirdsBH.Replica.Gravitational.JtDysonAndEnsembleReturn
open SixBirdsBH.Replica.Gravitational.GradedTfdInteraction
open scoped BigOperators Matrix Kronecker Matrix.Norms.L2Operator

/-! ### Section 1: Single-Preparation Coupled Hopping Disk-Sewing Return -/

section SinglePreparationReturn

/-- Exact operator-norm product bill `w = 2 |lam| ∑_j ‖T₁ j‖ ‖T₂ j‖` for `hopping Γ₁ T₁ T₂ lam`. -/
def hoppingOpNormBill {A B J : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    [Fintype J] (T₁ : J → Matrix A A ℂ) (T₂ : J → Matrix B B ℂ) (lam : ℝ) : ℝ :=
  2 * |lam| * ∑ j : J, ‖T₁ j‖ * ‖T₂ j‖

theorem hoppingOpNormBill_nonneg {A B J : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    [Fintype J] (T₁ : J → Matrix A A ℂ) (T₂ : J → Matrix B B ℂ) (lam : ℝ) :
    0 ≤ hoppingOpNormBill T₁ T₂ lam := by
  unfold hoppingOpNormBill
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ =>
    mul_nonneg (norm_nonneg _) (norm_nonneg _))

theorem hopping_leftFactor_rightFactor_bill {A B J : Type*}
    [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] [Nonempty A] [Nonempty B] [Fintype J]
    (p₁ : A → Bool) (T₁ : J → Matrix A A ℂ) (T₂ : J → Matrix B B ℂ) (lam : ℝ) :
    ∑ i : Bool × J,
      ‖leftFactor (GradedTfdInteraction.grade p₁) T₁ lam i‖ * ‖rightFactor T₂ i‖ ≤
      hoppingOpNormBill T₁ T₂ lam :=
  hopping_bill (gradingUnitary p₁) T₁ T₂ lam (fun j => ‖T₁ j‖) (fun j => ‖T₂ j‖)
    (fun _ => le_rfl) (fun _ => le_rfl)

/-- Canonical `2(n+1)`-fold multi-simplex disk-overlap cycle sum at complex evolution parameter `z`,
truncation order `K`, and integer replica length `n + 1`, evaluated on arbitrary factor-1 and
factor-2 ordered disk-overlap families `(O₁, O₂)`. -/
def diskOverlapCycleSum {J : Type*} [Fintype J]
    (O₁ O₂ : ℂ → ∀ (m n : ℕ), (Fin m → Bool × J) → (Fin n → Bool × J) →
      (Fin m → ℝ) → (Fin n → ℝ) → ℂ)
    (lam : ℝ) (z : ℂ) (K n : ℕ) : ℂ :=
  ∑ k_α : Fin (n + 1) → Fin (K + 1), ∑ k_γ : Fin (n + 1) → Fin (K + 1),
    ∑ w_α : (∀ r : Fin (n + 1), Fin (k_α r).val → Bool × J),
    ∑ w_γ : (∀ r : Fin (n + 1), Fin (k_γ r).val → Bool × J),
      (∏ r : Fin (n + 1), (-z) ^ (k_α r).val * star ((-z) ^ (k_γ r).val)) *
      multiSimplexIntegral (2 * (n + 1)) (slotDegree k_α k_γ) 1 (fun s =>
        ∏ r : Fin (n + 1),
          ((lam : ℂ) ^ ((k_γ r).val + (k_α (finRotate (n + 1) r)).val) *
            O₁ z (k_γ r).val (k_α (finRotate (n + 1) r)).val
              (w_γ r) (w_α (finRotate (n + 1) r))
              (cast (congrArg (fun d => Fin d → ℝ) (slotDegree_odd k_α k_γ r)) (s (cycleOddSlot r)))
              (cast (congrArg (fun d => Fin d → ℝ) (slotDegree_even k_α k_γ (finRotate (n + 1) r)))
                (s (cycleEvenSlot (finRotate (n + 1) r))))) *
          O₂ z (k_γ r).val (k_α r).val (w_γ r) (w_α r)
            (cast (congrArg (fun d => Fin d → ℝ) (slotDegree_odd k_α k_γ r)) (s (cycleOddSlot r)))
            (cast (congrArg (fun d => Fin d → ℝ) (slotDegree_even k_α k_γ r))
              (s (cycleEvenSlot r))))

private lemma hoppingNormSqPos
    {A B J : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    [Nonempty A] [Nonempty B] [Fintype J]
    (p₁ : A → Bool) (H₁ : Matrix A A ℂ) (hH1 : H₁.IsHermitian)
    (H₂ : Matrix B B ℂ) (hH2 : H₂.IsHermitian)
    (T₁ : J → Matrix A A ℂ) (T₂ : J → Matrix B B ℂ) (lam β t : ℝ) (hβ : 0 ≤ β) :
    0 < physicalTFDNormSq (physicalThermalAmplitude
      (coupledFreeHam H₁ H₂ + hopping (GradedTfdInteraction.grade p₁) T₁ T₂ lam) β t) := by
  have hV_prod : (productInteraction (leftFactor (GradedTfdInteraction.grade p₁) T₁ lam)
      (rightFactor T₂)).IsHermitian := by
    rw [hopping_factors]; exact hopping_hermitian (GradedTfdInteraction.grade p₁) T₁ T₂ lam
  have hbill := hopping_leftFactor_rightFactor_bill p₁ T₁ T₂ lam
  have hsand := productInteraction_opNorm_and_sandwich
    (leftFactor (GradedTfdInteraction.grade p₁) T₁ lam) (rightFactor T₂)
    (hoppingOpNormBill T₁ T₂ lam) hV_prod hbill
  have hpos := (jt_tfd_coupled_own_partition_sandwich H₁ hH1 H₂ hH2
    (productInteraction (leftFactor (GradedTfdInteraction.grade p₁) T₁ lam) (rightFactor T₂))
    hV_prod β t (hoppingOpNormBill T₁ T₂ lam) hβ (hoppingOpNormBill_nonneg T₁ T₂ lam)
    hsand.2.1 hsand.2.2).2.2.2.1
  rwa [hopping_factors] at hpos

/-- **Single-Preparation Coupled Two-JT Disk-Sewing Master Return:**
on ONE fixed interacting preparation `(H₁, H₂, p₁, p₂, T₁, T₂, β, lam, t, t')` with
`H = H₁ ⊗ 1 + 1 ⊗ H₂ + hopping (grade p₁) T₁ T₂ lam`, `Z_12 = Tr(exp(-β H))`, and
`w = 2 |lam| ∑_j ‖T₁ j‖ ‖T₂ j‖`, establishes simultaneously:
1. Both physical boundaries `1R, 1L` act in factor `A` under `oppositeTwist p₁ p₂`;
2. Own interacting partition identity `Z_12 = Tr(exp(-β H))`, sandwich
   `exp(-β w) Z₁ Z₂ ≤ Z_12 ≤ exp(β w) Z₁ Z₂`, and time invariance `physicalTFDNormSq K_t' = Z_12`;
3. Positive normalized reduced density `ρ_A(t)` with spectral power sums `P(n + 1, t)`;
4. Exact Klein-to-raw finite-truncation disk-overlap expansion at every `(n, K)` (retaining all-odd
   branches and separating the CFH seam `(-1)^(n+1)` from `S_{A,n+1}^{n+1} = 1`), with sharp
   convergence `‖P_trunc(n, K) - P(n + 1, t)‖ ≤ (1 + ε_{K,t})^(2*(n+1)) - 1 → 0`;
5. Derived nuclear bound `∑ √(p i) ≤ L`, holomorphic replica continuation on `Re s > 1/2`,
   derivative `-S(ρ_A)` at `s = 1`, entropy bound `0 ≤ S(ρ_A) ≤ 2 log L`, and integer-moment
   entropy polynomial `0 ≤ S(ρ_A) - H_{K_deg} ≤ L √(π / K_deg)`;
6. Same-source two-time `F_22(t, t')` with exact `Z_12^{-4}` denominator, explicit 8-overlap
   Klein-to-raw disk-word expansion at `(z_t, z_t')`, and controlled convergence
   `‖F22_trunc K - F22_exact‖ ≤ (1 + ε_K)^8 - 1 → 0`. -/
theorem coupled_hopping_disk_sewing_master_return
    {A B J : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    [Nonempty A] [Nonempty B] [Fintype J]
    (p₁ : A → Bool) (p₂ : B → Bool)
    (H₁ : Matrix A A ℂ) (hH1 : H₁.IsHermitian)
    (hH1_even : IsEvenOp (GradedTfdInteraction.grade p₁) H₁)
    (H₂ : Matrix B B ℂ) (hH2 : H₂.IsHermitian)
    (T₁ : J → Matrix A A ℂ) (hodd : ∀ j, IsOddOp (GradedTfdInteraction.grade p₁) (T₁ j))
    (T₂ : J → Matrix B B ℂ)
    (lam β t t' : ℝ) (hβ : 0 ≤ β) :
    let Γ₁ := GradedTfdInteraction.grade p₁
    let Γ₂ := GradedTfdInteraction.grade p₂
    let H₀ := coupledFreeHam H₁ H₂
    let V₁₂ := hopping Γ₁ T₁ T₂ lam
    let H := H₀ + V₁₂
    let w := hoppingOpNormBill T₁ T₂ lam
    let z_t := Complex.ofReal (β / 2) + Complex.I * (t : ℂ)
    let z_t' := Complex.ofReal (β / 2) + Complex.I * (t' : ℂ)
    let K_t := physicalThermalAmplitude H β t
    let K_t' := physicalThermalAmplitude H β t'
    let hKt_hop : 0 < physicalTFDNormSq K_t := hoppingNormSqPos p₁ H₁ hH1 H₂ hH2 T₁ T₂ lam β t hβ
    let hKt'_hop : 0 < physicalTFDNormSq K_t' := hoppingNormSqPos p₁ H₁ hH1 H₂ hH2 T₁ T₂ lam β t' hβ
    let Z₁ := (NormedSpace.exp (Complex.ofReal (-β) • H₁)).trace.re
    let Z₂ := (NormedSpace.exp (Complex.ofReal (-β) • H₂)).trace.re
    let Z₁₂ := physicalTFDNormSq K_t
    let ρ_A := physicalTFDReducedDensity K_t hKt_hop
    let ρ_A' := physicalTFDReducedDensity K_t' hKt'_hop
    let p := spectralDensityEigenvalues ρ_A
    let L := Real.exp ((‖z_t‖ + β / 2) * w)
    let rawO₁ : ℂ → ∀ (m n : ℕ), (Fin m → Bool × J) → (Fin n → Bool × J) →
        (Fin m → ℝ) → (Fin n → ℝ) → ℂ := fun z m n w₁ w₂ s₁ s₂ =>
      ((heatedWord H₁ (rawLeftEvent T₁) z m w₁ 1 s₁)ᴴ *
        heatedWord H₁ (rawLeftEvent T₁) z n w₂ 1 s₂).trace
    let rawO₂ : ℂ → ∀ (m n : ℕ), (Fin m → Bool × J) → (Fin n → Bool × J) →
        (Fin m → ℝ) → (Fin n → ℝ) → ℂ := fun z m n w₁ w₂ s₁ s₂ =>
      ((heatedWord H₂ (rightFactor T₂) z m w₁ 1 s₁)ᴴ *
        heatedWord H₂ (rightFactor T₂) z n w₂ 1 s₂).trace
    let P_trunc : ℕ → ℕ → ℂ := fun n K =>
      ((Z₁₂ : ℂ)⁻¹) ^ (n + 1) * ((physicalTFDGram (dysonTrunc H₀ V₁₂ z_t K)) ^ (n + 1)).trace
    let eps_t : ℕ → ℝ := fun K =>
      Real.exp (β * w / 2) * ((w * ‖z_t‖) ^ (K + 1) / ((K + 1).factorial : ℝ))
    let F22_exact : ℂ := ((ρ_A.matrix) ^ 2).trace * ((ρ_A'.matrix) ^ 2).trace
    let F22_trunc : ℕ → ℂ := fun K =>
      ((Z₁₂ : ℂ)⁻¹) ^ 4 *
        ((physicalTFDGram (dysonTrunc H₀ V₁₂ z_t K)) ^ 2).trace *
        ((physicalTFDGram (dysonTrunc H₀ V₁₂ z_t' K)) ^ 2).trace
    let eps_22 : ℕ → ℝ := fun K =>
      Real.exp (β * w / 2) * ((w * max ‖z_t‖ ‖z_t'‖) ^ (K + 1) / ((K + 1).factorial : ℝ))
    -- (1) Physical 1L/1R boundary locality in factor A
    (∀ j : J, oppositeTwist p₁ p₂ * Matrix.kroneckerMap (· * ·) (T₁ j) Γ₂ * (oppositeTwist p₁ p₂)ᴴ =
      Matrix.kroneckerMap (· * ·) (Complex.I • (Γ₁ * T₁ j)) (1 : Matrix B B ℂ)) ∧
    oppositeTwist p₁ p₂ * Matrix.kroneckerMap (· * ·) H₁ (1 : Matrix B B ℂ) * (oppositeTwist p₁ p₂)ᴴ =
      Matrix.kroneckerMap (· * ·) H₁ (1 : Matrix B B ℂ) ∧
    -- (2) Own interacting partition & time invariance
    (Z₁₂ : ℂ) = (NormedSpace.exp (Complex.ofReal (-β) • H)).trace ∧
    physicalTFDNormSq K_t' = Z₁₂ ∧
    Real.exp (-β * w) * (Z₁ * Z₂) ≤ Z₁₂ ∧
    Z₁₂ ≤ Real.exp (β * w) * (Z₁ * Z₂) ∧
    -- (3) Positive normalized reduced density & spectrum
    Z₁₂ • ρ_A.matrix = physicalVectorizedCut K_t * (physicalVectorizedCut K_t)ᴴ ∧
    (∀ i : A × A, 0 ≤ p i) ∧
    (∑ i : A × A, p i) = 1 ∧
    -- (4) Exact Klein-to-raw disk-word moment return, convergence, and CFH/Hilbert cycle separation
    (∀ n K : ℕ, P_trunc n K = ((Z₁₂ : ℂ)⁻¹) ^ (n + 1) * diskOverlapCycleSum rawO₁ rawO₂ lam z_t K n) ∧
    (∀ n : ℕ, (spectralPowerSum p (n + 1) : ℂ) = ((ρ_A.matrix) ^ (n + 1)).trace) ∧
    (∀ n K : ℕ, ‖P_trunc n K - (spectralPowerSum p (n + 1) : ℂ)‖ ≤
      (1 + eps_t K) ^ (2 * (n + 1)) - 1) ∧
    (∀ n : ℕ, Tendsto (P_trunc n) atTop (𝓝 (spectralPowerSum p (n + 1) : ℂ))) ∧
    (∀ n : ℕ, (-1 : ℂ) ^ (n + 1) * cfhClosingSign (n + 1) = -1 ∧
      (physicalPartialCycle A B (n + 1)) ^ (n + 1) = 1) ∧
    -- (5) Derived nuclear bound, replica continuation, entropy, and integer-moment entropy polynomial
    (∑ i : A × A, Real.sqrt (p i)) ≤ L ∧
    (∀ s₀ : ℂ, (1 / 2 : ℝ) < s₀.re →
      HasDerivAt (fun s => ∑ i : A × A, replicaTerm (p i) s)
        (∑ i : A × A, replicaDerivTerm (p i) s₀) s₀) ∧
    HasDerivAt (fun s => ∑ i : A × A, replicaTerm (p i) s) (-(vonNeumannEntropy ρ_A.matrix : ℂ)) 1 ∧
    0 ≤ vonNeumannEntropy ρ_A.matrix ∧
    vonNeumannEntropy ρ_A.matrix ≤ 2 * Real.log L ∧
    (∀ K_deg : ℕ, 1 ≤ K_deg →
      0 ≤ vonNeumannEntropy ρ_A.matrix - integerEntropyPoly K_deg (spectralPowerSum p) ∧
      vonNeumannEntropy ρ_A.matrix - integerEntropyPoly K_deg (spectralPowerSum p) ≤
        L * Real.sqrt (Real.pi / (K_deg : ℝ))) ∧
    -- (6) Same-source two-time F_22 with Z_12^{-4}, explicit 8-overlap raw-word expansion & convergence
    (∀ K : ℕ, F22_trunc K = ((Z₁₂ : ℂ)⁻¹) ^ 4 *
      diskOverlapCycleSum rawO₁ rawO₂ lam z_t K 1 *
      diskOverlapCycleSum rawO₁ rawO₂ lam z_t' K 1) ∧
    (∀ K : ℕ, ‖F22_trunc K - F22_exact‖ ≤ (1 + eps_22 K) ^ 8 - 1) ∧
    Tendsto F22_trunc atTop (𝓝 F22_exact) := by
  dsimp only
  set Γ₁ := GradedTfdInteraction.grade p₁
  set Γ₂ := GradedTfdInteraction.grade p₂
  set H₀ := coupledFreeHam H₁ H₂
  set w := hoppingOpNormBill T₁ T₂ lam
  have hw : 0 ≤ w := hoppingOpNormBill_nonneg T₁ T₂ lam
  have hV_prod : (productInteraction (leftFactor Γ₁ T₁ lam) (rightFactor T₂)).IsHermitian := by
    rw [hopping_factors]; exact hopping_hermitian Γ₁ T₁ T₂ lam
  have hbill := hopping_leftFactor_rightFactor_bill p₁ T₁ T₂ lam
  have hV_eq : hopping Γ₁ T₁ T₂ lam = productInteraction (leftFactor Γ₁ T₁ lam) (rightFactor T₂) :=
    (hopping_factors Γ₁ T₁ T₂ lam).symm
  let rawO₁ : ℂ → ∀ (m n : ℕ), (Fin m → Bool × J) → (Fin n → Bool × J) →
      (Fin m → ℝ) → (Fin n → ℝ) → ℂ := fun z m n w₁ w₂ s₁ s₂ =>
    ((heatedWord H₁ (rawLeftEvent T₁) z m w₁ 1 s₁)ᴴ *
      heatedWord H₁ (rawLeftEvent T₁) z n w₂ 1 s₂).trace
  let rawO₂ : ℂ → ∀ (m n : ℕ), (Fin m → Bool × J) → (Fin n → Bool × J) →
      (Fin m → ℝ) → (Fin n → ℝ) → ℂ := fun z m n w₁ w₂ s₁ s₂ =>
    ((heatedWord H₂ (rightFactor T₂) z m w₁ 1 s₁)ᴴ *
      heatedWord H₂ (rightFactor T₂) z n w₂ 1 s₂).trace
  have hraw_any : ∀ (z : ℂ) (K n : ℕ),
      ((physicalTFDGram (dysonTrunc H₀ (hopping Γ₁ T₁ T₂ lam) z K)) ^ (n + 1)).trace =
        diskOverlapCycleSum rawO₁ rawO₂ lam z K n := fun z K n =>
    dysonTrunc_hopping_replicaCycle_raw_overlap_expansion p₁ H₁ hH1_even H₂ T₁ hodd T₂ lam z K n
  have hraw_P : ∀ n K : ℕ,
      ((physicalTFDNormSq (physicalThermalAmplitude (H₀ + hopping Γ₁ T₁ T₂ lam) β t) : ℂ)⁻¹) ^ (n + 1) *
        ((physicalTFDGram (dysonTrunc H₀ (hopping Γ₁ T₁ T₂ lam)
          (Complex.ofReal (β / 2) + Complex.I * (t : ℂ)) K)) ^ (n + 1)).trace =
      ((physicalTFDNormSq (physicalThermalAmplitude (H₀ + hopping Γ₁ T₁ T₂ lam) β t) : ℂ)⁻¹) ^ (n + 1) *
        diskOverlapCycleSum rawO₁ rawO₂ lam (Complex.ofReal (β / 2) + Complex.I * (t : ℂ)) K n :=
    fun n K => congrArg _ (hraw_any _ K n)
  have hraw_F22 : ∀ K : ℕ,
      ((physicalTFDNormSq (physicalThermalAmplitude (H₀ + hopping Γ₁ T₁ T₂ lam) β t) : ℂ)⁻¹) ^ 4 *
        ((physicalTFDGram (dysonTrunc H₀ (hopping Γ₁ T₁ T₂ lam)
          (Complex.ofReal (β / 2) + Complex.I * (t : ℂ)) K)) ^ 2).trace *
        ((physicalTFDGram (dysonTrunc H₀ (hopping Γ₁ T₁ T₂ lam)
          (Complex.ofReal (β / 2) + Complex.I * (t' : ℂ)) K)) ^ 2).trace =
      ((physicalTFDNormSq (physicalThermalAmplitude (H₀ + hopping Γ₁ T₁ T₂ lam) β t) : ℂ)⁻¹) ^ 4 *
        diskOverlapCycleSum rawO₁ rawO₂ lam (Complex.ofReal (β / 2) + Complex.I * (t : ℂ)) K 1 *
        diskOverlapCycleSum rawO₁ rawO₂ lam (Complex.ofReal (β / 2) + Complex.I * (t' : ℂ)) K 1 :=
    fun K => by rw [hraw_any _ K 1, hraw_any _ K 1]
  have hsub : ∀ (V : Matrix (A × B) (A × B) ℂ)
      (hVe : V = productInteraction (leftFactor Γ₁ T₁ lam) (rightFactor T₂))
      (hKtV : 0 < physicalTFDNormSq (physicalThermalAmplitude (H₀ + V) β t))
      (hKt'V : 0 < physicalTFDNormSq (physicalThermalAmplitude (H₀ + V) β t')),
      let K_t := physicalThermalAmplitude (H₀ + V) β t
      let K_t' := physicalThermalAmplitude (H₀ + V) β t'
      let z_t := Complex.ofReal (β / 2) + Complex.I * (t : ℂ)
      let z_t' := Complex.ofReal (β / 2) + Complex.I * (t' : ℂ)
      let Z₁ := (NormedSpace.exp (Complex.ofReal (-β) • H₁)).trace.re
      let Z₂ := (NormedSpace.exp (Complex.ofReal (-β) • H₂)).trace.re
      let Z₁₂ := physicalTFDNormSq K_t
      let ρ_A := physicalTFDReducedDensity K_t hKtV
      let ρ_A' := physicalTFDReducedDensity K_t' hKt'V
      let p := spectralDensityEigenvalues ρ_A
      let L := Real.exp ((‖z_t‖ + β / 2) * w)
      let P_trunc : ℕ → ℕ → ℂ := fun n K =>
        ((Z₁₂ : ℂ)⁻¹) ^ (n + 1) * ((physicalTFDGram (dysonTrunc H₀ V z_t K)) ^ (n + 1)).trace
      let eps_t : ℕ → ℝ := fun K =>
        Real.exp (β * w / 2) * ((w * ‖z_t‖) ^ (K + 1) / ((K + 1).factorial : ℝ))
      let F22_exact : ℂ := ((ρ_A.matrix) ^ 2).trace * ((ρ_A'.matrix) ^ 2).trace
      let F22_trunc : ℕ → ℂ := fun K =>
        ((Z₁₂ : ℂ)⁻¹) ^ 4 *
          ((physicalTFDGram (dysonTrunc H₀ V z_t K)) ^ 2).trace *
          ((physicalTFDGram (dysonTrunc H₀ V z_t' K)) ^ 2).trace
      let eps_22 : ℕ → ℝ := fun K =>
        Real.exp (β * w / 2) * ((w * max ‖z_t‖ ‖z_t'‖) ^ (K + 1) / ((K + 1).factorial : ℝ))
      (Z₁₂ : ℂ) = (NormedSpace.exp (Complex.ofReal (-β) • (H₀ + V))).trace ∧
      physicalTFDNormSq K_t' = Z₁₂ ∧
      Real.exp (-β * w) * (Z₁ * Z₂) ≤ Z₁₂ ∧
      Z₁₂ ≤ Real.exp (β * w) * (Z₁ * Z₂) ∧
      Z₁₂ • ρ_A.matrix = physicalVectorizedCut K_t * (physicalVectorizedCut K_t)ᴴ ∧
      (∀ i : A × A, 0 ≤ p i) ∧
      (∑ i : A × A, p i) = 1 ∧
      (∀ n : ℕ, (spectralPowerSum p (n + 1) : ℂ) = ((ρ_A.matrix) ^ (n + 1)).trace) ∧
      (∀ n K : ℕ, ‖P_trunc n K - (spectralPowerSum p (n + 1) : ℂ)‖ ≤
        (1 + eps_t K) ^ (2 * (n + 1)) - 1) ∧
      (∀ n : ℕ, Tendsto (P_trunc n) atTop (𝓝 (spectralPowerSum p (n + 1) : ℂ))) ∧
      (∑ i : A × A, Real.sqrt (p i)) ≤ L ∧
      (∀ s₀ : ℂ, (1 / 2 : ℝ) < s₀.re →
        HasDerivAt (fun s => ∑ i : A × A, replicaTerm (p i) s)
          (∑ i : A × A, replicaDerivTerm (p i) s₀) s₀) ∧
      HasDerivAt (fun s => ∑ i : A × A, replicaTerm (p i) s) (-(vonNeumannEntropy ρ_A.matrix : ℂ)) 1 ∧
      0 ≤ vonNeumannEntropy ρ_A.matrix ∧
      vonNeumannEntropy ρ_A.matrix ≤ 2 * Real.log L ∧
      (∀ K_deg : ℕ, 1 ≤ K_deg →
        0 ≤ vonNeumannEntropy ρ_A.matrix - integerEntropyPoly K_deg (spectralPowerSum p) ∧
        vonNeumannEntropy ρ_A.matrix - integerEntropyPoly K_deg (spectralPowerSum p) ≤
          L * Real.sqrt (Real.pi / (K_deg : ℝ))) ∧
      (∀ K : ℕ, ‖F22_trunc K - F22_exact‖ ≤ (1 + eps_22 K) ^ 8 - 1) ∧
      Tendsto F22_trunc atTop (𝓝 F22_exact) := by
    intro V hVe hKtV hKt'V
    subst hVe
    have hret := jt_tfd_product_coupled_disk_cycle_entropy_return
      H₁ hH1 H₂ hH2 (leftFactor Γ₁ T₁ lam) (rightFactor T₂) hV_prod β t w hβ hw hbill
    have hH_herm : (H₀ + productInteraction (leftFactor Γ₁ T₁ lam) (rightFactor T₂)).IsHermitian :=
      (coupledFreeHam_isHermitian H₁ hH1 H₂ hH2).add hV_prod
    have hZ12_t' :
        physicalTFDNormSq (physicalThermalAmplitude
          (H₀ + productInteraction (leftFactor Γ₁ T₁ lam) (rightFactor T₂)) β t') =
        physicalTFDNormSq (physicalThermalAmplitude
          (H₀ + productInteraction (leftFactor Γ₁ T₁ lam) (rightFactor T₂)) β t) := by
      apply Complex.ofReal_injective
      rw [physical_thermal_amplitude_gibbs _ hH_herm β t',
        ← physical_thermal_amplitude_gibbs _ hH_herm β t]
    have hF22 := dysonTrunc_f22_error_and_tendsto H₁ hH1 H₂ hH2
      (leftFactor Γ₁ T₁ lam) (rightFactor T₂) hV_prod β t t' w hβ hw hbill
    have hcyc := fun n => dysonTrunc_replicaCycle_error_and_tendsto H₁ hH1 H₂ hH2
      (leftFactor Γ₁ T₁ lam) (rightFactor T₂) hV_prod β t w hβ hw hbill n
    have hpow_complex : ∀ n : ℕ,
        (spectralPowerSum (spectralDensityEigenvalues (physicalTFDReducedDensity _ hKtV)) (n + 1) : ℂ) =
          ((physicalTFDReducedDensity _ hKtV).matrix ^ (n + 1)).trace := by
      intro n
      rw [spectral_density_power_trace (physicalTFDReducedDensity _ hKtV) (n + 1)]
      have hconj : star ((physicalTFDReducedDensity _ hKtV).matrix ^ (n + 1)).trace =
          ((physicalTFDReducedDensity _ hKtV).matrix ^ (n + 1)).trace := by
        rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_pow,
          (physicalTFDReducedDensity _ hKtV).positive.1.eq]
      exact Complex.conj_eq_iff_re.mp hconj
    refine ⟨hret.1, hZ12_t', hret.2.1, hret.2.2.1, hret.2.2.2.1,
      fun i => (physicalTFDReducedDensity _ hKtV).positive.eigenvalues_nonneg i,
      ?_, hpow_complex,
      fun n K => by rw [hpow_complex n]; exact (hcyc n).1 K,
      fun n => by rw [hpow_complex n]; exact (hcyc n).2,
      hret.2.2.2.2.2.1, hret.2.2.2.2.2.2.1, hret.2.2.2.2.2.2.2.1,
      hret.2.2.2.2.2.2.2.2.1, hret.2.2.2.2.2.2.2.2.2.1, hret.2.2.2.2.2.2.2.2.2.2,
      hF22.1, hF22.2⟩
    · have htr1 := spectral_density_power_trace (physicalTFDReducedDensity _ hKtV) 1
      rw [pow_one, (physicalTFDReducedDensity _ hKtV).trace_one, Complex.one_re] at htr1
      simpa [spectralPowerSum] using htr1
  have hs := hsub (hopping Γ₁ T₁ T₂ lam) hV_eq
    (hoppingNormSqPos p₁ H₁ hH1 H₂ hH2 T₁ T₂ lam β t hβ)
    (hoppingNormSqPos p₁ H₁ hH1 H₂ hH2 T₁ T₂ lam β t' hβ)
  exact ⟨fun j => oppositeTwist_odd_left1 p₁ p₂ (hodd j),
    oppositeTwist_even_fixed p₁ p₂ hH1_even,
    hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2.1,
    hraw_P,
    hs.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.1,
    fun n => ⟨cfhClosingSign_ns_composition (n + 1), physicalPartialCycle_pow_eq_one A B n⟩,
    hs.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hs.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hraw_F22,
    hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

/-- **Explicit Integer-Moment Entropy Polynomial Disk-Word Return:**
for any fixed degree `K_deg ≥ 1`, substituting the truncated disk-word real parts
`P_trunc_re K m` (for `1 ≤ m ≤ K_deg + 1`, using NO `P(0)`) into `integerEntropyPoly K_deg`
converges to `integerEntropyPoly K_deg (spectralPowerSum p)` as `K → ∞`, whose exact distance
from `vonNeumannEntropy ρ_A.matrix` is at most `L √(π / K_deg)`. -/
theorem coupled_hopping_entropy_poly_disk_word_tendsto
    {A B J : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    [Nonempty A] [Nonempty B] [Fintype J]
    (p₁ : A → Bool) (p₂ : B → Bool)
    (H₁ : Matrix A A ℂ) (hH1 : H₁.IsHermitian)
    (hH1_even : IsEvenOp (GradedTfdInteraction.grade p₁) H₁)
    (H₂ : Matrix B B ℂ) (hH2 : H₂.IsHermitian)
    (T₁ : J → Matrix A A ℂ) (hodd : ∀ j, IsOddOp (GradedTfdInteraction.grade p₁) (T₁ j))
    (T₂ : J → Matrix B B ℂ)
    (lam β t : ℝ) (hβ : 0 ≤ β) (K_deg : ℕ) (hK_deg : 1 ≤ K_deg) :
    let Γ₁ := GradedTfdInteraction.grade p₁
    let H₀ := coupledFreeHam H₁ H₂
    let V₁₂ := hopping Γ₁ T₁ T₂ lam
    let H := H₀ + V₁₂
    let w := hoppingOpNormBill T₁ T₂ lam
    let z_t := Complex.ofReal (β / 2) + Complex.I * (t : ℂ)
    let K_t := physicalThermalAmplitude H β t
    let hKt_hop : 0 < physicalTFDNormSq K_t := hoppingNormSqPos p₁ H₁ hH1 H₂ hH2 T₁ T₂ lam β t hβ
    let Z₁₂ := physicalTFDNormSq K_t
    let ρ_A := physicalTFDReducedDensity K_t hKt_hop
    let p := spectralDensityEigenvalues ρ_A
    let L := Real.exp ((‖z_t‖ + β / 2) * w)
    let P_trunc_re : ℕ → ℕ → ℝ := fun K m =>
      (((Z₁₂ : ℂ)⁻¹) ^ m * ((physicalTFDGram (dysonTrunc H₀ V₁₂ z_t K)) ^ m).trace).re
    Tendsto (fun K => integerEntropyPoly K_deg (P_trunc_re K)) atTop
      (𝓝 (integerEntropyPoly K_deg (spectralPowerSum p))) ∧
    0 ≤ vonNeumannEntropy ρ_A.matrix - integerEntropyPoly K_deg (spectralPowerSum p) ∧
    vonNeumannEntropy ρ_A.matrix - integerEntropyPoly K_deg (spectralPowerSum p) ≤
      L * Real.sqrt (Real.pi / (K_deg : ℝ)) := by
  dsimp only
  set K_t := physicalThermalAmplitude
    (coupledFreeHam H₁ H₂ + hopping (GradedTfdInteraction.grade p₁) T₁ T₂ lam) β t
  set ρ_A := physicalTFDReducedDensity K_t (hoppingNormSqPos p₁ H₁ hH1 H₂ hH2 T₁ T₂ lam β t hβ)
  have hm := coupled_hopping_disk_sewing_master_return p₁ p₂ H₁ hH1 hH1_even H₂ hH2 T₁ hodd T₂
    lam β t t hβ
  have hP_re : ∀ n : ℕ,
      Tendsto (fun K => (((physicalTFDNormSq K_t : ℂ)⁻¹) ^ (n + 1) *
        ((physicalTFDGram (dysonTrunc (coupledFreeHam H₁ H₂)
          (hopping (GradedTfdInteraction.grade p₁) T₁ T₂ lam)
          (Complex.ofReal (β / 2) + Complex.I * (t : ℂ)) K)) ^ (n + 1)).trace).re)
      atTop (𝓝 (spectralPowerSum (spectralDensityEigenvalues ρ_A) (n + 1))) := by
    intro n
    have ht := hm.2.2.2.2.2.2.2.2.2.2.2.2.1 n
    have hre := Complex.continuous_re.continuousAt.tendsto.comp ht
    simpa only [Function.comp_def, Complex.ofReal_re] using hre
  have hpoly_tendsto :
      Tendsto (fun K => integerEntropyPoly K_deg (fun m =>
          (((physicalTFDNormSq K_t : ℂ)⁻¹) ^ m *
            ((physicalTFDGram (dysonTrunc (coupledFreeHam H₁ H₂)
              (hopping (GradedTfdInteraction.grade p₁) T₁ T₂ lam)
              (Complex.ofReal (β / 2) + Complex.I * (t : ℂ)) K)) ^ m).trace).re))
        atTop (𝓝 (integerEntropyPoly K_deg
          (spectralPowerSum (spectralDensityEigenvalues ρ_A)))) := by
    unfold integerEntropyPoly
    refine tendsto_finset_sum _ fun k _ => ?_
    refine tendsto_const_nhds.mul ?_
    refine tendsto_finset_sum _ fun j _ => ?_
    exact tendsto_const_nhds.mul (hP_re j)
  have hbd := hm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 K_deg hK_deg
  exact ⟨hpoly_tendsto, hbd.1, hbd.2⟩

end SinglePreparationReturn

end SixBirdsBH.Replica.Gravitational.ReplicaSewing
