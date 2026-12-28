import SixBirdsBH.Replica.Gravitational.ReplicaStandardHilbert
import SixBirdsBH.Replica.Gravitational.ReplicaSewingReturn

/-!
# Standard-Form Infinite-Algebra Disk-Sewing Return and Derived Nuclear Continuation

Establishes the continuum standard-form disk-sewing return directly on arbitrary (finite- or
infinite-dimensional) complex Hilbert spaces `H₁, H₂, H₁₂` from individual regulated heated-word
inner products `diskOverlap₁ = ⟪W₁_raw, W₁_raw⟫_ℂ` and `diskOverlap₂ = ⟪W₂, W₂⟫_ℂ`:
1. `GradedHilbertParity` & `graded_word_overlap_eq_raw`: commuting parity and right Klein
   unitaries on `H₁` giving exact Klein-to-raw cancellation for every `(m, n)`.
2. `windowCycle_schmidt_tendsto`: convergence of normalized windowed replica cycles for any
   `HasSum` Schmidt expansion relative to an independent shared Parseval sub-orthonormal pair
   `(e₁, e₂)`, requiring no completeness of `(u, v)` and no kernel-index equality.
3. `CanonicalStandardFormSource`: single-preparation standard-form source at times `t₁, t₂`.
4. `canonical_source_nuclear_sqrt_bound`: derives `∑' √(p j) ≤ L` via finite Schmidt tests.
5. `canonical_source_disk_word_moment_return`, `canonical_source_f22_return`, and
   `canonical_standard_form_disk_sewing_return`: direct `map_multiSimplexIntegral` + dominated
   convergence giving all-`n` moment convergence, same-source `F_22`, holomorphic continuation on
   `Re s > 1/2`, derivative `-S_cont`, Wallis tail, and integer-moment entropy polynomial limits.
-/

noncomputable section

namespace SixBirdsBH.Replica.Gravitational.ReplicaSewing

open Matrix Finset Filter Topology MeasureTheory
open SixBirdsBH.Replica SixBirdsBH.Replica.Gravitational.JtCoupledTfdReplica
open SixBirdsBH.Replica.Gravitational.JtDysonAndEnsembleReturn
open scoped BigOperators Matrix InnerProductSpace

/-! ### Section 1: Graded Standard-Form Parity & Klein-to-Raw Inner-Product Cancellation -/

section GradedHilbert

variable {H₁ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]

/-- Commuting unitary parity automorphism `parity` (`a ↦ Γ₁ a Γ₁`) and right Klein unitary
`kleinRight` (`a ↦ a Γ₁`) on the standard-form Hilbert space `H₁`. -/
structure GradedHilbertParity (H₁ : Type*)
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] where
  parity : H₁ →ₗᵢ[ℂ] H₁
  kleinRight : H₁ →ₗᵢ[ℂ] H₁
  parity_invol : ∀ x : H₁, parity (parity x) = x
  kleinRight_invol : ∀ x : H₁, kleinRight (kleinRight x) = x
  comm : ∀ x : H₁, parity (kleinRight x) = kleinRight (parity x)

private lemma kleinRight_iterate_even (G : GradedHilbertParity H₁) : ∀ k (x : H₁), G.kleinRight^[2 * k] x = x
  | 0, _ => rfl
  | k + 1, x => by rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Function.iterate_succ_apply', Function.iterate_succ_apply', G.kleinRight_invol, kleinRight_iterate_even G k x]

private lemma kleinRight_iterate_smul (G : GradedHilbertParity H₁) : ∀ k (c : ℂ) (x : H₁), G.kleinRight^[k] (c • x) = c • G.kleinRight^[k] x
  | 0, _, _ => rfl
  | k + 1, c, x => by rw [Function.iterate_succ_apply', Function.iterate_succ_apply', kleinRight_iterate_smul G k, G.kleinRight.map_smul]

private lemma norm_kleinRight_iterate (G : GradedHilbertParity H₁) : ∀ k (x : H₁), ‖G.kleinRight^[k] x‖ = ‖x‖
  | 0, _ => rfl
  | k + 1, x => by rw [Function.iterate_succ_apply', G.kleinRight.norm_map, norm_kleinRight_iterate G k x]

private lemma continuous_kleinRight_iterate (G : GradedHilbertParity H₁) : ∀ k, Continuous (fun x : H₁ => G.kleinRight^[k] x)
  | 0 => continuous_id
  | k + 1 => by
      rw [show (fun x : H₁ => G.kleinRight^[k + 1] x) = fun x => G.kleinRight (G.kleinRight^[k] x) from funext fun x => Function.iterate_succ_apply' G.kleinRight k x]
      exact G.kleinRight.continuous.comp (continuous_kleinRight_iterate G k)

private lemma parity_comm_kleinRight_iterate (G : GradedHilbertParity H₁) : ∀ k (x : H₁), G.parity (G.kleinRight^[k] x) = G.kleinRight^[k] (G.parity x)
  | 0, _ => rfl
  | k + 1, x => by rw [Function.iterate_succ_apply', Function.iterate_succ_apply', G.comm, parity_comm_kleinRight_iterate G k x]

/-- **Exact Standard-Form Klein-to-Raw Inner-Product Cancellation:**
for any vectors `x, y ∈ H₁` of definite parities `parity x = (-1)^m • x`, `parity y = (-1)^n • y`,
the Klein-weighted inner product equals `(lam : ℂ)^(m + n) * ⟪x, y⟫_ℂ` for every `(m, n)`. -/
theorem graded_word_overlap_eq_raw (G : GradedHilbertParity H₁) (lam : ℝ)
    {m n : ℕ} {x y : H₁} (hx : G.parity x = ((-1 : ℂ) ^ m) • x) (hy : G.parity y = ((-1 : ℂ) ^ n) • y) :
    ⟪(((lam : ℂ) ^ m * vertexPhase m) • (G.kleinRight^[m] x)), (((lam : ℂ) ^ n * vertexPhase n) • (G.kleinRight^[n] y))⟫_ℂ =
    (lam : ℂ) ^ (m + n) * ⟪x, y⟫_ℂ := by
  have horth_diff : ∀ {u v : H₁}, G.parity u = ((-1 : ℂ) ^ m) • u → G.parity v = ((-1 : ℂ) ^ n) • v → m % 2 ≠ n % 2 → ⟪u, v⟫_ℂ = 0 := by
    intro u v hu hv hne
    have h1 : ⟪u, v⟫_ℂ = ⟪G.parity u, G.parity v⟫_ℂ := (G.parity.inner_map_map u v).symm
    rw [hu, hv, inner_smul_left, inner_smul_right] at h1
    have hpow : ∀ k : ℕ, (-1 : ℂ) ^ k = if k % 2 = 0 then 1 else -1 := fun k => by
      rcases Nat.even_or_odd k with ⟨r, rfl⟩ | ⟨r, rfl⟩
      · simp [show r + r = 2 * r by omega, pow_mul]
      · simp [pow_succ, pow_mul]
    have hsign : (starRingEnd ℂ) ((-1 : ℂ) ^ m) * (-1 : ℂ) ^ n = -1 := by rw [hpow m, hpow n]; split_ifs <;> first | exact absurd (by omega) hne | simp
    have h2 : ⟪u, v⟫_ℂ = -⟪u, v⟫_ℂ := by
      have h1' : ⟪u, v⟫_ℂ = ((starRingEnd ℂ) ((-1 : ℂ) ^ m) * (-1 : ℂ) ^ n) * ⟪u, v⟫_ℂ := by rw [mul_assoc]; exact h1
      rw [hsign] at h1'; linear_combination h1'
    exact (mul_eq_zero.mp (show (2 : ℂ) * ⟪u, v⟫_ℂ = 0 by linear_combination h2)).resolve_left (by norm_num)
  rw [inner_smul_left, inner_smul_right]; by_cases hpar : m % 2 = n % 2
  · have hkr : ⟪G.kleinRight^[m] x, G.kleinRight^[n] y⟫_ℂ = ⟪x, y⟫_ℂ := by
      rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · rcases Nat.even_iff.mpr (by omega : n % 2 = 0) with ⟨l, rfl⟩
        rw [show k + k = 2 * k by omega, show l + l = 2 * l by omega, kleinRight_iterate_even, kleinRight_iterate_even]
      · rcases Nat.odd_iff.mpr (by omega : n % 2 = 1) with ⟨l, rfl⟩
        rw [show 2 * k + 1 = (2 * k).succ from rfl, show 2 * l + 1 = (2 * l).succ from rfl,
          Function.iterate_succ_apply', Function.iterate_succ_apply', kleinRight_iterate_even, kleinRight_iterate_even, G.kleinRight.inner_map_map]
    have hph : (starRingEnd ℂ) (vertexPhase m) * vertexPhase n = 1 := by simpa only [Complex.star_def] using vertexPhase_star_mul_eq_one hpar
    have hlam : (starRingEnd ℂ) ((lam : ℂ) ^ m) * (lam : ℂ) ^ n = (lam : ℂ) ^ (m + n) := by rw [← Complex.ofReal_pow, Complex.conj_ofReal, Complex.ofReal_pow, ← pow_add]
    rw [hkr, map_mul]
    calc ((starRingEnd ℂ) ((lam : ℂ) ^ m) * (starRingEnd ℂ) (vertexPhase m)) * ((lam : ℂ) ^ n * vertexPhase n * ⟪x, y⟫_ℂ)
        = ((starRingEnd ℂ) ((lam : ℂ) ^ m) * (lam : ℂ) ^ n) * ((starRingEnd ℂ) (vertexPhase m) * vertexPhase n) * ⟪x, y⟫_ℂ := by ring
      _ = (lam : ℂ) ^ (m + n) * ⟪x, y⟫_ℂ := by rw [hlam, hph, mul_one]
  · have hkx : G.parity (G.kleinRight^[m] x) = ((-1 : ℂ) ^ m) • (G.kleinRight^[m] x) := by rw [parity_comm_kleinRight_iterate, hx, kleinRight_iterate_smul]
    have hky : G.parity (G.kleinRight^[n] y) = ((-1 : ℂ) ^ n) • (G.kleinRight^[n] y) := by rw [parity_comm_kleinRight_iterate, hy, kleinRight_iterate_smul]
    rw [horth_diff hx hy hpar, horth_diff hkx hky hpar]; simp

end GradedHilbert

/-! ### Section 2: Independent-Basis Schmidt Windowed Cycle Convergence -/

section SchmidtWindowLimit

variable {H₁ H₂ H₁₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
  [NormedAddCommGroup H₁₂] [InnerProductSpace ℂ H₁₂] [CompleteSpace H₁₂]

/-- **Windowed Replica Cycle Limit for General `HasSum` Schmidt States:**
using ANY Parseval sub-orthonormal windowing pair `(e₁, e₂)` decoupled from the sub-orthonormal
Schmidt vectors `(u, v)` (works on every finite- or infinite-dimensional separable Hilbert space,
with no completeness of `(u, v)` and no kernel-index equality), proves that
`((Z₁₂ : ℂ)⁻¹)^(n+1) * windowCycle T (e₁|_M) (e₂|_M) n X → ∑' i, (p i)^(n+1)` as `M → ∞`. -/
theorem windowCycle_schmidt_tendsto
    (T : StandardHilbertTensor H₁ H₂ H₁₂)
    (e₁ : ℕ → H₁) (e₂ : ℕ → H₂) (he₁ : IsSubOrthonormal e₁) (he₂ : IsSubOrthonormal e₂)
    (hparseval₁ : ∀ x y : H₁, HasSum (fun i : ℕ => ⟪x, e₁ i⟫_ℂ * ⟪e₁ i, y⟫_ℂ) ⟪x, y⟫_ℂ)
    (hparseval₂ : ∀ x y : H₂, HasSum (fun j : ℕ => ⟪x, e₂ j⟫_ℂ * ⟪e₂ j, y⟫_ℂ) ⟪x, y⟫_ℂ)
    (u : ℕ → H₁) (v : ℕ → H₂) (p : ℕ → ℝ) (hu : IsSubOrthonormal u) (hv : IsSubOrthonormal v)
    (hp_nn : ∀ k, 0 ≤ p k) (hp_sum : Summable p) (hp_one : ∑' k, p k = 1)
    (huv_unit : ∀ k, 0 < p k → ‖u k‖ = 1 ∧ ‖v k‖ = 1)
    (Z₁₂ : ℝ) (hZ : 0 < Z₁₂) (X : H₁₂)
    (hschmidt : HasSum (fun k : ℕ => (Real.sqrt (Z₁₂ * p k) : ℂ) • T.tensor (u k) (v k)) X)
    (n : ℕ) :
    Tendsto (fun M : ℕ => ((Z₁₂ : ℂ)⁻¹) ^ (n + 1) *
        windowCycle T (fun i : Fin M => e₁ i.val) (fun j : Fin M => e₂ j.val) n X)
      atTop (𝓝 ((∑' i : ℕ, (p i) ^ (n + 1) : ℝ) : ℂ)) := by
  obtain ⟨hX_norm, _, htail⟩ := schmidt_hasSum_norm_and_inner T u v p hu hp_nn hp_sum hp_one huv_unit Z₁₂ hZ X hschmidt
  let fM : ℕ → H₁₂ → ℂ := fun M Y =>
    ((Z₁₂ : ℂ)⁻¹) ^ (n + 1) * windowCycle T (fun i : Fin M => e₁ i.val) (fun j : Fin M => e₂ j.val) n Y
  let XN : ℕ → H₁₂ := fun N => ∑ k ∈ Finset.range N, (Real.sqrt (Z₁₂ * p k) : ℂ) • T.tensor (u k) (v k)
  let LN : ℕ → ℂ := fun N => ((∑ k ∈ Finset.range N, (p k) ^ (n + 1) : ℝ) : ℂ)
  have hXN_tendsto : ∀ N : ℕ, Tendsto (fun M : ℕ => fM M (XN N)) atTop (𝓝 (LN N)) := by
    intro N
    let c : Fin N → ℂ := fun k => (Real.sqrt (Z₁₂ * p k.val) : ℂ)
    have hXN_eq : XN N = ∑ k : Fin N, c k • T.tensor (u k.val) (v k.val) :=
      (Fin.sum_univ_eq_sum_range (fun k => (Real.sqrt (Z₁₂ * p k) : ℂ) • T.tensor (u k) (v k)) N).symm
    have hsep := (separated_windowCycle_expansion_and_tendsto T e₁ e₂ hparseval₁ hparseval₂ c
      (fun k : Fin N => u k.val) (fun k : Fin N => v k.val) n).2
    rw [← hXN_eq] at hsep
    have hSN : (∑ α : Fin (n + 1) → Fin N, ∑ γ : Fin (n + 1) → Fin N,
        (∏ r : Fin (n + 1), c (α r) * star (c (γ r))) *
        ∏ r : Fin (n + 1), ⟪u (γ r).val, u (α (finRotate (n + 1) r)).val⟫_ℂ * ⟪v (γ r).val, v (α r).val⟫_ℂ) =
        (Z₁₂ : ℂ) ^ (n + 1) * LN N := by
      have hdiag_γ : ∀ α : Fin (n + 1) → Fin N,
          (∑ γ : Fin (n + 1) → Fin N, (∏ r : Fin (n + 1), c (α r) * star (c (γ r))) *
            ∏ r : Fin (n + 1), ⟪u (γ r).val, u (α (finRotate (n + 1) r)).val⟫_ℂ * ⟪v (γ r).val, v (α r).val⟫_ℂ) =
          (∏ r : Fin (n + 1), c (α r) * star (c (α r))) *
            ∏ r : Fin (n + 1), ⟪u (α r).val, u (α (finRotate (n + 1) r)).val⟫_ℂ * ⟪v (α r).val, v (α r).val⟫_ℂ := fun α =>
        Finset.sum_eq_single α (fun γ _ hγα => by
          have ⟨r, hr⟩ : ∃ r, γ r ≠ α r := Function.ne_iff.mp hγα
          have h0 : ∏ r : Fin (n + 1), ⟪u (γ r).val, u (α (finRotate (n + 1) r)).val⟫_ℂ * ⟪v (γ r).val, v (α r).val⟫_ℂ = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ r) (by rw [hv.2 (Fin.val_ne_of_ne hr), mul_zero])
          rw [h0, mul_zero])
          (fun h => absurd (Finset.mem_univ α) h)
      simp_rw [hdiag_γ]
      let constF : Fin N → (Fin (n + 1) → Fin N) := fun k _ => k
      have hsub : (∑ α : Fin (n + 1) → Fin N, (∏ r : Fin (n + 1), c (α r) * star (c (α r))) *
            ∏ r : Fin (n + 1), ⟪u (α r).val, u (α (finRotate (n + 1) r)).val⟫_ℂ * ⟪v (α r).val, v (α r).val⟫_ℂ) =
          ∑ α ∈ Finset.univ.image constF, (∏ r : Fin (n + 1), c (α r) * star (c (α r))) *
            ∏ r : Fin (n + 1), ⟪u (α r).val, u (α (finRotate (n + 1) r)).val⟫_ℂ * ⟪v (α r).val, v (α r).val⟫_ℂ :=
        (Finset.sum_subset (Finset.subset_univ _) fun α _ hα => by
          have ⟨r, hr⟩ : ∃ r : Fin (n + 1), α r ≠ α (finRotate (n + 1) r) := by
            by_contra h; push_neg at h
            have hconst : ∀ (k : ℕ) (hk : k < n + 1), α ⟨k, hk⟩ = α 0 := by
              intro k; induction k with
              | zero => intro _; rfl
              | succ k ih =>
                intro hk
                have hstep : finRotate (n + 1) ⟨k, by omega⟩ = ⟨k + 1, hk⟩ :=
                  finRotate_of_lt (show (⟨k, by omega⟩ : Fin (n + 1)).val < n by dsimp; omega)
                rw [← hstep, ← h ⟨k, by omega⟩, ih (by omega)]
            exact hα (Finset.mem_image.mpr ⟨α 0, Finset.mem_univ _, funext fun r => (hconst r.val r.isLt).symm⟩)
          have h0 : ∏ r : Fin (n + 1), ⟪u (α r).val, u (α (finRotate (n + 1) r)).val⟫_ℂ * ⟪v (α r).val, v (α r).val⟫_ℂ = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ r) (by rw [hu.2 (Fin.val_ne_of_ne hr), zero_mul])
          rw [h0, mul_zero]).symm
      rw [hsub, Finset.sum_image (fun _ _ _ _ h => congrFun h 0), show LN N = ((∑ k ∈ Finset.range N, (p k) ^ (n + 1) : ℝ) : ℂ) from rfl,
        Complex.ofReal_sum, Finset.mul_sum,
        ← Fin.sum_univ_eq_sum_range (fun k => (Z₁₂ : ℂ) ^ (n + 1) * ((p k ^ (n + 1) : ℝ) : ℂ)) N]
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp only [constF, c]
      by_cases hpk : p k.val = 0
      · simp [hpk]
      · have hp_pos : 0 < p k.val := lt_of_le_of_ne (hp_nn k.val) (Ne.symm hpk)
        have h1 : ⟪u k.val, u k.val⟫_ℂ = 1 := by simp [inner_self_eq_norm_sq_to_K, (huv_unit k.val hp_pos).1]
        have h2 : ⟪v k.val, v k.val⟫_ℂ = 1 := by simp [inner_self_eq_norm_sq_to_K, (huv_unit k.val hp_pos).2]
        have hcsq : (Real.sqrt (Z₁₂ * p k.val) : ℂ) * star (Real.sqrt (Z₁₂ * p k.val) : ℂ) = (Z₁₂ : ℂ) * (p k.val : ℂ) := by
          rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt (mul_nonneg hZ.le (hp_nn k.val)),
            Complex.ofReal_mul]
        simp only [h1, h2, mul_one, hcsq, Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow, Complex.ofReal_pow, one_pow]
    have hcancel : ((Z₁₂ : ℂ)⁻¹) ^ (n + 1) * ((Z₁₂ : ℂ) ^ (n + 1) * LN N) = LN N := by
      rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hZ.ne'), one_pow, one_mul]
    rw [hSN] at hsep
    simpa only [fM, hcancel] using (tendsto_const_nhds (x := ((Z₁₂ : ℂ)⁻¹) ^ (n + 1))).mul hsep
  have hp_le : ∀ k, p k ≤ 1 := fun k => by rw [← hp_one]; exact hp_sum.le_tsum k fun j _ => hp_nn j
  have hpow_sum : Summable (fun k : ℕ => (p k) ^ (n + 1)) :=
    Summable.of_nonneg_of_le (fun k => pow_nonneg (hp_nn k) _)
      (fun k => (pow_le_pow_of_le_one (hp_nn k) (hp_le k) (Nat.succ_pos n)).trans (by simp)) hp_sum
  have hpow_lim : Tendsto LN atTop (𝓝 ((∑' i : ℕ, (p i) ^ (n + 1) : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp hpow_sum.hasSum.tendsto_sum_nat
  let δ : ℕ → ℝ := fun N => Real.sqrt (1 - ∑ k ∈ Finset.range N, p k)
  have hδ_lim : Tendsto (fun N : ℕ => (1 + δ N) ^ (2 * (n + 1)) - 1) atTop (𝓝 0) := by
    have hp1 : Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, p k) atTop (𝓝 1) := by
      rw [← hp_one]; exact hp_sum.hasSum.tendsto_sum_nat
    have h1 : Tendsto (fun N : ℕ => 1 - ∑ k ∈ Finset.range N, p k) atTop (𝓝 0) := by
      simpa only [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub hp1
    have h2 : Tendsto δ atTop (𝓝 0) := by simpa only [Real.sqrt_zero] using Real.continuous_sqrt.continuousAt.tendsto.comp h1
    simpa using (((tendsto_const_nhds (x := (1 : ℝ))).add h2).pow (2 * (n + 1))).sub (tendsto_const_nhds (x := (1 : ℝ)))
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hδ_lim) (ε / 3) (by linarith)
  obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp hpow_lim) (ε / 3) (by linarith)
  set N := max N₁ N₂
  obtain ⟨M₀, hM₀⟩ := (Metric.tendsto_atTop.mp (hXN_tendsto N)) (ε / 3) (by linarith)
  refine ⟨M₀, fun M hM => ?_⟩
  have hrem_nn : 0 ≤ 1 - ∑ k ∈ Finset.range N, p k := sub_nonneg.mpr (by rw [← hp_one]; exact hp_sum.sum_le_tsum _ fun j _ => hp_nn j)
  have hdiff_N : ‖X - XN N‖ ≤ Real.sqrt Z₁₂ * δ N := by
    have hsq : ‖X - XN N‖ ^ 2 = (Real.sqrt Z₁₂ * δ N) ^ 2 := by rw [htail N, mul_pow, Real.sq_sqrt hZ.le, Real.sq_sqrt hrem_nn]
    nlinarith [hsq, norm_nonneg (X - XN N), mul_nonneg (Real.sqrt_nonneg Z₁₂) (Real.sqrt_nonneg (1 - ∑ k ∈ Finset.range N, p k))]
  have htrunc := windowCycle_truncation_error T (he₁.comp (Fin.val : Fin M → ℕ) Fin.val_injective)
    (he₂.comp (Fin.val : Fin M → ℕ) Fin.val_injective) n Z₁₂ (δ N) hZ (Real.sqrt_nonneg _) X (XN N) hX_norm.le hdiff_N
  have h1 : dist (fM M X) (fM M (XN N)) < ε / 3 := by
    rw [dist_eq_norm, norm_sub_rev]
    have hδN := hN₁ N (le_max_left _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (sub_nonneg.mpr (one_le_pow₀ (by linarith [Real.sqrt_nonneg (1 - ∑ k ∈ Finset.range N, p k)])))] at hδN
    exact lt_of_le_of_lt htrunc hδN
  have h2 : dist (fM M (XN N)) (LN N) < ε / 3 := hM₀ M hM
  have h3 : dist (LN N) ((∑' i : ℕ, (p i) ^ (n + 1) : ℝ) : ℂ) < ε / 3 := hN₂ N (le_max_right _ _)
  have h12 : dist (fM M (XN N)) ((∑' i : ℕ, (p i) ^ (n + 1) : ℝ) : ℂ) < ε / 3 + ε / 3 :=
    (dist_triangle _ (LN N) _).trans_lt (add_lt_add h2 h3)
  exact (dist_triangle _ (fM M (XN N)) _).trans_lt ((add_lt_add h1 h12).trans_eq (by ring))

end SchmidtWindowLimit

/-! ### Section 3: Standard-Form Infinite-Algebra Source Interface -/

section StandardFormSource

/-- **Canonical Standard-Form Infinite-Algebra Source:**
packages ONE fixed interacting two-JT standard-form preparation on arbitrary separable (finite- or
infinite-dimensional) complex Hilbert spaces `(H₁, H₂, H₁₂)` with ONE shared Parseval
sub-orthonormal pair `(e₁, e₂)`, individual regulated heated-word inner-product disk overlaps
`diskOverlap₁ = ⟪W₁_raw, W₁_raw⟫_ℂ` and `diskOverlap₂ = ⟪W₂, W₂⟫_ℂ`, local tracial Hölder bounds,
infinite-algebra Duhamel complex-cap remainders at two times `t₁, t₂`, and textbook `HasSum`
Schmidt expansions (requiring no completeness of `(u, v)` and no kernel-index equality). -/
structure CanonicalStandardFormSource
    (H₁ H₂ H₁₂ J : Type*)
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    [NormedAddCommGroup H₁₂] [InnerProductSpace ℂ H₁₂] [CompleteSpace H₁₂]
    [Fintype J] where
  T : StandardHilbertTensor H₁ H₂ H₁₂
  G₁ : GradedHilbertParity H₁
  e₁ : ℕ → H₁
  e₂ : ℕ → H₂
  he₁ : IsSubOrthonormal e₁
  he₂ : IsSubOrthonormal e₂
  hparseval₁ : ∀ x y : H₁, HasSum (fun i : ℕ => ⟪x, e₁ i⟫_ℂ * ⟪e₁ i, y⟫_ℂ) ⟪x, y⟫_ℂ
  hparseval₂ : ∀ x y : H₂, HasSum (fun j : ℕ => ⟪x, e₂ j⟫_ℂ * ⟪e₂ j, y⟫_ℂ) ⟪x, y⟫_ℂ
  β : ℝ
  t₁ : ℝ
  t₂ : ℝ
  lam : ℝ
  a₁ : ℝ
  a₂ : ℝ
  Z₁ : ℝ
  Z₂ : ℝ
  Z₁₂ : ℝ
  hβ : 0 ≤ β
  ha₁ : 0 < a₁
  ha₂ : 0 < a₂
  hZ₁ : 0 < Z₁
  hZ₂ : 0 < Z₂
  hZ₁₂ : 0 < Z₁₂
  m₁ : J → ℝ
  m₂ : J → ℝ
  hm₁ : ∀ j, 0 ≤ m₁ j
  hm₂ : ∀ j, 0 ≤ m₂ j
  hpart_lb : Real.exp (-β * (2 * |lam| * ∑ j : J, m₁ j * m₂ j)) * (Z₁ * Z₂) ≤ Z₁₂
  hpart_ub : Z₁₂ ≤ Real.exp (β * (2 * |lam| * ∑ j : J, m₁ j * m₂ j)) * (Z₁ * Z₂)
  W₁_raw : ℂ → ∀ k : ℕ, (Fin k → Bool × J) → (Fin k → ℝ) → H₁
  W₂ : ℂ → ∀ k : ℕ, (Fin k → Bool × J) → (Fin k → ℝ) → H₂
  hW₁_cont : ∀ z, z = Complex.ofReal (β / 2) + Complex.I * (t₁ : ℂ) ∨ z = Complex.ofReal (β / 2) + Complex.I * (t₂ : ℂ) → ∀ k w, Continuous (W₁_raw z k w)
  hW₂_cont : ∀ z, z = Complex.ofReal (β / 2) + Complex.I * (t₁ : ℂ) ∨ z = Complex.ofReal (β / 2) + Complex.I * (t₂ : ℂ) → ∀ k w, Continuous (W₂ z k w)
  hW₁_parity : ∀ z, z = Complex.ofReal (β / 2) + Complex.I * (t₁ : ℂ) ∨ z = Complex.ofReal (β / 2) + Complex.I * (t₂ : ℂ) → ∀ k w s, G₁.parity (W₁_raw z k w s) = ((-1 : ℂ) ^ k) • W₁_raw z k w s
  hW₁_vac : ∀ z, z = Complex.ofReal (β / 2) + Complex.I * (t₁ : ℂ) ∨ z = Complex.ofReal (β / 2) + Complex.I * (t₂ : ℂ) → ‖W₁_raw z 0 Fin.elim0 Fin.elim0‖ ^ 2 = Z₁
  hW₂_vac : ∀ z, z = Complex.ofReal (β / 2) + Complex.I * (t₁ : ℂ) ∨ z = Complex.ofReal (β / 2) + Complex.I * (t₂ : ℂ) → ‖W₂ z 0 Fin.elim0 Fin.elim0‖ ^ 2 = Z₂
  hW₁_holder : ∀ z, z = Complex.ofReal (β / 2) + Complex.I * (t₁ : ℂ) ∨ z = Complex.ofReal (β / 2) + Complex.I * (t₂ : ℂ) → ∀ k w s, IsSimplexPoint k 1 s → ‖W₁_raw z k w s‖ ≤ Real.sqrt Z₁ * ∏ r : Fin k, m₁ (w r).2
  hW₂_holder : ∀ z, z = Complex.ofReal (β / 2) + Complex.I * (t₁ : ℂ) ∨ z = Complex.ofReal (β / 2) + Complex.I * (t₂ : ℂ) → ∀ k w s, IsSimplexPoint k 1 s → ‖W₂ z k w s‖ ≤ Real.sqrt Z₂ * ∏ r : Fin k, m₂ (w r).2
  diskOverlap₁ : ℂ → ∀ (m n : ℕ), (Fin m → Bool × J) → (Fin n → Bool × J) → (Fin m → ℝ) → (Fin n → ℝ) → ℂ
  diskOverlap₂ : ℂ → ∀ (m n : ℕ), (Fin m → Bool × J) → (Fin n → Bool × J) → (Fin m → ℝ) → (Fin n → ℝ) → ℂ
  hdisk₁ : ∀ z, z = Complex.ofReal (β / 2) + Complex.I * (t₁ : ℂ) ∨ z = Complex.ofReal (β / 2) + Complex.I * (t₂ : ℂ) → ∀ m n w₁ w₂ s₁ s₂, diskOverlap₁ z m n w₁ w₂ s₁ s₂ = ⟪W₁_raw z m w₁ s₁, W₁_raw z n w₂ s₂⟫_ℂ
  hdisk₂ : ∀ z, z = Complex.ofReal (β / 2) + Complex.I * (t₁ : ℂ) ∨ z = Complex.ofReal (β / 2) + Complex.I * (t₂ : ℂ) → ∀ m n w₁ w₂ s₁ s₂, diskOverlap₂ z m n w₁ w₂ s₁ s₂ = ⟪W₂ z m w₁ s₁, W₂ z n w₂ s₂⟫_ℂ
  X₁ : H₁₂
  X₂ : H₁₂
  hX₁_dyson : ∀ K : ℕ,
    ‖X₁ - ∑ k ∈ Finset.range (K + 1), ∑ w : Fin k → Bool × J,
      iteratedSimplexIntegral k 1 (fun s => (-(Complex.ofReal (β / 2) + Complex.I * (t₁ : ℂ))) ^ k •
        T.tensor (((lam : ℂ) ^ k * vertexPhase k) • G₁.kleinRight^[k] (W₁_raw (Complex.ofReal (β / 2) + Complex.I * (t₁ : ℂ)) k w s))
          (W₂ (Complex.ofReal (β / 2) + Complex.I * (t₁ : ℂ)) k w s))‖ ≤
    Real.sqrt Z₁₂ * (Real.exp (β * (2 * |lam| * ∑ j : J, m₁ j * m₂ j) / 2) *
      (((2 * |lam| * ∑ j : J, m₁ j * m₂ j) * ‖Complex.ofReal (β / 2) + Complex.I * (t₁ : ℂ)‖) ^ (K + 1) / ((K + 1).factorial : ℝ)))
  hX₂_dyson : ∀ K : ℕ,
    ‖X₂ - ∑ k ∈ Finset.range (K + 1), ∑ w : Fin k → Bool × J,
      iteratedSimplexIntegral k 1 (fun s => (-(Complex.ofReal (β / 2) + Complex.I * (t₂ : ℂ))) ^ k •
        T.tensor (((lam : ℂ) ^ k * vertexPhase k) • G₁.kleinRight^[k] (W₁_raw (Complex.ofReal (β / 2) + Complex.I * (t₂ : ℂ)) k w s))
          (W₂ (Complex.ofReal (β / 2) + Complex.I * (t₂ : ℂ)) k w s))‖ ≤
    Real.sqrt Z₁₂ * (Real.exp (β * (2 * |lam| * ∑ j : J, m₁ j * m₂ j) / 2) *
      (((2 * |lam| * ∑ j : J, m₁ j * m₂ j) * ‖Complex.ofReal (β / 2) + Complex.I * (t₂ : ℂ)‖) ^ (K + 1) / ((K + 1).factorial : ℝ)))
  u₁ : ℕ → H₁
  u₂ : ℕ → H₁
  v₁ : ℕ → H₂
  v₂ : ℕ → H₂
  p₁ : ℕ → ℝ
  p₂ : ℕ → ℝ
  hu₁ : IsSubOrthonormal u₁
  hv₁ : IsSubOrthonormal v₁
  huv₁_unit : ∀ k, 0 < p₁ k → ‖u₁ k‖ = 1 ∧ ‖v₁ k‖ = 1
  hp₁_nn : ∀ i, 0 ≤ p₁ i
  hp₁_sum : Summable p₁
  hp₁_one : ∑' i, p₁ i = 1
  hschmidt₁ : HasSum (fun k : ℕ => (Real.sqrt (Z₁₂ * p₁ k) : ℂ) • T.tensor (u₁ k) (v₁ k)) X₁
  hu₂ : IsSubOrthonormal u₂
  hv₂ : IsSubOrthonormal v₂
  huv₂_unit : ∀ k, 0 < p₂ k → ‖u₂ k‖ = 1 ∧ ‖v₂ k‖ = 1
  hp₂_nn : ∀ i, 0 ≤ p₂ i
  hp₂_sum : Summable p₂
  hp₂_one : ∑' i, p₂ i = 1
  hschmidt₂ : HasSum (fun k : ℕ => (Real.sqrt (Z₁₂ * p₂ k) : ℂ) • T.tensor (u₂ k) (v₂ k)) X₂

variable {H₁ H₂ H₁₂ J : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
  [NormedAddCommGroup H₁₂] [InnerProductSpace ℂ H₁₂] [CompleteSpace H₁₂]
  [Fintype J]

/-- Coupling product ceiling `w = 2 |lam| ∑ j, m₁ j * m₂ j`. -/
def sourceBill (S : CanonicalStandardFormSource H₁ H₂ H₁₂ J) : ℝ :=
  2 * |S.lam| * ∑ j : J, S.m₁ j * S.m₂ j

lemma sourceBill_nonneg (S : CanonicalStandardFormSource H₁ H₂ H₁₂ J) : 0 ≤ sourceBill S :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => mul_nonneg (S.hm₁ j) (S.hm₂ j))

/-- Standard-form Klein-weighted factor-1 heated word vector. -/
def sourceKleinWord₁ (S : CanonicalStandardFormSource H₁ H₂ H₁₂ J)
    (z : ℂ) (k : ℕ) (w : Fin k → Bool × J) (s : Fin k → ℝ) : H₁ :=
  ((S.lam : ℂ) ^ k * vertexPhase k) • S.G₁.kleinRight^[k] (S.W₁_raw z k w s)

/-- Single-word Dyson integrand vector in `H₁₂`. -/
def sourceDysonWordVec (S : CanonicalStandardFormSource H₁ H₂ H₁₂ J)
    (z : ℂ) (k : ℕ) (w : Fin k → Bool × J) (s : Fin k → ℝ) : H₁₂ :=
  (-z) ^ k • S.T.tensor (sourceKleinWord₁ S z k w s) (S.W₂ z k w s)

/-- Order-`K` standard-form Dyson truncation vector in `H₁₂`. -/
def sourceDysonTruncVec (S : CanonicalStandardFormSource H₁ H₂ H₁₂ J) (z : ℂ) (K : ℕ) : H₁₂ :=
  ∑ k ∈ Finset.range (K + 1), ∑ w : Fin k → Bool × J,
    iteratedSimplexIntegral k 1 (sourceDysonWordVec S z k w)

private lemma continuous_sourceKleinWord₁ (S : CanonicalStandardFormSource H₁ H₂ H₁₂ J)
    {z : ℂ} (hz : z = Complex.ofReal (S.β / 2) + Complex.I * (S.t₁ : ℂ) ∨
      z = Complex.ofReal (S.β / 2) + Complex.I * (S.t₂ : ℂ))
    (k : ℕ) (w : Fin k → Bool × J) : Continuous (sourceKleinWord₁ S z k w) :=
  continuous_const.smul ((continuous_kleinRight_iterate S.G₁ k).comp (S.hW₁_cont z hz k w))

private lemma continuous_sourceDysonWordVec (S : CanonicalStandardFormSource H₁ H₂ H₁₂ J)
    {z : ℂ} (hz : z = Complex.ofReal (S.β / 2) + Complex.I * (S.t₁ : ℂ) ∨
      z = Complex.ofReal (S.β / 2) + Complex.I * (S.t₂ : ℂ))
    (k : ℕ) (w : Fin k → Bool × J) : Continuous (sourceDysonWordVec S z k w) :=
  continuous_const.smul (S.T.tensor.isBoundedBilinearMap.continuous.comp
    ((continuous_sourceKleinWord₁ S hz k w).prodMk (S.hW₂_cont z hz k w)))

private lemma norm_sourceKleinWord₁_le (S : CanonicalStandardFormSource H₁ H₂ H₁₂ J)
    {z : ℂ} (hz : z = Complex.ofReal (S.β / 2) + Complex.I * (S.t₁ : ℂ) ∨
      z = Complex.ofReal (S.β / 2) + Complex.I * (S.t₂ : ℂ))
    (k : ℕ) (w : Fin k → Bool × J) (s : Fin k → ℝ) (hs : IsSimplexPoint k 1 s) :
    ‖sourceKleinWord₁ S z k w s‖ ≤ |S.lam| ^ k * (Real.sqrt S.Z₁ * ∏ r : Fin k, S.m₁ (w r).2) := by
  unfold sourceKleinWord₁
  rw [norm_smul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, vertexPhase_norm, mul_one, norm_kleinRight_iterate]
  exact mul_le_mul_of_nonneg_left (S.hW₁_holder z hz k w s hs) (by positivity)

private lemma sum_word_bill_eq (S : CanonicalStandardFormSource H₁ H₂ H₁₂ J) (k : ℕ) :
    (∑ w : Fin k → Bool × J,
      |S.lam| ^ k * ((∏ r : Fin k, S.m₁ (w r).2) * (∏ r : Fin k, S.m₂ (w r).2))) =
    (sourceBill S) ^ k := by
  have h1 : ∀ w : Fin k → Bool × J, |S.lam| ^ k * ((∏ r : Fin k, S.m₁ (w r).2) * (∏ r : Fin k, S.m₂ (w r).2)) =
      ∏ r : Fin k, |S.lam| * (S.m₁ (w r).2 * S.m₂ (w r).2) := fun w => by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Finset.prod_mul_distrib]
  simp_rw [h1]
  rw [← Fintype.prod_sum (fun (_ : Fin k) (b : Bool × J) => |S.lam| * (S.m₁ b.2 * S.m₂ b.2)),
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1; rw [Fintype.sum_prod_type, Fintype.sum_bool]; simp only [sourceBill, ← Finset.mul_sum]; ring

private lemma multiSimplexIntegral_const_mul :
    ∀ (m : ℕ) (k : Fin m → ℕ) (u : ℝ) (c : ℂ) (f : (∀ j : Fin m, Fin (k j) → ℝ) → ℂ),
      Continuous f →
      c * multiSimplexIntegral m k u f = multiSimplexIntegral m k u (fun s => c * f s)
  | 0, _, _, _, _, _ => rfl
  | m + 1, k, u, c, f, hf => by
      dsimp only [multiSimplexIntegral]
      let L : ℂ →L[ℝ] ℂ :=
        { toLinearMap :=
            { toFun := fun z => c * z
              map_add' := fun a b => mul_add c a b
              map_smul' := fun r a => by simp [Complex.real_smul]; ring }
          cont := continuous_const.mul continuous_id }
      have hcont : Continuous (fun s₀ : Fin (k 0) → ℝ =>
          multiSimplexIntegral m (fun j => k j.succ) u (fun rest => f (Fin.cases s₀ rest))) :=
        continuous_multiSimplexIntegral m (fun j => k j.succ) u (fun s₀ rest => f (Fin.cases s₀ rest))
          (hf.comp (continuous_pi fun j => by cases j using Fin.cases with
            | zero => exact continuous_fst | succ i => exact (continuous_apply i).comp continuous_snd))
      have hint := iteratedSimplexIntegrable_of_continuous (k 0) u _ hcont
      change L (iteratedSimplexIntegral (k 0) u _) = _
      rw [(map_iteratedSimplexIntegral L (k 0) u _ hint).2]
      refine iteratedSimplexIntegral_congr (k 0) u fun s₀ =>
        multiSimplexIntegral_const_mul m (fun j => k j.succ) u c (fun rest => f (Fin.cases s₀ rest))
          (hf.comp (continuous_pi fun j => by cases j using Fin.cases with
            | zero => exact continuous_const | succ i => exact continuous_apply i))

private lemma windowCycleArgs_smul_simple_tensors {M : ℕ}
    (T : StandardHilbertTensor H₁ H₂ H₁₂) (e₁ : Fin M → H₁) (e₂ : Fin M → H₂) (n : ℕ)
    (c_even c_odd : Fin (n + 1) → ℂ)
    (a_even a_odd : Fin (n + 1) → H₁) (b_even b_odd : Fin (n + 1) → H₂) :
    windowCycleArgs T e₁ e₂ n (fun i =>
      if i.val % 2 = 0 then c_even ⟨i.val / 2, by omega⟩ • T.tensor (a_even ⟨i.val / 2, by omega⟩) (b_even ⟨i.val / 2, by omega⟩)
      else c_odd ⟨i.val / 2, by omega⟩ • T.tensor (a_odd ⟨i.val / 2, by omega⟩) (b_odd ⟨i.val / 2, by omega⟩)) =
    (∏ r : Fin (n + 1), c_even r * star (c_odd r)) *
      ∏ r : Fin (n + 1), windowInner e₁ (a_odd r) (a_even (finRotate (n + 1) r)) * windowInner e₂ (b_odd r) (b_even r) := by
  have hrew : (fun i : Fin (2 * (n + 1)) =>
      if i.val % 2 = 0 then c_even ⟨i.val / 2, by omega⟩ • T.tensor (a_even ⟨i.val / 2, by omega⟩) (b_even ⟨i.val / 2, by omega⟩)
      else c_odd ⟨i.val / 2, by omega⟩ • T.tensor (a_odd ⟨i.val / 2, by omega⟩) (b_odd ⟨i.val / 2, by omega⟩)) =
      fun i : Fin (2 * (n + 1)) =>
      if i.val % 2 = 0 then T.tensor (a_even ⟨i.val / 2, by omega⟩) (c_even ⟨i.val / 2, by omega⟩ • b_even ⟨i.val / 2, by omega⟩)
      else T.tensor (a_odd ⟨i.val / 2, by omega⟩) (c_odd ⟨i.val / 2, by omega⟩ • b_odd ⟨i.val / 2, by omega⟩) := by
    funext i; split_ifs <;> simp [map_smul]
  rw [hrew, windowCycleArgs_simple_tensors T e₁ e₂ n a_even a_odd (fun r => c_even r • b_even r) (fun r => c_odd r • b_odd r)]
  have hwin : ∀ (c₁ c₂ : ℂ) (x y : H₂), windowInner e₂ (c₁ • x) (c₂ • y) = (c₂ * star c₁) * windowInner e₂ x y := fun c₁ c₂ x y => by
    unfold windowInner; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
    rw [inner_smul_left, inner_smul_right, Complex.star_def]; ring
  simp_rw [hwin]; rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun r _ => by ring

/-! ### Section 4: Derived Nuclear Tail Without Spectral Padding -/

/-- **Derived Nuclear Tail Bound (Finite Schmidt-Coordinate Simple-Tensor Test):**
derives `Summable (fun j => √(p j))` and `∑' j, √(p j) ≤ L = exp((‖z‖ + β/2) w)` directly from
`schmidt_simple_tensor_sum_le`, local tracial Hölder bounds, simplex volume `1 / k!`, and
own-partition sandwich `e^{-β w} Z₁ Z₂ ≤ Z₁₂`. -/
theorem canonical_source_nuclear_sqrt_bound
    (S : CanonicalStandardFormSource H₁ H₂ H₁₂ J)
    (z : ℂ) (hz : z = Complex.ofReal (S.β / 2) + Complex.I * (S.t₁ : ℂ) ∨
      z = Complex.ofReal (S.β / 2) + Complex.I * (S.t₂ : ℂ))
    (X : H₁₂) (u : ℕ → H₁) (v : ℕ → H₂) (p : ℕ → ℝ)
    (hu : IsSubOrthonormal u) (hv : IsSubOrthonormal v) (hp_nn : ∀ i, 0 ≤ p i)
    (hschmidt_diag : ∀ k : ℕ, ⟪S.T.tensor (u k) (v k), X⟫_ℂ = (Real.sqrt (S.Z₁₂ * p k) : ℂ))
    (hdyson : ∀ K : ℕ, ‖X - sourceDysonTruncVec S z K‖ ≤
      Real.sqrt S.Z₁₂ * (Real.exp (S.β * sourceBill S / 2) *
        ((sourceBill S * ‖z‖) ^ (K + 1) / ((K + 1).factorial : ℝ)))) :
    let L := Real.exp ((‖z‖ + S.β / 2) * sourceBill S)
    1 ≤ L ∧ Summable (fun i : ℕ => Real.sqrt (p i)) ∧ (∑' i : ℕ, Real.sqrt (p i)) ≤ L := by
  dsimp only
  set w := sourceBill S; have hw : 0 ≤ w := sourceBill_nonneg S
  set L := Real.exp ((‖z‖ + S.β / 2) * w)
  have hL1 : 1 ≤ L := Real.one_le_exp (mul_nonneg (by linarith [norm_nonneg z, S.hβ]) hw)
  have hpartial : ∀ L_cut : ℕ, ∑ i ∈ Finset.range L_cut, Real.sqrt (p i) ≤ L := by
    intro L_cut
    let uF : Fin L_cut → H₁ := fun j => u j.val
    let vF : Fin L_cut → H₂ := fun j => v j.val
    have huF : IsSubOrthonormal uF := hu.comp Fin.val Fin.val_injective
    have hvF : IsSubOrthonormal vF := hv.comp Fin.val Fin.val_injective
    let Ψ : H₁₂ →L[ℝ] ℂ := ∑ j : Fin L_cut, (innerSL ℂ (S.T.tensor (uF j) (vF j))).restrictScalars ℝ
    have hΨ_eval : ∀ Y : H₁₂, Ψ Y = ∑ j : Fin L_cut, ⟪S.T.tensor (uF j) (vF j), Y⟫_ℂ := fun Y => by simp [Ψ]
    have hΨ_X : ‖Ψ X‖ = ∑ j : Fin L_cut, Real.sqrt (S.Z₁₂ * p j.val) := by
      rw [hΨ_eval]
      have hsum : (∑ j : Fin L_cut, ⟪S.T.tensor (uF j) (vF j), X⟫_ℂ) = ((∑ j : Fin L_cut, Real.sqrt (S.Z₁₂ * p j.val) : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum]; exact Finset.sum_congr rfl fun j _ => by simp [uF, vF, hschmidt_diag]
      rw [hsum, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _)]
    have hΨ_trunc : ∀ K : ℕ, ‖Ψ (sourceDysonTruncVec S z K)‖ ≤ Real.sqrt (S.Z₁ * S.Z₂) * Real.exp (w * ‖z‖) := by
      intro K; unfold sourceDysonTruncVec; rw [map_sum]
      have hstep : ∀ k ∈ Finset.range (K + 1),
          ‖Ψ (∑ w_word : Fin k → Bool × J, iteratedSimplexIntegral k 1 (sourceDysonWordVec S z k w_word))‖ ≤
          Real.sqrt (S.Z₁ * S.Z₂) * ((w * ‖z‖) ^ k / (k.factorial : ℝ)) := by
        intro k _; rw [map_sum]
        have hword : ∀ w_word : Fin k → Bool × J,
            ‖Ψ (iteratedSimplexIntegral k 1 (sourceDysonWordVec S z k w_word))‖ ≤
            (Real.sqrt (S.Z₁ * S.Z₂) * ‖z‖ ^ k *
              (|S.lam| ^ k * ((∏ r : Fin k, S.m₁ (w_word r).2) * (∏ r : Fin k, S.m₂ (w_word r).2)))) / (k.factorial : ℝ) := by
          intro w_word
          have hint := iteratedSimplexIntegrable_of_continuous k 1 (sourceDysonWordVec S z k w_word)
            (continuous_sourceDysonWordVec S hz k w_word)
          rw [(map_iteratedSimplexIntegral Ψ k 1 _ hint).2]
          set C_w : ℝ := Real.sqrt (S.Z₁ * S.Z₂) * ‖z‖ ^ k *
            (|S.lam| ^ k * ((∏ r : Fin k, S.m₁ (w_word r).2) * (∏ r : Fin k, S.m₂ (w_word r).2)))
          have hC_nn : 0 ≤ C_w := mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg (norm_nonneg _) _))
            (mul_nonneg (by positivity) (mul_nonneg (Finset.prod_nonneg fun r _ => S.hm₁ (w_word r).2)
              (Finset.prod_nonneg fun r _ => S.hm₂ (w_word r).2)))
          have hbd := norm_iteratedSimplexIntegral_le k 1 C_w (fun s => Ψ (sourceDysonWordVec S z k w_word s))
            zero_le_one hC_nn fun s hs => by
              dsimp only; rw [hΨ_eval]
              have htri : ‖∑ j : Fin L_cut, ⟪S.T.tensor (uF j) (vF j), sourceDysonWordVec S z k w_word s⟫_ℂ‖ ≤
                  ‖z‖ ^ k * ∑ j : Fin L_cut, ‖⟪S.T.tensor (uF j) (vF j), S.T.tensor (sourceKleinWord₁ S z k w_word s) (S.W₂ z k w_word s)⟫_ℂ‖ := by
                refine (norm_sum_le _ _).trans (le_of_eq ?_)
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
                unfold sourceDysonWordVec; rw [inner_smul_right, norm_mul, norm_pow, norm_neg]
              have hprod : ‖sourceKleinWord₁ S z k w_word s‖ * ‖S.W₂ z k w_word s‖ ≤
                  (|S.lam| ^ k * (Real.sqrt S.Z₁ * ∏ r : Fin k, S.m₁ (w_word r).2)) * (Real.sqrt S.Z₂ * ∏ r : Fin k, S.m₂ (w_word r).2) :=
                mul_le_mul (norm_sourceKleinWord₁_le S hz k w_word s hs) (S.hW₂_holder z hz k w_word s hs) (norm_nonneg _)
                  (mul_nonneg (by positivity) (mul_nonneg (Real.sqrt_nonneg _) (Finset.prod_nonneg fun r _ => S.hm₁ (w_word r).2)))
              calc _ ≤ ‖z‖ ^ k * (‖sourceKleinWord₁ S z k w_word s‖ * ‖S.W₂ z k w_word s‖) :=
                    htri.trans (mul_le_mul_of_nonneg_left (schmidt_simple_tensor_sum_le S.T huF hvF _ _) (pow_nonneg (norm_nonneg _) _))
                _ ≤ C_w := (mul_le_mul_of_nonneg_left hprod (pow_nonneg (norm_nonneg _) _)).trans_eq (by dsimp only [C_w]; rw [Real.sqrt_mul S.hZ₁.le]; ring)
          simpa [one_pow, mul_div_assoc] using hbd
        calc ‖∑ w_word : Fin k → Bool × J, Ψ (iteratedSimplexIntegral k 1 (sourceDysonWordVec S z k w_word))‖
            ≤ ∑ w_word : Fin k → Bool × J, (Real.sqrt (S.Z₁ * S.Z₂) * ‖z‖ ^ k *
                (|S.lam| ^ k * ((∏ r : Fin k, S.m₁ (w_word r).2) * (∏ r : Fin k, S.m₂ (w_word r).2)))) / (k.factorial : ℝ) :=
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun w_word _ => hword w_word)
          _ = Real.sqrt (S.Z₁ * S.Z₂) * ((w * ‖z‖) ^ k / (k.factorial : ℝ)) := by
              rw [← Finset.sum_div, ← Finset.mul_sum, sum_word_bill_eq S k, mul_pow]; ring
      calc ‖∑ k ∈ Finset.range (K + 1), Ψ (∑ w_word : Fin k → Bool × J, iteratedSimplexIntegral k 1 (sourceDysonWordVec S z k w_word))‖
          ≤ Real.sqrt (S.Z₁ * S.Z₂) * ∑ k ∈ Finset.range (K + 1), (w * ‖z‖) ^ k / (k.factorial : ℝ) := by
            rw [Finset.mul_sum]; exact (norm_sum_le _ _).trans (Finset.sum_le_sum hstep)
        _ ≤ Real.sqrt (S.Z₁ * S.Z₂) * Real.exp (w * ‖z‖) := by
            refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
            rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
            exact (Real.summable_pow_div_factorial (w * ‖z‖)).sum_le_tsum (Finset.range (K + 1))
              (fun k _ => div_nonneg (pow_nonneg (mul_nonneg hw (norm_nonneg _)) _) (Nat.cast_nonneg _))
    have hΨ_le : ∀ K : ℕ, ∑ j : Fin L_cut, Real.sqrt (S.Z₁₂ * p j.val) ≤
        Real.sqrt (S.Z₁ * S.Z₂) * Real.exp (w * ‖z‖) +
          ‖Ψ‖ * (Real.sqrt S.Z₁₂ * (Real.exp (S.β * w / 2) * ((w * ‖z‖) ^ (K + 1) / ((K + 1).factorial : ℝ)))) := fun K => by
      rw [← hΨ_X, show Ψ X = Ψ (sourceDysonTruncVec S z K) + Ψ (X - sourceDysonTruncVec S z K) by rw [← map_add, add_sub_cancel]]
      exact (norm_add_le _ _).trans (add_le_add (hΨ_trunc K) ((Ψ.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hdyson K) (norm_nonneg _))))
    have hrem_zero : Tendsto (fun K : ℕ => Real.sqrt (S.Z₁ * S.Z₂) * Real.exp (w * ‖z‖) +
          ‖Ψ‖ * (Real.sqrt S.Z₁₂ * (Real.exp (S.β * w / 2) * ((w * ‖z‖) ^ (K + 1) / ((K + 1).factorial : ℝ)))))
        atTop (𝓝 (Real.sqrt (S.Z₁ * S.Z₂) * Real.exp (w * ‖z‖))) := by
      have hterm : Tendsto (fun K : ℕ => (w * ‖z‖) ^ (K + 1) / ((K + 1).factorial : ℝ)) atTop (𝓝 0) :=
        ((Real.summable_pow_div_factorial (w * ‖z‖)).tendsto_atTop_zero).comp (tendsto_add_atTop_nat 1)
      simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul (tendsto_const_nhds.mul (tendsto_const_nhds.mul hterm)))
    have hjt := (jt_tfd_nuclear_sqrt_bound (fun j : Fin L_cut => p j.val) (fun j => hp_nn j.val)
      S.Z₁ S.Z₂ S.Z₁₂ S.β w ‖z‖ S.hZ₁ S.hZ₂ S.hZ₁₂ S.hβ hw (norm_nonneg _) S.hpart_lb
      (ge_of_tendsto hrem_zero (Eventually.of_forall hΨ_le))).2
    rwa [Fin.sum_univ_eq_sum_range (fun i => Real.sqrt (p i)) L_cut] at hjt
  exact ⟨hL1, summable_of_sum_range_le (fun i => Real.sqrt_nonneg _) hpartial,
    Real.tsum_le_of_sum_range_le (fun i => Real.sqrt_nonneg _) hpartial⟩

/-! ### Section 5: Direct `map_multiSimplexIntegral` Disk-Word Moment Return -/

private def slotEvenArg {n K : ℕ} (k_α k_γ : Fin (n + 1) → Fin (K + 1))
    (s : ∀ i : Fin (2 * (n + 1)), Fin (slotDegree k_α k_γ i) → ℝ) (r : Fin (n + 1)) : Fin (k_α r).val → ℝ :=
  cast (congrArg (fun d => Fin d → ℝ) (slotDegree_even k_α k_γ r)) (s (cycleEvenSlot r))

private def slotOddArg {n K : ℕ} (k_α k_γ : Fin (n + 1) → Fin (K + 1))
    (s : ∀ i : Fin (2 * (n + 1)), Fin (slotDegree k_α k_γ i) → ℝ) (r : Fin (n + 1)) : Fin (k_γ r).val → ℝ :=
  cast (congrArg (fun d => Fin d → ℝ) (slotDegree_odd k_α k_γ r)) (s (cycleOddSlot r))

private lemma continuous_cast_fin {d₁ d₂ : ℕ} (h : d₁ = d₂) :
    Continuous (fun x : Fin d₁ → ℝ => cast (congrArg (fun d => Fin d → ℝ) h) x) := by subst h; exact continuous_id

private lemma isSimplexPoint_cast_fin {d₁ d₂ : ℕ} (h : d₁ = d₂) {x : Fin d₁ → ℝ}
    (hx : IsSimplexPoint d₁ 1 x) : IsSimplexPoint d₂ 1 (cast (congrArg (fun d => Fin d → ℝ) h) x) := by subst h; exact hx

private lemma slotDegree_even_idx {n K : ℕ} (k_α k_γ : Fin (n + 1) → Fin (K + 1))
    (i : Fin (2 * (n + 1))) (hp : i.val % 2 = 0) : slotDegree k_α k_γ i = (k_α ⟨i.val / 2, by omega⟩).val :=
  (congrArg (slotDegree k_α k_γ) (show i = cycleEvenSlot ⟨i.val / 2, by omega⟩ from
    Fin.ext (by simp [cycleEvenSlot]; omega))).trans (slotDegree_even k_α k_γ _)

private lemma slotDegree_odd_idx {n K : ℕ} (k_α k_γ : Fin (n + 1) → Fin (K + 1))
    (i : Fin (2 * (n + 1))) (hp : i.val % 2 ≠ 0) : slotDegree k_α k_γ i = (k_γ ⟨i.val / 2, by omega⟩).val :=
  (congrArg (slotDegree k_α k_γ) (show i = cycleOddSlot ⟨i.val / 2, by omega⟩ from
    Fin.ext (by simp [cycleOddSlot]; omega))).trans (slotDegree_odd k_α k_γ _)

private lemma cast_slot_idx_eq {n K : ℕ} (k_α k_γ : Fin (n + 1) → Fin (K + 1))
    (s : ∀ i : Fin (2 * (n + 1)), Fin (slotDegree k_α k_γ i) → ℝ)
    {i j : Fin (2 * (n + 1))} (hij : i = j) {d : ℕ} (hi : slotDegree k_α k_γ i = d) (hj : slotDegree k_α k_γ j = d) :
    cast (congrArg (fun m => Fin m → ℝ) hi) (s i) = cast (congrArg (fun m => Fin m → ℝ) hj) (s j) := by subst hij; rfl

private lemma continuous_windowCycle_integrand (S : CanonicalStandardFormSource H₁ H₂ H₁₂ J)
    {z : ℂ} (hz : z = Complex.ofReal (S.β / 2) + Complex.I * (S.t₁ : ℂ) ∨ z = Complex.ofReal (S.β / 2) + Complex.I * (S.t₂ : ℂ))
    {n K M : ℕ} (e₁M : Fin M → H₁) (e₂M : Fin M → H₂) (k_α k_γ : Fin (n + 1) → Fin (K + 1))
    (w_α : ∀ r : Fin (n + 1), Fin (k_α r).val → Bool × J) (w_γ : ∀ r : Fin (n + 1), Fin (k_γ r).val → Bool × J) :
    Continuous (fun s : (∀ i : Fin (2 * (n + 1)), Fin (slotDegree k_α k_γ i) → ℝ) =>
      ∏ r : Fin (n + 1),
        windowInner e₁M (sourceKleinWord₁ S z (k_γ r).val (w_γ r) (slotOddArg k_α k_γ s r))
          (sourceKleinWord₁ S z (k_α (finRotate (n + 1) r)).val (w_α (finRotate (n + 1) r)) (slotEvenArg k_α k_γ s (finRotate (n + 1) r))) *
        windowInner e₂M (S.W₂ z (k_γ r).val (w_γ r) (slotOddArg k_α k_γ s r))
          (S.W₂ z (k_α r).val (w_α r) (slotEvenArg k_α k_γ s r))) := by
  have hev : ∀ r, Continuous (fun s => slotEvenArg k_α k_γ s r) := fun r =>
    (continuous_cast_fin (slotDegree_even k_α k_γ r)).comp (continuous_apply (cycleEvenSlot r))
  have hod : ∀ r, Continuous (fun s => slotOddArg k_α k_γ s r) := fun r =>
    (continuous_cast_fin (slotDegree_odd k_α k_γ r)).comp (continuous_apply (cycleOddSlot r))
  exact continuous_finset_prod _ fun r _ => Continuous.mul
    (continuous_finset_sum _ fun _ _ => (Continuous.inner ((continuous_sourceKleinWord₁ S hz _ _).comp (hod r)) continuous_const).mul
      (Continuous.inner continuous_const ((continuous_sourceKleinWord₁ S hz _ _).comp (hev (finRotate (n + 1) r)))))
    (continuous_finset_sum _ fun _ _ => (Continuous.inner ((S.hW₂_cont z hz _ _).comp (hod r)) continuous_const).mul
      (Continuous.inner continuous_const ((S.hW₂_cont z hz _ _).comp (hev r))))

private def wordSlotEquiv (J : Type*) (n K : ℕ) :
    (Fin (2 * (n + 1)) → (Σ k : Fin (K + 1), (Fin k.val → Bool × J))) ≃
      (Σ q : (Fin (n + 1) → Fin (K + 1)) × (Fin (n + 1) → Fin (K + 1)),
        (∀ r : Fin (n + 1), Fin (q.1 r).val → Bool × J) ×
        (∀ r : Fin (n + 1), Fin (q.2 r).val → Bool × J)) where
  toFun f := ⟨(fun r => (f (cycleEvenSlot r)).1, fun r => (f (cycleOddSlot r)).1),
      (fun r => (f (cycleEvenSlot r)).2, fun r => (f (cycleOddSlot r)).2)⟩
  invFun := fun ⟨⟨k_α, k_γ⟩, ⟨w_α, w_γ⟩⟩ i =>
    if i.val % 2 = 0 then ⟨k_α ⟨i.val / 2, by omega⟩, w_α ⟨i.val / 2, by omega⟩⟩
    else ⟨k_γ ⟨i.val / 2, by omega⟩, w_γ ⟨i.val / 2, by omega⟩⟩
  left_inv f := by
    funext i; dsimp only; by_cases hp : i.val % 2 = 0
    · rw [if_pos hp, show cycleEvenSlot ⟨i.val / 2, by omega⟩ = i from Fin.ext (by simp [cycleEvenSlot]; omega)]
    · rw [if_neg hp, show cycleOddSlot ⟨i.val / 2, by omega⟩ = i from Fin.ext (by simp [cycleOddSlot]; omega)]
  right_inv := fun ⟨⟨k_α, k_γ⟩, ⟨w_α, w_γ⟩⟩ => by
    have hstep : ∀ (fe fo : Fin (n + 1) → Σ k : Fin (K + 1), (Fin k.val → Bool × J)),
        fe = (fun r => ⟨k_α r, w_α r⟩) → fo = (fun r => ⟨k_γ r, w_γ r⟩) →
        (⟨(fun r => (fe r).1, fun r => (fo r).1), (fun r => (fe r).2, fun r => (fo r).2)⟩ :
          Σ q : (Fin (n + 1) → Fin (K + 1)) × (Fin (n + 1) → Fin (K + 1)),
            (∀ r : Fin (n + 1), Fin (q.1 r).val → Bool × J) ×
            (∀ r : Fin (n + 1), Fin (q.2 r).val → Bool × J)) =
        ⟨(k_α, k_γ), (w_α, w_γ)⟩ := by intro fe fo h1 h2; subst h1; subst h2; rfl
    dsimp only; refine hstep _ _ (funext fun r => ?_) (funext fun r => ?_)
    · rw [if_pos (by simp [cycleEvenSlot]), show (⟨(cycleEvenSlot r).val / 2, by omega⟩ : Fin (n + 1)) = r from Fin.ext (by simp [cycleEvenSlot])]
    · rw [if_neg (by simp [cycleOddSlot]), show (⟨(cycleOddSlot r).val / 2, by omega⟩ : Fin (n + 1)) = r from Fin.ext (by simp [cycleOddSlot]; omega)]

private lemma windowCycle_dysonTruncVec_eq
    (S : CanonicalStandardFormSource H₁ H₂ H₁₂ J)
    {z : ℂ} (hz : z = Complex.ofReal (S.β / 2) + Complex.I * (S.t₁ : ℂ) ∨
      z = Complex.ofReal (S.β / 2) + Complex.I * (S.t₂ : ℂ))
    (n K M : ℕ) :
    windowCycle S.T (fun i : Fin M => S.e₁ i.val) (fun j : Fin M => S.e₂ j.val) n (sourceDysonTruncVec S z K) =
    ∑ k_α : Fin (n + 1) → Fin (K + 1), ∑ k_γ : Fin (n + 1) → Fin (K + 1),
      ∑ w_α : (∀ r : Fin (n + 1), Fin (k_α r).val → Bool × J),
      ∑ w_γ : (∀ r : Fin (n + 1), Fin (k_γ r).val → Bool × J),
        (∏ r : Fin (n + 1), (-z) ^ (k_α r).val * star ((-z) ^ (k_γ r).val)) *
        multiSimplexIntegral (2 * (n + 1)) (slotDegree k_α k_γ) 1 (fun s =>
          ∏ r : Fin (n + 1),
            windowInner (fun i : Fin M => S.e₁ i.val)
              (sourceKleinWord₁ S z (k_γ r).val (w_γ r) (slotOddArg k_α k_γ s r))
              (sourceKleinWord₁ S z (k_α (finRotate (n + 1) r)).val (w_α (finRotate (n + 1) r))
                (slotEvenArg k_α k_γ s (finRotate (n + 1) r))) *
            windowInner (fun j : Fin M => S.e₂ j.val)
              (S.W₂ z (k_γ r).val (w_γ r) (slotOddArg k_α k_γ s r))
              (S.W₂ z (k_α r).val (w_α r) (slotEvenArg k_α k_γ s r))) := by
  set e₁M : Fin M → H₁ := fun i => S.e₁ i.val; set e₂M : Fin M → H₂ := fun j => S.e₂ j.val
  have he₁M : IsSubOrthonormal e₁M := S.he₁.comp Fin.val Fin.val_injective
  have he₂M : IsSubOrthonormal e₂M := S.he₂.comp Fin.val Fin.val_injective
  let Φ := windowCycleMultilinear S.T he₁M he₂M n
  let WordIdx := Σ k : Fin (K + 1), (Fin k.val → Bool × J)
  have htrunc_eq : sourceDysonTruncVec S z K = ∑ idx : WordIdx, iteratedSimplexIntegral idx.1.val 1 (sourceDysonWordVec S z idx.1.val idx.2) := by
    unfold sourceDysonTruncVec
    rw [← Fin.sum_univ_eq_sum_range (fun k => ∑ w_word : Fin k → Bool × J, iteratedSimplexIntegral k 1 (sourceDysonWordVec S z k w_word)) (K + 1), Fintype.sum_sigma]
  change Φ.toMultilinearMap (fun _ => sourceDysonTruncVec S z K) = _
  rw [htrunc_eq, Φ.toMultilinearMap.map_sum_finset
    (fun (_ : Fin (2 * (n + 1))) (idx : WordIdx) => iteratedSimplexIntegral idx.1.val 1 (sourceDysonWordVec S z idx.1.val idx.2))
    (fun _ => (Finset.univ : Finset WordIdx)),
    show Fintype.piFinset (fun _ : Fin (2 * (n + 1)) => (Finset.univ : Finset WordIdx)) = Finset.univ from by ext; simp]
  rw [← (wordSlotEquiv J n K).symm.sum_comp, Fintype.sum_sigma, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k_α _ => Finset.sum_congr rfl fun k_γ _ => ?_
  rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun w_α _ => Finset.sum_congr rfl fun w_γ _ => ?_
  have hcast_val : ∀ {m₁ m₂ : ℕ} (h : m₁ = m₂) (f : (Fin m₂ → ℝ) → H₁₂),
      iteratedSimplexIntegral m₁ 1 (fun s => f (cast (congrArg (fun d => Fin d → ℝ) h) s)) = iteratedSimplexIntegral m₂ 1 f := by
    intro _ _ h _; subst h; rfl
  let g_slot : ∀ i : Fin (2 * (n + 1)), (Fin (slotDegree k_α k_γ i) → ℝ) → H₁₂ := fun i s =>
    if hp : i.val % 2 = 0 then sourceDysonWordVec S z (k_α ⟨i.val / 2, by omega⟩).val (w_α ⟨i.val / 2, by omega⟩)
        (cast (congrArg (fun d => Fin d → ℝ) (slotDegree_even_idx k_α k_γ i hp)) s)
    else sourceDysonWordVec S z (k_γ ⟨i.val / 2, by omega⟩).val (w_γ ⟨i.val / 2, by omega⟩)
        (cast (congrArg (fun d => Fin d → ℝ) (slotDegree_odd_idx k_α k_γ i hp)) s)
  have hslot_eq : (fun i : Fin (2 * (n + 1)) =>
      iteratedSimplexIntegral ((wordSlotEquiv J n K).symm ⟨(k_α, k_γ), (w_α, w_γ)⟩ i).1.val 1
        (sourceDysonWordVec S z ((wordSlotEquiv J n K).symm ⟨(k_α, k_γ), (w_α, w_γ)⟩ i).1.val
          ((wordSlotEquiv J n K).symm ⟨(k_α, k_γ), (w_α, w_γ)⟩ i).2)) =
      fun i : Fin (2 * (n + 1)) => iteratedSimplexIntegral (slotDegree k_α k_γ i) 1 (g_slot i) := by
    funext i; dsimp only [wordSlotEquiv, Equiv.coe_fn_symm_mk, g_slot]; by_cases hp : i.val % 2 = 0
    · simp only [hp, ↓reduceDIte]
      rw [show (if i.val % 2 = 0 then (⟨k_α ⟨i.val / 2, by omega⟩, w_α ⟨i.val / 2, by omega⟩⟩ : WordIdx)
        else ⟨k_γ ⟨i.val / 2, by omega⟩, w_γ ⟨i.val / 2, by omega⟩⟩) = ⟨k_α ⟨i.val / 2, by omega⟩, w_α ⟨i.val / 2, by omega⟩⟩ from if_pos hp]
      exact (hcast_val (slotDegree_even_idx k_α k_γ i hp) _).symm
    · simp only [hp, ↓reduceDIte]
      rw [show (if i.val % 2 = 0 then (⟨k_α ⟨i.val / 2, by omega⟩, w_α ⟨i.val / 2, by omega⟩⟩ : WordIdx)
        else ⟨k_γ ⟨i.val / 2, by omega⟩, w_γ ⟨i.val / 2, by omega⟩⟩) = ⟨k_γ ⟨i.val / 2, by omega⟩, w_γ ⟨i.val / 2, by omega⟩⟩ from if_neg hp]
      exact (hcast_val (slotDegree_odd_idx k_α k_γ i hp) _).symm
  have hint_slot : ∀ i : Fin (2 * (n + 1)), IteratedSimplexIntegrable (slotDegree k_α k_γ i) 1 (g_slot i) := fun i =>
    iteratedSimplexIntegrable_of_continuous _ _ _ (by
      dsimp only [g_slot]; split_ifs with hp
      · exact (continuous_sourceDysonWordVec S hz _ _).comp (continuous_cast_fin (slotDegree_even_idx k_α k_γ i hp))
      · exact (continuous_sourceDysonWordVec S hz _ _).comp (continuous_cast_fin (slotDegree_odd_idx k_α k_γ i hp)))
  change Φ _ = _
  rw [hslot_eq, map_multiSimplexIntegral (2 * (n + 1)) Φ (slotDegree k_α k_γ) 1 g_slot hint_slot,
    multiSimplexIntegral_const_mul _ _ _ _ _ (continuous_windowCycle_integrand S hz e₁M e₂M k_α k_γ w_α w_γ)]
  refine multiSimplexIntegral_congr _ _ _ fun s => ?_
  change windowCycleArgs S.T e₁M e₂M n (fun i => g_slot i (s i)) = _
  let aE : Fin (n + 1) → H₁ := fun r => sourceKleinWord₁ S z (k_α r).val (w_α r) (slotEvenArg k_α k_γ s r)
  let aO : Fin (n + 1) → H₁ := fun r => sourceKleinWord₁ S z (k_γ r).val (w_γ r) (slotOddArg k_α k_γ s r)
  let bE : Fin (n + 1) → H₂ := fun r => S.W₂ z (k_α r).val (w_α r) (slotEvenArg k_α k_γ s r)
  let bO : Fin (n + 1) → H₂ := fun r => S.W₂ z (k_γ r).val (w_γ r) (slotOddArg k_α k_γ s r)
  have harg_eq : (fun i : Fin (2 * (n + 1)) => g_slot i (s i)) = fun i : Fin (2 * (n + 1)) =>
      if i.val % 2 = 0 then (-z) ^ (k_α ⟨i.val / 2, by omega⟩).val • S.T.tensor (aE ⟨i.val / 2, by omega⟩) (bE ⟨i.val / 2, by omega⟩)
      else (-z) ^ (k_γ ⟨i.val / 2, by omega⟩).val • S.T.tensor (aO ⟨i.val / 2, by omega⟩) (bO ⟨i.val / 2, by omega⟩) := by
    funext i; dsimp only [g_slot, sourceDysonWordVec, aE, aO, bE, bO, slotEvenArg, slotOddArg]; by_cases hp : i.val % 2 = 0
    · rw [dif_pos hp, if_pos hp, cast_slot_idx_eq k_α k_γ s (show i = cycleEvenSlot ⟨i.val / 2, by omega⟩ from Fin.ext (by simp [cycleEvenSlot]; omega))
        (slotDegree_even_idx k_α k_γ i hp) (slotDegree_even k_α k_γ _)]
    · rw [dif_neg hp, if_neg hp, cast_slot_idx_eq k_α k_γ s (show i = cycleOddSlot ⟨i.val / 2, by omega⟩ from Fin.ext (by simp [cycleOddSlot]; omega))
        (slotDegree_odd_idx k_α k_γ i hp) (slotDegree_odd k_α k_γ _)]
  rw [harg_eq]
  exact windowCycleArgs_smul_simple_tensors S.T e₁M e₂M n (fun r => (-z) ^ (k_α r).val) (fun r => (-z) ^ (k_γ r).val) aE aO bE bO

private lemma windowCycle_dysonTruncVec_tendsto
    (S : CanonicalStandardFormSource H₁ H₂ H₁₂ J)
    {z : ℂ} (hz : z = Complex.ofReal (S.β / 2) + Complex.I * (S.t₁ : ℂ) ∨
      z = Complex.ofReal (S.β / 2) + Complex.I * (S.t₂ : ℂ))
    (n K : ℕ) :
    Tendsto (fun M : ℕ => windowCycle S.T (fun i : Fin M => S.e₁ i.val) (fun j : Fin M => S.e₂ j.val) n (sourceDysonTruncVec S z K))
      atTop (𝓝 (diskOverlapCycleSum S.diskOverlap₁ S.diskOverlap₂ S.lam z K n)) := by
  simp_rw [windowCycle_dysonTruncVec_eq S hz n K]; unfold diskOverlapCycleSum
  refine tendsto_finset_sum _ fun k_α _ => tendsto_finset_sum _ fun k_γ _ =>
    tendsto_finset_sum _ fun w_α _ => tendsto_finset_sum _ fun w_γ _ => tendsto_const_nhds.mul ?_
  let C_term : ℝ := ∏ r : Fin (n + 1),
    ((|S.lam| ^ (k_γ r).val * (Real.sqrt S.Z₁ * ∏ q : Fin (k_γ r).val, S.m₁ (w_γ r q).2)) *
      (|S.lam| ^ (k_α (finRotate (n + 1) r)).val *
        (Real.sqrt S.Z₁ * ∏ q : Fin (k_α (finRotate (n + 1) r)).val, S.m₁ (w_α (finRotate (n + 1) r) q).2))) *
    ((Real.sqrt S.Z₂ * ∏ q : Fin (k_γ r).val, S.m₂ (w_γ r q).2) * (Real.sqrt S.Z₂ * ∏ q : Fin (k_α r).val, S.m₂ (w_α r q).2))
  have hC_nn : 0 ≤ C_term := Finset.prod_nonneg fun r _ => by
    have h1 := Finset.prod_nonneg fun q (_ : q ∈ Finset.univ) => S.hm₁ (w_γ r q).2
    have h2 := Finset.prod_nonneg fun q (_ : q ∈ Finset.univ) => S.hm₁ (w_α (finRotate (n + 1) r) q).2
    have h3 := Finset.prod_nonneg fun q (_ : q ∈ Finset.univ) => S.hm₂ (w_γ r q).2
    have h4 := Finset.prod_nonneg fun q (_ : q ∈ Finset.univ) => S.hm₂ (w_α r q).2
    positivity
  have hcont_lim : Continuous (fun s : (∀ i : Fin (2 * (n + 1)), Fin (slotDegree k_α k_γ i) → ℝ) =>
      ∏ r : Fin (n + 1), ((S.lam : ℂ) ^ ((k_γ r).val + (k_α (finRotate (n + 1) r)).val) *
          S.diskOverlap₁ z (k_γ r).val (k_α (finRotate (n + 1) r)).val (w_γ r) (w_α (finRotate (n + 1) r))
            (slotOddArg k_α k_γ s r) (slotEvenArg k_α k_γ s (finRotate (n + 1) r))) *
        S.diskOverlap₂ z (k_γ r).val (k_α r).val (w_γ r) (w_α r) (slotOddArg k_α k_γ s r) (slotEvenArg k_α k_γ s r)) := by
    have hev : ∀ r, Continuous (fun s => slotEvenArg k_α k_γ s r) := fun r =>
      (continuous_cast_fin (slotDegree_even k_α k_γ r)).comp (continuous_apply (cycleEvenSlot r))
    have hod : ∀ r, Continuous (fun s => slotOddArg k_α k_γ s r) := fun r =>
      (continuous_cast_fin (slotDegree_odd k_α k_γ r)).comp (continuous_apply (cycleOddSlot r))
    have hraw : Continuous (fun s : (∀ i : Fin (2 * (n + 1)), Fin (slotDegree k_α k_γ i) → ℝ) =>
        ∏ r : Fin (n + 1), ((S.lam : ℂ) ^ ((k_γ r).val + (k_α (finRotate (n + 1) r)).val) *
            ⟪S.W₁_raw z (k_γ r).val (w_γ r) (slotOddArg k_α k_γ s r),
              S.W₁_raw z (k_α (finRotate (n + 1) r)).val (w_α (finRotate (n + 1) r)) (slotEvenArg k_α k_γ s (finRotate (n + 1) r))⟫_ℂ) *
          ⟪S.W₂ z (k_γ r).val (w_γ r) (slotOddArg k_α k_γ s r), S.W₂ z (k_α r).val (w_α r) (slotEvenArg k_α k_γ s r)⟫_ℂ) :=
      continuous_finset_prod _ fun r _ => (continuous_const.mul (Continuous.inner ((S.hW₁_cont z hz _ _).comp (hod r))
        ((S.hW₁_cont z hz _ _).comp (hev (finRotate (n + 1) r))))).mul
        (Continuous.inner ((S.hW₂_cont z hz _ _).comp (hod r)) ((S.hW₂_cont z hz _ _).comp (hev r)))
    convert hraw using 1; funext s; exact Finset.prod_congr rfl fun r _ => by rw [S.hdisk₁ z hz, S.hdisk₂ z hz]
  refine multiSimplexIntegral_tendsto_of_dominated (2 * (n + 1)) (slotDegree k_α k_γ) 1 C_term _ _ zero_le_one hC_nn
    (fun M => continuous_windowCycle_integrand S hz (fun i : Fin M => S.e₁ i.val) (fun j : Fin M => S.e₂ j.val) k_α k_γ w_α w_γ)
    hcont_lim (fun M s hs => by
      rw [norm_prod]; refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun r _ => ?_; rw [norm_mul]
      have he₁M : IsSubOrthonormal (fun i : Fin M => S.e₁ i.val) := S.he₁.comp Fin.val Fin.val_injective
      have he₂M : IsSubOrthonormal (fun j : Fin M => S.e₂ j.val) := S.he₂.comp Fin.val Fin.val_injective
      have h1 := (norm_windowInner_le he₁M
          (sourceKleinWord₁ S z (k_γ r).val (w_γ r) (slotOddArg k_α k_γ s r))
          (sourceKleinWord₁ S z (k_α (finRotate (n + 1) r)).val (w_α (finRotate (n + 1) r)) (slotEvenArg k_α k_γ s (finRotate (n + 1) r)))).trans
        (mul_le_mul (norm_sourceKleinWord₁_le S hz _ _ _ (isSimplexPoint_cast_fin (slotDegree_odd k_α k_γ r) (hs (cycleOddSlot r))))
          (norm_sourceKleinWord₁_le S hz _ _ _ (isSimplexPoint_cast_fin (slotDegree_even k_α k_γ (finRotate (n + 1) r)) (hs (cycleEvenSlot (finRotate (n + 1) r)))))
          (norm_nonneg _) (mul_nonneg (by positivity) (mul_nonneg (Real.sqrt_nonneg _) (Finset.prod_nonneg fun _ _ => S.hm₁ _))))
      have h2 := (norm_windowInner_le he₂M
          (S.W₂ z (k_γ r).val (w_γ r) (slotOddArg k_α k_γ s r)) (S.W₂ z (k_α r).val (w_α r) (slotEvenArg k_α k_γ s r))).trans
        (mul_le_mul (S.hW₂_holder z hz _ _ _ (isSimplexPoint_cast_fin (slotDegree_odd k_α k_γ r) (hs (cycleOddSlot r))))
          (S.hW₂_holder z hz _ _ _ (isSimplexPoint_cast_fin (slotDegree_even k_α k_γ r) (hs (cycleEvenSlot r))))
          (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Finset.prod_nonneg fun _ _ => S.hm₂ _)))
      exact mul_le_mul h1 h2 (norm_nonneg _) (mul_nonneg
        (mul_nonneg (by positivity) (mul_nonneg (Real.sqrt_nonneg _) (Finset.prod_nonneg fun _ _ => S.hm₁ _)))
        (mul_nonneg (by positivity) (mul_nonneg (Real.sqrt_nonneg _) (Finset.prod_nonneg fun _ _ => S.hm₁ _)))))
    (fun s _ => tendsto_finset_prod _ fun r _ => Tendsto.mul
      (by
        set x₁ := sourceKleinWord₁ S z (k_γ r).val (w_γ r) (slotOddArg k_α k_γ s r)
        set y₁ := sourceKleinWord₁ S z (k_α (finRotate (n + 1) r)).val (w_α (finRotate (n + 1) r)) (slotEvenArg k_α k_γ s (finRotate (n + 1) r))
        have hgr := graded_word_overlap_eq_raw S.G₁ S.lam (S.hW₁_parity z hz (k_γ r).val (w_γ r) (slotOddArg k_α k_γ s r))
          (S.hW₁_parity z hz (k_α (finRotate (n + 1) r)).val (w_α (finRotate (n + 1) r)) (slotEvenArg k_α k_γ s (finRotate (n + 1) r)))
        rw [← S.hdisk₁ z hz] at hgr; dsimp only [slotOddArg, slotEvenArg] at hgr
        rw [show (fun M : ℕ => windowInner (fun i : Fin M => S.e₁ i.val) x₁ y₁) = fun M => ∑ i ∈ Finset.range M, ⟪x₁, S.e₁ i⟫_ℂ * ⟪S.e₁ i, y₁⟫_ℂ from
          funext fun M => Fin.sum_univ_eq_sum_range (fun i => ⟪x₁, S.e₁ i⟫_ℂ * ⟪S.e₁ i, y₁⟫_ℂ) M, ← hgr]
        exact (S.hparseval₁ x₁ y₁).tendsto_sum_nat)
      (by
        set x₂ := S.W₂ z (k_γ r).val (w_γ r) (slotOddArg k_α k_γ s r)
        set y₂ := S.W₂ z (k_α r).val (w_α r) (slotEvenArg k_α k_γ s r)
        rw [show (fun M : ℕ => windowInner (fun j : Fin M => S.e₂ j.val) x₂ y₂) = fun M => ∑ j ∈ Finset.range M, ⟪x₂, S.e₂ j⟫_ℂ * ⟪S.e₂ j, y₂⟫_ℂ from
          funext fun M => Fin.sum_univ_eq_sum_range (fun j => ⟪x₂, S.e₂ j⟫_ℂ * ⟪S.e₂ j, y₂⟫_ℂ) M, S.hdisk₂ z hz]
        exact (S.hparseval₂ x₂ y₂).tendsto_sum_nat))

/-- **Derived Individual-Word Disk-Overlap Cycle Moment Return:**
for any time slice `(z, X, u, v, p)` of `CanonicalStandardFormSource S` and every integer replica
length `n + 1`, establishes the exact `(1 + ε_{K,z})^(2*(n+1)) - 1` truncation bound and
convergence of `((Z₁₂ : ℂ)⁻¹)^(n+1) * diskOverlapCycleSum S.diskOverlap₁ S.diskOverlap₂ S.lam z K n`
to `((∑' i, (p i)^(n+1) : ℝ) : ℂ)`. -/
theorem canonical_source_disk_word_moment_return
    (S : CanonicalStandardFormSource H₁ H₂ H₁₂ J)
    (z : ℂ) (hz : z = Complex.ofReal (S.β / 2) + Complex.I * (S.t₁ : ℂ) ∨
      z = Complex.ofReal (S.β / 2) + Complex.I * (S.t₂ : ℂ))
    (X : H₁₂) (u : ℕ → H₁) (v : ℕ → H₂) (p : ℕ → ℝ)
    (hu : IsSubOrthonormal u) (hv : IsSubOrthonormal v)
    (huv_unit : ∀ k, 0 < p k → ‖u k‖ = 1 ∧ ‖v k‖ = 1)
    (hp_nn : ∀ i, 0 ≤ p i) (hp_sum : Summable p) (hp_one : ∑' i, p i = 1)
    (hschmidt : HasSum (fun k : ℕ => (Real.sqrt (S.Z₁₂ * p k) : ℂ) • S.T.tensor (u k) (v k)) X)
    (hdyson : ∀ K : ℕ, ‖X - sourceDysonTruncVec S z K‖ ≤
      Real.sqrt S.Z₁₂ * (Real.exp (S.β * sourceBill S / 2) *
        ((sourceBill S * ‖z‖) ^ (K + 1) / ((K + 1).factorial : ℝ))))
    (n : ℕ) :
    let P_disk : ℕ → ℂ := fun K =>
      ((S.Z₁₂ : ℂ)⁻¹) ^ (n + 1) * diskOverlapCycleSum S.diskOverlap₁ S.diskOverlap₂ S.lam z K n
    let eps : ℕ → ℝ := fun K =>
      Real.exp (S.β * sourceBill S / 2) * ((sourceBill S * ‖z‖) ^ (K + 1) / ((K + 1).factorial : ℝ))
    (∀ K : ℕ, ‖P_disk K - ((∑' i : ℕ, (p i) ^ (n + 1) : ℝ) : ℂ)‖ ≤ (1 + eps K) ^ (2 * (n + 1)) - 1) ∧
    Tendsto P_disk atTop (𝓝 ((∑' i : ℕ, (p i) ^ (n + 1) : ℝ) : ℂ)) := by
  dsimp only
  set w := sourceBill S; have hw : 0 ≤ w := sourceBill_nonneg S
  set eps : ℕ → ℝ := fun K => Real.exp (S.β * w / 2) * ((w * ‖z‖) ^ (K + 1) / ((K + 1).factorial : ℝ))
  have heps_nn : ∀ K : ℕ, 0 ≤ eps K := fun K =>
    mul_nonneg (Real.exp_pos _).le (div_nonneg (pow_nonneg (mul_nonneg hw (norm_nonneg _)) _) (Nat.cast_nonneg _))
  have hX_norm := (schmidt_hasSum_norm_and_inner S.T u v p hu hp_nn hp_sum hp_one huv_unit S.Z₁₂ S.hZ₁₂ X hschmidt).1
  have hbound : ∀ K : ℕ,
      ‖((S.Z₁₂ : ℂ)⁻¹) ^ (n + 1) * diskOverlapCycleSum S.diskOverlap₁ S.diskOverlap₂ S.lam z K n -
        ((∑' i : ℕ, (p i) ^ (n + 1) : ℝ) : ℂ)‖ ≤ (1 + eps K) ^ (2 * (n + 1)) - 1 := by
    intro K
    have hlim_trunc := (tendsto_const_nhds (x := ((S.Z₁₂ : ℂ)⁻¹) ^ (n + 1))).mul (windowCycle_dysonTruncVec_tendsto S hz n K)
    have hlim_X := windowCycle_schmidt_tendsto S.T S.e₁ S.e₂ S.he₁ S.he₂ S.hparseval₁ S.hparseval₂
      u v p hu hv hp_nn hp_sum hp_one huv_unit S.Z₁₂ S.hZ₁₂ X hschmidt n
    exact le_of_tendsto (hlim_trunc.sub hlim_X).norm (Eventually.of_forall fun M =>
      windowCycle_truncation_error S.T (S.he₁.comp (Fin.val : Fin M → ℕ) Fin.val_injective)
        (S.he₂.comp (Fin.val : Fin M → ℕ) Fin.val_injective)
        n S.Z₁₂ (eps K) S.hZ₁₂ (heps_nn K) X (sourceDysonTruncVec S z K) hX_norm.le (hdyson K))
  refine ⟨hbound, ?_⟩
  have heps_zero : Tendsto eps atTop (𝓝 0) := by
    have hterm : Tendsto (fun K : ℕ => (w * ‖z‖) ^ (K + 1) / ((K + 1).factorial : ℝ)) atTop (𝓝 0) :=
      ((Real.summable_pow_div_factorial (w * ‖z‖)).tendsto_atTop_zero).comp (tendsto_add_atTop_nat 1)
    simpa only [eps, mul_zero] using tendsto_const_nhds.mul hterm
  have hpow_zero : Tendsto (fun K : ℕ => (1 + eps K) ^ (2 * (n + 1)) - 1) atTop (𝓝 0) := by
    simpa using (((tendsto_const_nhds (x := (1 : ℝ))).add heps_zero).pow (2 * (n + 1))).sub (tendsto_const_nhds (x := (1 : ℝ)))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ => norm_nonneg _) hbound hpow_zero

/-! ### Section 6: Same-Source 8-Overlap `F_22` Return & Master Standard-Form Return -/

/-- **Same-Source Two-Time 8-Overlap `F_22` Return:**
on ONE fixed `CanonicalStandardFormSource S` with times `t₁, t₂`, proves exact `(1 + ε_{22,K})^8 - 1`
convergence of the normalized 8-overlap product
`((Z₁₂ : ℂ)⁻¹)^4 * diskOverlapCycleSum ... z₁ K 1 * diskOverlapCycleSum ... z₂ K 1`
to `(∑' i, (p₁ i)^2) * (∑' i, (p₂ i)^2)`. -/
theorem canonical_source_f22_return
    (S : CanonicalStandardFormSource H₁ H₂ H₁₂ J) :
    let z₁ := Complex.ofReal (S.β / 2) + Complex.I * (S.t₁ : ℂ)
    let z₂ := Complex.ofReal (S.β / 2) + Complex.I * (S.t₂ : ℂ)
    let F22_exact : ℂ := ((∑' i : ℕ, (S.p₁ i) ^ 2 : ℝ) : ℂ) * ((∑' i : ℕ, (S.p₂ i) ^ 2 : ℝ) : ℂ)
    let F22_disk : ℕ → ℂ := fun K =>
      ((S.Z₁₂ : ℂ)⁻¹) ^ 4 *
        diskOverlapCycleSum S.diskOverlap₁ S.diskOverlap₂ S.lam z₁ K 1 *
        diskOverlapCycleSum S.diskOverlap₁ S.diskOverlap₂ S.lam z₂ K 1
    let eps22 : ℕ → ℝ := fun K =>
      Real.exp (S.β * sourceBill S / 2) * ((sourceBill S * max ‖z₁‖ ‖z₂‖) ^ (K + 1) / ((K + 1).factorial : ℝ))
    (∀ K : ℕ, ‖F22_disk K - F22_exact‖ ≤ (1 + eps22 K) ^ 8 - 1) ∧
    Tendsto F22_disk atTop (𝓝 F22_exact) := by
  dsimp only
  set z₁ := Complex.ofReal (S.β / 2) + Complex.I * (S.t₁ : ℂ); set z₂ := Complex.ofReal (S.β / 2) + Complex.I * (S.t₂ : ℂ)
  set w := sourceBill S; have hw : 0 ≤ w := sourceBill_nonneg S
  have h1 := canonical_source_disk_word_moment_return S z₁ (Or.inl rfl) S.X₁ S.u₁ S.v₁ S.p₁ S.hu₁ S.hv₁ S.huv₁_unit S.hp₁_nn S.hp₁_sum S.hp₁_one S.hschmidt₁ S.hX₁_dyson 1
  have h2 := canonical_source_disk_word_moment_return S z₂ (Or.inr rfl) S.X₂ S.u₂ S.v₂ S.p₂ S.hu₂ S.hv₂ S.huv₂_unit S.hp₂_nn S.hp₂_sum S.hp₂_one S.hschmidt₂ S.hX₂_dyson 1
  have hp_sq_le_one : ∀ (p : ℕ → ℝ), (∀ i, 0 ≤ p i) → Summable p → ∑' i, p i = 1 → ‖((∑' i : ℕ, (p i) ^ 2 : ℝ) : ℂ)‖ ≤ 1 := fun p hnn hsum hone => by
    have hp1 : ∀ i, p i ≤ 1 := fun i => by rw [← hone]; exact hsum.le_tsum i fun k _ => hnn k
    have hsq_sum : Summable (fun i => (p i) ^ 2) := Summable.of_nonneg_of_le (fun i => sq_nonneg _) (fun i => by nlinarith [hnn i, hp1 i]) hsum
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (tsum_nonneg fun i => sq_nonneg _), ← hone]
    exact hsq_sum.tsum_le_tsum (fun i => by nlinarith [hnn i, hp1 i]) hsum
  have ha1 := hp_sq_le_one S.p₁ S.hp₁_nn S.hp₁_sum S.hp₁_one; have ha2 := hp_sq_le_one S.p₂ S.hp₂_nn S.hp₂_sum S.hp₂_one
  set eps22 : ℕ → ℝ := fun K => Real.exp (S.β * w / 2) * ((w * max ‖z₁‖ ‖z₂‖) ^ (K + 1) / ((K + 1).factorial : ℝ))
  have hbd : ∀ K : ℕ, ‖((S.Z₁₂ : ℂ)⁻¹) ^ 4 * diskOverlapCycleSum S.diskOverlap₁ S.diskOverlap₂ S.lam z₁ K 1 *
      diskOverlapCycleSum S.diskOverlap₁ S.diskOverlap₂ S.lam z₂ K 1 - ((∑' i : ℕ, (S.p₁ i) ^ 2 : ℝ) : ℂ) * ((∑' i : ℕ, (S.p₂ i) ^ 2 : ℝ) : ℂ)‖ ≤ (1 + eps22 K) ^ 8 - 1 := by
    intro K
    set A : ℂ := ((S.Z₁₂ : ℂ)⁻¹) ^ 2 * diskOverlapCycleSum S.diskOverlap₁ S.diskOverlap₂ S.lam z₁ K 1
    set B : ℂ := ((S.Z₁₂ : ℂ)⁻¹) ^ 2 * diskOverlapCycleSum S.diskOverlap₁ S.diskOverlap₂ S.lam z₂ K 1
    set a : ℂ := ((∑' i : ℕ, (S.p₁ i) ^ 2 : ℝ) : ℂ); set b : ℂ := ((∑' i : ℕ, (S.p₂ i) ^ 2 : ℝ) : ℂ)
    rw [show ((S.Z₁₂ : ℂ)⁻¹) ^ 4 * diskOverlapCycleSum S.diskOverlap₁ S.diskOverlap₂ S.lam z₁ K 1 *
        diskOverlapCycleSum S.diskOverlap₁ S.diskOverlap₂ S.lam z₂ K 1 = A * B by simp only [A, B]; ring]
    have he_nn : ∀ z : ℂ, 0 ≤ Real.exp (S.β * w / 2) * ((w * ‖z‖) ^ (K + 1) / ((K + 1).factorial : ℝ)) := fun z =>
      mul_nonneg (Real.exp_pos _).le (div_nonneg (pow_nonneg (mul_nonneg hw (norm_nonneg z)) _) (Nat.cast_nonneg _))
    have hmono : ∀ z : ℂ, ‖z‖ ≤ max ‖z₁‖ ‖z₂‖ → Real.exp (S.β * w / 2) * ((w * ‖z‖) ^ (K + 1) / ((K + 1).factorial : ℝ)) ≤ eps22 K := fun z hz =>
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg hw (norm_nonneg z)) (mul_le_mul_of_nonneg_left hz hw) _) (Nat.cast_nonneg _)) (Real.exp_pos _).le
    have he1 := hmono z₁ (le_max_left _ _); have he2 := hmono z₂ (le_max_right _ _)
    have hδ_nn : 0 ≤ (1 + eps22 K) ^ 4 - 1 := sub_nonneg.mpr (one_le_pow₀ (by linarith [he_nn z₁]))
    have hAa : ‖A - a‖ ≤ (1 + eps22 K) ^ 4 - 1 := (h1.1 K).trans (sub_le_sub_right (pow_le_pow_left₀ (by linarith [he_nn z₁]) (by linarith) 4) 1)
    have hBb : ‖B - b‖ ≤ (1 + eps22 K) ^ 4 - 1 := (h2.1 K).trans (sub_le_sub_right (pow_le_pow_left₀ (by linarith [he_nn z₂]) (by linarith) 4) 1)
    rw [show A * B - a * b = (A - a) * (B - b) + (A - a) * b + a * (B - b) by ring]
    have htri : ‖(A - a) * (B - b) + (A - a) * b + a * (B - b)‖ ≤
        ((1 + eps22 K) ^ 4 - 1) * ((1 + eps22 K) ^ 4 - 1) + ((1 + eps22 K) ^ 4 - 1) * 1 + 1 * ((1 + eps22 K) ^ 4 - 1) :=
      ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans (add_le_add (add_le_add
        (by rw [norm_mul]; exact mul_le_mul hAa hBb (norm_nonneg _) hδ_nn) (by rw [norm_mul]; exact mul_le_mul hAa ha2 (norm_nonneg _) hδ_nn))
        (by rw [norm_mul]; exact mul_le_mul ha1 hBb (norm_nonneg _) zero_le_one))
    linarith [show ((1 + eps22 K) ^ 4 - 1) * ((1 + eps22 K) ^ 4 - 1) + ((1 + eps22 K) ^ 4 - 1) * 1 + 1 * ((1 + eps22 K) ^ 4 - 1) = (1 + eps22 K) ^ 8 - 1 by ring]
  exact ⟨hbd, (h1.2.mul h2.2).congr fun K => by ring⟩

/-- **Master Standard-Form Infinite-Algebra Disk-Sewing Return:**
on ONE fixed `CanonicalStandardFormSource S` (arbitrary separable finite- or infinite-dimensional
Hilbert spaces `H₁, H₂, H₁₂`, no matrix exhaustion, no spectral padding, no kernel-index equality),
simultaneously establishes positive cyclic Euclidean arcs, exact vacuum disk overlaps and individual
word Cauchy–Schwarz bounds at both times `z₁, z₂`, own-partition sandwich & time invariance, derived
nuclear tail, all-`n` disk-overlap cycle moment return, same-source 8-overlap `F_22` return,
countable holomorphic replica continuation on `Re s > 1/2`, derivative `-S_cont` at `s = 1`,
`0 ≤ S_cont ≤ 2 log L`, Wallis tail, and integer-moment entropy polynomial convergence without `P(0)`. -/
theorem canonical_standard_form_disk_sewing_return
    (S : CanonicalStandardFormSource H₁ H₂ H₁₂ J) :
    let w := sourceBill S
    let z₁ := Complex.ofReal (S.β / 2) + Complex.I * (S.t₁ : ℂ)
    let z₂ := Complex.ofReal (S.β / 2) + Complex.I * (S.t₂ : ℂ)
    let L := Real.exp ((‖z₁‖ + S.β / 2) * w)
    let S_cont := ∑' i : ℕ, Real.negMulLog (S.p₁ i)
    let P_disk : ℕ → ℕ → ℂ := fun n K =>
      ((S.Z₁₂ : ℂ)⁻¹) ^ (n + 1) * diskOverlapCycleSum S.diskOverlap₁ S.diskOverlap₂ S.lam z₁ K n
    let eps₁ : ℕ → ℝ := fun K =>
      Real.exp (S.β * w / 2) * ((w * ‖z₁‖) ^ (K + 1) / ((K + 1).factorial : ℝ))
    let F22_exact : ℂ := ((∑' i : ℕ, (S.p₁ i) ^ 2 : ℝ) : ℂ) * ((∑' i : ℕ, (S.p₂ i) ^ 2 : ℝ) : ℂ)
    let F22_disk : ℕ → ℂ := fun K =>
      ((S.Z₁₂ : ℂ)⁻¹) ^ 4 *
        diskOverlapCycleSum S.diskOverlap₁ S.diskOverlap₂ S.lam z₁ K 1 *
        diskOverlapCycleSum S.diskOverlap₁ S.diskOverlap₂ S.lam z₂ K 1
    let eps22 : ℕ → ℝ := fun K =>
      Real.exp (S.β * w / 2) * ((w * max ‖z₁‖ ‖z₂‖) ^ (K + 1) / ((K + 1).factorial : ℝ))
    (∀ k : ℕ, 1 ≤ k → 0 < 2 * (k : ℝ) * S.a₁ + S.β ∧ 0 < 2 * (k : ℝ) * S.a₂ + S.β) ∧
    (∀ z, z = z₁ ∨ z = z₂ →
      S.diskOverlap₁ z 0 0 Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0 = (S.Z₁ : ℂ) ∧
      S.diskOverlap₂ z 0 0 Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0 = (S.Z₂ : ℂ)) ∧
    (∀ z, z = z₁ ∨ z = z₂ → ∀ m n w₁ w₂ s₁ s₂,
      ‖S.diskOverlap₁ z m n w₁ w₂ s₁ s₂‖ ≤ Real.sqrt (S.diskOverlap₁ z m m w₁ w₁ s₁ s₁).re * Real.sqrt (S.diskOverlap₁ z n n w₂ w₂ s₂ s₂).re ∧
      ‖S.diskOverlap₂ z m n w₁ w₂ s₁ s₂‖ ≤ Real.sqrt (S.diskOverlap₂ z m m w₁ w₁ s₁ s₁).re * Real.sqrt (S.diskOverlap₂ z n n w₂ w₂ s₂ s₂).re) ∧
    (Real.exp (-S.β * w) * (S.Z₁ * S.Z₂) ≤ S.Z₁₂ ∧ S.Z₁₂ ≤ Real.exp (S.β * w) * (S.Z₁ * S.Z₂) ∧
      ‖S.X₂‖ ^ 2 = ‖S.X₁‖ ^ 2 ∧ ‖S.X₁‖ ^ 2 = S.Z₁₂) ∧
    (1 ≤ L ∧ Summable (fun i : ℕ => Real.sqrt (S.p₁ i)) ∧ (∑' i : ℕ, Real.sqrt (S.p₁ i)) ≤ L) ∧
    (∀ n K : ℕ, ‖P_disk n K - ((∑' i : ℕ, (S.p₁ i) ^ (n + 1) : ℝ) : ℂ)‖ ≤ (1 + eps₁ K) ^ (2 * (n + 1)) - 1) ∧
    (∀ n : ℕ, Tendsto (P_disk n) atTop (𝓝 ((∑' i : ℕ, (S.p₁ i) ^ (n + 1) : ℝ) : ℂ))) ∧
    (∀ K : ℕ, ‖F22_disk K - F22_exact‖ ≤ (1 + eps22 K) ^ 8 - 1) ∧ Tendsto F22_disk atTop (𝓝 F22_exact) ∧
    (∀ s₀ : ℂ, (1 / 2 : ℝ) < s₀.re → HasDerivAt (countableReplicaFn S.p₁) (∑' i : ℕ, replicaDerivTerm (S.p₁ i) s₀) s₀) ∧
    countableReplicaFn S.p₁ 1 = 1 ∧ HasDerivAt (countableReplicaFn S.p₁) (-(S_cont : ℂ)) 1 ∧
    0 ≤ S_cont ∧ S_cont ≤ 2 * Real.log L ∧
    (∀ K_deg : ℕ, 1 ≤ K_deg →
      0 ≤ S_cont - integerEntropyPoly K_deg (fun m => ∑' i : ℕ, (S.p₁ i) ^ m) ∧
      S_cont - integerEntropyPoly K_deg (fun m => ∑' i : ℕ, (S.p₁ i) ^ m) ≤ L * Real.sqrt (Real.pi / (K_deg : ℝ)) ∧
      Tendsto (fun K => integerEntropyPoly K_deg (fun m =>
          (((S.Z₁₂ : ℂ)⁻¹) ^ m * diskOverlapCycleSum S.diskOverlap₁ S.diskOverlap₂ S.lam z₁ K (m - 1)).re))
        atTop (𝓝 (integerEntropyPoly K_deg (fun m => ∑' i : ℕ, (S.p₁ i) ^ m)))) := by
  dsimp only
  set z₁ := Complex.ofReal (S.β / 2) + Complex.I * (S.t₁ : ℂ)
  set z₂ := Complex.ofReal (S.β / 2) + Complex.I * (S.t₂ : ℂ)
  obtain ⟨hX₁_norm, hdiag₁, _⟩ := schmidt_hasSum_norm_and_inner S.T S.u₁ S.v₁ S.p₁ S.hu₁ S.hp₁_nn S.hp₁_sum S.hp₁_one S.huv₁_unit S.Z₁₂ S.hZ₁₂ S.X₁ S.hschmidt₁
  have hX₂_norm := (schmidt_hasSum_norm_and_inner S.T S.u₂ S.v₂ S.p₂ S.hu₂ S.hp₂_nn S.hp₂_sum S.hp₂_one S.huv₂_unit S.Z₁₂ S.hZ₁₂ S.X₂ S.hschmidt₂).1
  have hself₁ : ∀ x : H₁, ⟪x, x⟫_ℂ = ((‖x‖ ^ 2 : ℝ) : ℂ) := fun x => by simp [inner_self_eq_norm_sq_to_K]
  have hself₂ : ∀ x : H₂, ⟪x, x⟫_ℂ = ((‖x‖ ^ 2 : ℝ) : ℂ) := fun x => by simp [inner_self_eq_norm_sq_to_K]
  have hre₁ : ∀ x : H₁, Real.sqrt (⟪x, x⟫_ℂ).re = ‖x‖ := fun x => by rw [hself₁, Complex.ofReal_re, Real.sqrt_sq (norm_nonneg x)]
  have hre₂ : ∀ x : H₂, Real.sqrt (⟪x, x⟫_ℂ).re = ‖x‖ := fun x => by rw [hself₂, Complex.ofReal_re, Real.sqrt_sq (norm_nonneg x)]
  have hvac : ∀ z, z = z₁ ∨ z = z₂ → S.diskOverlap₁ z 0 0 Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0 = (S.Z₁ : ℂ) ∧
      S.diskOverlap₂ z 0 0 Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0 = (S.Z₂ : ℂ) := fun z hz => by
    rw [S.hdisk₁ z hz, S.hdisk₂ z hz, hself₁, hself₂, S.hW₁_vac z hz, S.hW₂_vac z hz]; exact ⟨rfl, rfl⟩
  have hcs : ∀ z, z = z₁ ∨ z = z₂ → ∀ m n w₁ w₂ s₁ s₂,
      ‖S.diskOverlap₁ z m n w₁ w₂ s₁ s₂‖ ≤ Real.sqrt (S.diskOverlap₁ z m m w₁ w₁ s₁ s₁).re * Real.sqrt (S.diskOverlap₁ z n n w₂ w₂ s₂ s₂).re ∧
      ‖S.diskOverlap₂ z m n w₁ w₂ s₁ s₂‖ ≤ Real.sqrt (S.diskOverlap₂ z m m w₁ w₁ s₁ s₁).re * Real.sqrt (S.diskOverlap₂ z n n w₂ w₂ s₂ s₂).re :=
    fun z hz m n w₁ w₂ s₁ s₂ => by
      simp only [S.hdisk₁ z hz, S.hdisk₂ z hz, hre₁, hre₂]; exact ⟨norm_inner_le_norm _ _, norm_inner_le_norm _ _⟩
  have hnuc := canonical_source_nuclear_sqrt_bound S z₁ (Or.inl rfl) S.X₁ S.u₁ S.v₁ S.p₁ S.hu₁ S.hv₁ S.hp₁_nn hdiag₁ S.hX₁_dyson
  have hmom := fun n => canonical_source_disk_word_moment_return S z₁ (Or.inl rfl) S.X₁ S.u₁ S.v₁ S.p₁
    S.hu₁ S.hv₁ S.huv₁_unit S.hp₁_nn S.hp₁_sum S.hp₁_one S.hschmidt₁ S.hX₁_dyson n
  have hf22 := canonical_source_f22_return S
  have hp1_le : ∀ i, S.p₁ i ≤ 1 := fun i => by rw [← S.hp₁_one]; exact S.hp₁_sum.le_tsum i fun k _ => S.hp₁_nn k
  have hderiv1 := jt_tfd_countable_replica_deriv_at_one S.p₁ S.hp₁_nn S.hp₁_sum S.hp₁_one
    (Real.exp ((‖z₁‖ + S.β / 2) * sourceBill S)) hnuc.1 hnuc.2.1 hnuc.2.2
  have harc : ∀ k : ℕ, 1 ≤ k → 0 < 2 * (k : ℝ) * S.a₁ + S.β ∧ 0 < 2 * (k : ℝ) * S.a₂ + S.β := fun k hk => by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    exact ⟨by nlinarith [S.ha₁, S.hβ], by nlinarith [S.ha₂, S.hβ]⟩
  refine ⟨harc, hvac, hcs,
    ⟨S.hpart_lb, S.hpart_ub, by rw [hX₁_norm, hX₂_norm], by rw [hX₁_norm, Real.sq_sqrt S.hZ₁₂.le]⟩,
    hnuc, fun n => (hmom n).1, fun n => (hmom n).2, hf22.1, hf22.2,
    fun s₀ hs₀ => jt_tfd_countable_replica_moment_hasDerivAt S.p₁ S.hp₁_nn hp1_le hnuc.2.1 s₀ hs₀,
    hderiv1.1, hderiv1.2.1, hderiv1.2.2.1, hderiv1.2.2.2, ?_⟩
  intro K_deg hK_deg
  have hwall := jt_tfd_countable_entropy_poly_from_moments_and_tail S.p₁ S.hp₁_nn S.hp₁_sum S.hp₁_one
    hnuc.2.1 (Real.exp ((‖z₁‖ + S.β / 2) * sourceBill S)) hnuc.2.2 K_deg hK_deg
  refine ⟨hwall.2.2.1, hwall.2.2.2, ?_⟩
  unfold integerEntropyPoly
  refine tendsto_finset_sum _ fun k _ => tendsto_const_nhds.mul (tendsto_finset_sum _ fun j _ => tendsto_const_nhds.mul ?_)
  have hj := Complex.continuous_re.continuousAt.tendsto.comp (hmom j).2
  simpa only [Function.comp_def, Complex.ofReal_re, Nat.add_sub_cancel] using hj

end StandardFormSource

end SixBirdsBH.Replica.Gravitational.ReplicaSewing
