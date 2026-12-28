import SixBirdsBH.Limits.Hiddenness.HaarCutContraction

/-!
# Five-Class Weingarten Polynomial Certificate & Exact Haar Purity Variance (A3.3b Module 3)

Proves the exact first moment (`invariantPurity`) and exact variance formula on the actual
`frameHaar` average `M = HS.toMatrix (haarAverage (W := W) 4 (densityPower4s 1 ρ))`, with
**zero** imported Weingarten inverse, **zero** assumed centrality of the unknown commutant
coefficients, and **zero** `24×24` matrix inversion:
1. Closed `ℕ` cycle-count histograms `classCycleHist u v k` over `Equiv.Perm (Fin 4)` establish
   `∑ π with perm4Class π = v, x ^ cycleCount4 (σ⁻¹ * π) = classPoly u v x` for every `σ` in class `u`.
2. Explicit five-class polynomials `wgQ D`, `wgW D`, `wgZ D r = A(r) w` satisfy the five row
   identities `A(D) z = Q (r^4, r^3, r^2, r^2, r)^T` (proved one row at a time over `ℂ`).
3. **Zero-centrality residual elimination:** `H = (r^4 Q) • M - ∑ π, z_{[π]} • P_π` lies in
   `span_ℂ {P_σ}` by A3.3a (`haarAverage_four_toMatrix_eq_sum_copyPerm`), satisfies `Tr(P_σᴴ H) = 0`
   for all `σ` by Module 1 + the five row identities, hence `Tr(Hᴴ H) = 0`, hence `H = 0` by
   Frobenius positive-definiteness!
4. Contracting `T_{(0 1)}` and `T_{(0 1)(2 3)}` against `(r^4 Q) • M = ∑ π, z_{[π]} • P_π` via
   Module 2 yields exact real identities for `E[Y]`, `E[Y^2]`, and `E[Y^2] - E[Y]^2`, plus the
   four boundary/numerical controls (`a = 1`, `b = 1`, `r = D`, and `D = 4, a = b = 2, r = 1`).
-/

noncomputable section

namespace SixBirdsBH.Limits.Hiddenness.HaarVariance

open Matrix SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Replica.Scrambling
open SixBirdsBH.Limits.Hiddenness.NativeGapMomentReturn
open SixBirdsBH.Limits.Hiddenness.HaarCommutant
open SixBirdsBH.Limits.Hiddenness.HaarOrbitInputs
open SixBirdsBH.Limits.NativeMomentPurity (invariantPurity)
open scoped Matrix BigOperators

/-! ### Section 1: Closed `ℕ` Class-Cycle Histograms & Five-Class Polynomial Matrix `A(x)` -/

/-- Exact `ℕ` count of permutations `π` in class `v` whose product `(classRep u)⁻¹ * π` has
exactly `k` cycles (including fixed points). Pure finite `ℕ` counting, independent of symbols. -/
def classCycleHist (u v : Perm4Class) (k : ℕ) : ℕ :=
  (Finset.univ.filter fun π : Equiv.Perm (Fin 4) =>
    perm4Class π = v ∧ cycleCount4 ((classRep u)⁻¹ * π) = k).card

/-- Expected `ℕ` histogram entry for the five-class matrix `A(x)`. -/
def expectedHist : Perm4Class → Perm4Class → ℕ → ℕ
  | .id, .id, 4 => 1
  | .id, .trans2, 3 => 6
  | .id, .dbl2, 2 => 3
  | .id, .cyc3, 2 => 8
  | .id, .cyc4, 1 => 6
  | .trans2, .id, 3 => 1
  | .trans2, .trans2, 4 => 1
  | .trans2, .trans2, 2 => 5
  | .trans2, .dbl2, 3 => 1
  | .trans2, .dbl2, 1 => 2
  | .trans2, .cyc3, 3 => 4
  | .trans2, .cyc3, 1 => 4
  | .trans2, .cyc4, 2 => 6
  | .dbl2, .id, 2 => 1
  | .dbl2, .trans2, 3 => 2
  | .dbl2, .trans2, 1 => 4
  | .dbl2, .dbl2, 4 => 1
  | .dbl2, .dbl2, 2 => 2
  | .dbl2, .cyc3, 2 => 8
  | .dbl2, .cyc4, 3 => 4
  | .dbl2, .cyc4, 1 => 2
  | .cyc3, .id, 2 => 1
  | .cyc3, .trans2, 3 => 3
  | .cyc3, .trans2, 1 => 3
  | .cyc3, .dbl2, 2 => 3
  | .cyc3, .cyc3, 4 => 1
  | .cyc3, .cyc3, 2 => 7
  | .cyc3, .cyc4, 3 => 3
  | .cyc3, .cyc4, 1 => 3
  | .cyc4, .id, 1 => 1
  | .cyc4, .trans2, 2 => 6
  | .cyc4, .dbl2, 3 => 2
  | .cyc4, .dbl2, 1 => 1
  | .cyc4, .cyc3, 3 => 4
  | .cyc4, .cyc3, 1 => 4
  | .cyc4, .cyc4, 4 => 1
  | .cyc4, .cyc4, 2 => 5
  | _, _, _ => 0

theorem classCycleHist_eq_expected (u v : Perm4Class) (k : Fin 4) :
    classCycleHist u v (k.val + 1) = expectedHist u v (k.val + 1) := by
  cases u <;> cases v <;> fin_cases k <;> decide

/-- Explicit `5 × 5` class-polynomial matrix `A_{u,v}(x)` over `ℂ`. -/
def classPoly (u v : Perm4Class) (x : ℂ) : ℂ :=
  match u, v with
  | .id, .id => x ^ 4
  | .id, .trans2 => 6 * x ^ 3
  | .id, .dbl2 => 3 * x ^ 2
  | .id, .cyc3 => 8 * x ^ 2
  | .id, .cyc4 => 6 * x
  | .trans2, .id => x ^ 3
  | .trans2, .trans2 => x ^ 4 + 5 * x ^ 2
  | .trans2, .dbl2 => x ^ 3 + 2 * x
  | .trans2, .cyc3 => 4 * x ^ 3 + 4 * x
  | .trans2, .cyc4 => 6 * x ^ 2
  | .dbl2, .id => x ^ 2
  | .dbl2, .trans2 => 2 * x ^ 3 + 4 * x
  | .dbl2, .dbl2 => x ^ 4 + 2 * x ^ 2
  | .dbl2, .cyc3 => 8 * x ^ 2
  | .dbl2, .cyc4 => 4 * x ^ 3 + 2 * x
  | .cyc3, .id => x ^ 2
  | .cyc3, .trans2 => 3 * x ^ 3 + 3 * x
  | .cyc3, .dbl2 => 3 * x ^ 2
  | .cyc3, .cyc3 => x ^ 4 + 7 * x ^ 2
  | .cyc3, .cyc4 => 3 * x ^ 3 + 3 * x
  | .cyc4, .id => x
  | .cyc4, .trans2 => 6 * x ^ 2
  | .cyc4, .dbl2 => 2 * x ^ 3 + x
  | .cyc4, .cyc3 => 4 * x ^ 3 + 4 * x
  | .cyc4, .cyc4 => x ^ 4 + 5 * x ^ 2

/-- Sum of `f : Perm4Class → ℂ` over the five conjugacy classes in canonical order. -/
def sumClasses (f : Perm4Class → ℂ) : ℂ :=
  f .id + f .trans2 + f .dbl2 + f .cyc3 + f .cyc4

/-- Partition of a sum over `Equiv.Perm (Fin 4)` into the five conjugacy classes. -/
theorem sum_perm4_by_class (g : Equiv.Perm (Fin 4) → ℂ) :
    (∑ π : Equiv.Perm (Fin 4), g π) =
      sumClasses (fun v => ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin 4) => perm4Class π = v), g π) := by
  have hpart : ∀ π : Equiv.Perm (Fin 4),
      g π = (if perm4Class π = .id then g π else 0) +
            (if perm4Class π = .trans2 then g π else 0) +
            (if perm4Class π = .dbl2 then g π else 0) +
            (if perm4Class π = .cyc3 then g π else 0) +
            (if perm4Class π = .cyc4 then g π else 0) := fun π => by
    cases h : perm4Class π <;> simp
  conv_lhs =>
    rw [Finset.sum_congr rfl fun π _ => hpart π]
  simp only [Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero, sumClasses]

/-- Exact bridge from the actual finite permutation sum over class `v` to `classPoly u v x`
for ANY `σ : Equiv.Perm (Fin 4)` in class `u`. -/
theorem sum_class_pow_cycleCount4 (σ : Equiv.Perm (Fin 4)) (v : Perm4Class) (x : ℂ) :
    (∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin 4) => perm4Class π = v),
        x ^ cycleCount4 (σ⁻¹ * π)) =
      classPoly (perm4Class σ) v x := by
  set u := perm4Class σ
  obtain ⟨τ, hσ⟩ := exists_conj_classRep σ
  have hconj : (∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin 4) => perm4Class π = v),
        x ^ cycleCount4 (σ⁻¹ * π)) =
      ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin 4) => perm4Class π = v),
        x ^ cycleCount4 ((classRep u)⁻¹ * π) := by
    refine Finset.sum_bij (fun π _ => τ⁻¹ * π * τ) ?_ ?_ ?_ ?_
    · intro π hπ
      have hv : perm4Class π = v := (Finset.mem_filter.mp hπ).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      simpa [inv_inv] using (perm4Class_conj π τ⁻¹).trans hv
    · intro π₁ _ π₂ _ h
      have h1 := congrArg (fun ρ => τ * ρ * τ⁻¹) h
      simpa [mul_assoc] using h1
    · intro π hπ
      have hv : perm4Class π = v := (Finset.mem_filter.mp hπ).2
      refine ⟨τ * π * τ⁻¹, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (perm4Class_conj π τ).trans hv⟩, ?_⟩
      group
    · intro π _
      have hprod : σ⁻¹ * π = τ * ((classRep u)⁻¹ * (τ⁻¹ * π * τ)) * τ⁻¹ := by
        rw [hσ]; change (τ * classRep u * τ⁻¹)⁻¹ * π = _; group
      rw [hprod, cycleCount4_conj]
  rw [hconj]
  -- Partition by `cycleCount4 ∈ {1, 2, 3, 4}` using closed `ℕ` histograms
  have hcyc_mem : ∀ π : Equiv.Perm (Fin 4),
      x ^ cycleCount4 ((classRep u)⁻¹ * π) =
        (if cycleCount4 ((classRep u)⁻¹ * π) = 1 then x ^ 1 else 0) +
        (if cycleCount4 ((classRep u)⁻¹ * π) = 2 then x ^ 2 else 0) +
        (if cycleCount4 ((classRep u)⁻¹ * π) = 3 then x ^ 3 else 0) +
        (if cycleCount4 ((classRep u)⁻¹ * π) = 4 then x ^ 4 else 0) := fun π => by
    unfold cycleCount4
    cases perm4Class ((classRep u)⁻¹ * π) <;> simp [classCycles]
  rw [Finset.sum_congr rfl fun π _ => hcyc_mem π]
  simp only [Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const, nsmul_eq_mul, Finset.filter_filter]
  have h1 : ((Finset.univ.filter fun π : Equiv.Perm (Fin 4) =>
      perm4Class π = v ∧ cycleCount4 ((classRep u)⁻¹ * π) = 1).card : ℂ) =
      (expectedHist u v 1 : ℂ) := by exact_mod_cast classCycleHist_eq_expected u v 0
  have h2 : ((Finset.univ.filter fun π : Equiv.Perm (Fin 4) =>
      perm4Class π = v ∧ cycleCount4 ((classRep u)⁻¹ * π) = 2).card : ℂ) =
      (expectedHist u v 2 : ℂ) := by exact_mod_cast classCycleHist_eq_expected u v 1
  have h3 : ((Finset.univ.filter fun π : Equiv.Perm (Fin 4) =>
      perm4Class π = v ∧ cycleCount4 ((classRep u)⁻¹ * π) = 3).card : ℂ) =
      (expectedHist u v 3 : ℂ) := by exact_mod_cast classCycleHist_eq_expected u v 2
  have h4 : ((Finset.univ.filter fun π : Equiv.Perm (Fin 4) =>
      perm4Class π = v ∧ cycleCount4 ((classRep u)⁻¹ * π) = 4).card : ℂ) =
      (expectedHist u v 4 : ℂ) := by exact_mod_cast classCycleHist_eq_expected u v 3
  rw [h1, h2, h3, h4]
  cases u <;> cases v <;> simp only [expectedHist, classPoly, Nat.cast_ofNat, Nat.cast_zero,
    Nat.cast_one] <;> ring

/-- Involution specialization (`(classRep u)⁻¹ = classRep u` for `u = .trans2, .dbl2`):
`∑ π in class v, x ^ cycleCount4 (classRep u * π) = classPoly u v x`. -/
theorem sum_class_pow_cycleCount4_invol {u : Perm4Class} (hinv : (classRep u)⁻¹ = classRep u)
    (v : Perm4Class) (x : ℂ) :
    (∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin 4) => perm4Class π = v),
        x ^ cycleCount4 (classRep u * π)) =
      classPoly u v x := by
  have h := sum_class_pow_cycleCount4 (classRep u) v x
  rw [hinv, perm4Class_classRep] at h
  exact h

/-! ### Section 2: Five-Class Polynomial Certificate `A(D) z = Q (r^4, r^3, r^2, r^2, r)^T` -/

/-- Common polynomial denominator `Q(D) = D^2 (D^2 - 1) (D^2 - 4) (D^2 - 9)`. -/
def wgQ (D : ℂ) : ℂ :=
  D ^ 2 * (D ^ 2 - 1) * (D ^ 2 - 4) * (D ^ 2 - 9)

/-- Five-class Weingarten numerator vector `w(D)`. -/
def wgW (D : ℂ) : Perm4Class → ℂ
  | .id => D ^ 4 - 8 * D ^ 2 + 6
  | .trans2 => -D ^ 3 + 4 * D
  | .dbl2 => D ^ 2 + 6
  | .cyc3 => 2 * D ^ 2 - 3
  | .cyc4 => -5 * D

/-- Five-class candidate coefficient vector `z(D, r) = A(r) w(D)`. -/
def wgZ (D r : ℂ) (u : Perm4Class) : ℂ :=
  sumClasses (fun v => classPoly u v r * wgW D v)

theorem gram_row_id (D r : ℂ) :
    sumClasses (fun v => classPoly .id v D * wgZ D r v) = wgQ D * r ^ 4 := by
  simp only [sumClasses, wgZ, wgQ, wgW, classPoly]; ring

theorem gram_row_trans2 (D r : ℂ) :
    sumClasses (fun v => classPoly .trans2 v D * wgZ D r v) = wgQ D * r ^ 3 := by
  simp only [sumClasses, wgZ, wgQ, wgW, classPoly]; ring

theorem gram_row_dbl2 (D r : ℂ) :
    sumClasses (fun v => classPoly .dbl2 v D * wgZ D r v) = wgQ D * r ^ 2 := by
  simp only [sumClasses, wgZ, wgQ, wgW, classPoly]; ring

theorem gram_row_cyc3 (D r : ℂ) :
    sumClasses (fun v => classPoly .cyc3 v D * wgZ D r v) = wgQ D * r ^ 2 := by
  simp only [sumClasses, wgZ, wgQ, wgW, classPoly]; ring

theorem gram_row_cyc4 (D r : ℂ) :
    sumClasses (fun v => classPoly .cyc4 v D * wgZ D r v) = wgQ D * r ^ 1 := by
  simp only [sumClasses, wgZ, wgQ, wgW, classPoly]; ring

/-- Unified five-class Gram certificate across all `u : Perm4Class`. -/
theorem gram_row_all (u : Perm4Class) (D r : ℂ) :
    sumClasses (fun v => classPoly u v D * wgZ D r v) = wgQ D * r ^ classCycles u := by
  cases u
  · exact gram_row_id D r
  · exact gram_row_trans2 D r
  · exact gram_row_dbl2 D r
  · exact gram_row_cyc3 D r
  · exact gram_row_cyc4 D r

/-! ### Section 3: Zero-Centrality Residual Elimination on the Actual `frameHaar` Average -/

private theorem matrix_eq_zero_of_trace_conjTranspose_mul_eq_zero
    {I : Type*} [Fintype I] [DecidableEq I] {H : CMatrix I I}
    (h : Matrix.trace (Hᴴ * H) = 0) : H = 0 := by
  have hre : (Matrix.trace (Hᴴ * H)).re = 0 := by rw [h]; rfl
  have hsum : (∑ i : I, ∑ j : I, Complex.normSq (H j i)) = 0 := by
    have htr : (Matrix.trace (Hᴴ * H)).re = ∑ i : I, ∑ j : I, Complex.normSq (H j i) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re,
        Complex.sq_norm]
    rw [← htr, hre]
  have hall_i := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => Complex.normSq_nonneg (H j i)).mp hsum
  ext j i
  have hall_j := (Finset.sum_eq_zero_iff_of_nonneg fun k _ =>
    Complex.normSq_nonneg (H k i)).mp (hall_i i (Finset.mem_univ i))
  exact Complex.normSq_eq_zero.mp (hall_j j (Finset.mem_univ j))

/-- **Exact Four-Copy `frameHaar` Matrix Identity (zero centrality / Weingarten premises):**
For `M = HS.toMatrix (haarAverage (W := W) 4 (densityPower4s 1 ρ))`, `4 ≤ |Basis W|`, and
`Orbit ρ r` (`0 < r`), `(r^4 Q(D)) • M = ∑ π : Equiv.Perm (Fin 4), wgZ D r (perm4Class π) • P_π`. -/
theorem scaled_haarAverage_eq_sum_wgZ {W : Type} [Fintype W] [DecidableEq W]
    (h4 : 4 ≤ Fintype.card (Basis W)) {ρ : Density (Basis W)} {r : ℕ}
    (hr : 0 < r) (horb : Orbit ρ r) :
    let D : ℂ := (Fintype.card (Basis W) : ℂ)
    let M := HS.toMatrix (haarAverage (W := W) 4 (densityPower4s 1 ρ))
    ((r : ℂ) ^ 4 * wgQ D) • M =
      ∑ π : Equiv.Perm (Fin 4), wgZ D (r : ℂ) (perm4Class π) • copyPermMatrix (I := Basis W) π := by
  intro D M
  let H : CMatrix (Fin 4 → Basis W) (Fin 4 → Basis W) :=
    ((r : ℂ) ^ 4 * wgQ D) • M -
      ∑ π : Equiv.Perm (Fin 4), wgZ D (r : ℂ) (perm4Class π) • copyPermMatrix (I := Basis W) π
  suffices hH : H = 0 from sub_eq_zero.mp hH
  -- Step 1: A3.3a gives `M = ∑ σ, c σ • P_σ`, hence `H = ∑ σ, d σ • P_σ`
  obtain ⟨c, hM_exp, _⟩ := haarAverage_densityPower4s_one_toMatrix_eq_sum_copyPerm h4 ρ
  have hH_exp : H = ∑ σ : Equiv.Perm (Fin 4),
      (((r : ℂ) ^ 4 * wgQ D) * c σ - wgZ D (r : ℂ) (perm4Class σ)) •
        copyPermMatrix (I := Basis W) σ := by
    change ((r : ℂ) ^ 4 * wgQ D) •
        HS.toMatrix (haarAverage (W := W) 4 (densityPower4s 1 ρ)) - _ = _
    rw [hM_exp, Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [smul_smul, sub_smul]
  -- Step 2: `Tr(P_σᴴ * H) = 0` for every `σ : Equiv.Perm (Fin 4)`
  have horth : ∀ σ : Equiv.Perm (Fin 4),
      Matrix.trace ((copyPermMatrix (I := Basis W) σ)ᴴ * H) = 0 := fun σ => by
    have hM_tr : Matrix.trace ((copyPermMatrix (I := Basis W) σ)ᴴ * (((r : ℂ) ^ 4 * wgQ D) • M)) =
        wgQ D * (r : ℂ) ^ cycleCount4 σ := by
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
      calc ((r : ℂ) ^ 4 * wgQ D) * Matrix.trace ((copyPermMatrix σ)ᴴ * M)
          = wgQ D * ((r : ℂ) ^ 4 * Matrix.trace ((copyPermMatrix σ)ᴴ * M)) := by ring
        _ = wgQ D * (r : ℂ) ^ cycleCount4 σ := by
            rw [haarAverage_trace_copyPerm_densityPower4s hr horb σ]
    have hsum_tr : Matrix.trace ((copyPermMatrix (I := Basis W) σ)ᴴ *
        ∑ π : Equiv.Perm (Fin 4), wgZ D (r : ℂ) (perm4Class π) • copyPermMatrix (I := Basis W) π) =
        wgQ D * (r : ℂ) ^ cycleCount4 σ := by
      rw [Matrix.mul_sum, Matrix.trace_sum]
      have hterm : ∀ π : Equiv.Perm (Fin 4),
          Matrix.trace ((copyPermMatrix (I := Basis W) σ)ᴴ *
            (wgZ D (r : ℂ) (perm4Class π) • copyPermMatrix (I := Basis W) π)) =
            wgZ D (r : ℂ) (perm4Class π) * D ^ cycleCount4 (σ⁻¹ * π) := fun π => by
        rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, trace_copyPerm_conjTranspose_mul]
      rw [Finset.sum_congr rfl fun π _ => hterm π, sum_perm4_by_class]
      have hclass : ∀ v : Perm4Class,
          (∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin 4) => perm4Class π = v),
              wgZ D (r : ℂ) (perm4Class π) * D ^ cycleCount4 (σ⁻¹ * π)) =
            classPoly (perm4Class σ) v D * wgZ D (r : ℂ) v := fun v => by
        have hfix : ∀ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin 4) => perm4Class π = v),
            wgZ D (r : ℂ) (perm4Class π) * D ^ cycleCount4 (σ⁻¹ * π) =
              wgZ D (r : ℂ) v * D ^ cycleCount4 (σ⁻¹ * π) := fun π hπ => by
          rw [(Finset.mem_filter.mp hπ).2]
        rw [Finset.sum_congr rfl hfix, ← Finset.mul_sum, sum_class_pow_cycleCount4, mul_comm]
      dsimp only [sumClasses]
      rw [hclass .id, hclass .trans2, hclass .dbl2, hclass .cyc3, hclass .cyc4]
      exact gram_row_all (perm4Class σ) D (r : ℂ)
    change Matrix.trace ((copyPermMatrix σ)ᴴ * (((r : ℂ) ^ 4 * wgQ D) • M - _)) = 0
    rw [Matrix.mul_sub, Matrix.trace_sub, hM_tr, hsum_tr, sub_self]
  -- Step 3: `Tr(Hᴴ * H) = 0` by expanding `Hᴴ`, hence `H = 0`
  apply matrix_eq_zero_of_trace_conjTranspose_mul_eq_zero
  conv_lhs => arg 1; arg 1; arg 1; rw [hH_exp]
  rw [Matrix.conjTranspose_sum, Matrix.sum_mul, Matrix.trace_sum]
  refine Finset.sum_eq_zero fun σ _ => ?_
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, horth σ, mul_zero]

/-! ### Section 4: Contracted Polynomial Identities, Exact Mean & Variance, and Controls -/

/-- First-moment contracted numerator `∑_v A_{(2,1,1), v}(a) * b^{c_v} * z_v(ab, r)`. -/
def meanContractNum (a b r : ℂ) : ℂ :=
  sumClasses (fun v => classPoly .trans2 v a * b ^ classCycles v * wgZ (a * b) r v)

/-- Second-moment contracted numerator `∑_v A_{(2,2), v}(a) * b^{c_v} * z_v(ab, r)`. -/
def secondContractNum (a b r : ℂ) : ℂ :=
  sumClasses (fun v => classPoly .dbl2 v a * b ^ classCycles v * wgZ (a * b) r v)

theorem meanContractNum_poly (a b r : ℂ) :
    meanContractNum a b r =
      r ^ 3 * (a * b) ^ 2 * ((a * b) ^ 2 - 4) * ((a * b) ^ 2 - 9) *
        (r * a * (b ^ 2 - 1) + b * (a ^ 2 - 1)) := by
  simp only [meanContractNum, sumClasses, classCycles, wgZ, wgW, classPoly]; ring

theorem varianceContractNum_poly (a b r : ℂ) :
    ((a * b) ^ 2 - 1) * secondContractNum a b r -
      (a * b) ^ 2 * ((a * b) ^ 2 - 4) * ((a * b) ^ 2 - 9) *
        r ^ 2 * (r * a * (b ^ 2 - 1) + b * (a ^ 2 - 1)) ^ 2 =
      2 * r * (a * b) ^ 2 * (a ^ 2 - 1) * (b ^ 2 - 1) * (a * b - r) *
        (r * (a * b - r) * ((a * b) ^ 2 + 11) - 5 * ((a * b) ^ 2 - 1)) := by
  simp only [secondContractNum, sumClasses, classCycles, wgZ, wgW, classPoly]; ring

private theorem wgQ_pos_real {D : ℝ} (hD : 4 ≤ D) :
    0 < D ^ 2 * (D ^ 2 - 1) * (D ^ 2 - 4) * (D ^ 2 - 9) := by
  have h1 : 0 < D ^ 2 := by nlinarith
  have h2 : 0 < D ^ 2 - 1 := by nlinarith
  have h3 : 0 < D ^ 2 - 4 := by nlinarith
  have h4 : 0 < D ^ 2 - 9 := by nlinarith
  positivity

private theorem cut_card_mul {W R B : Type} [Fintype W] [DecidableEq W]
    [Fintype R] [DecidableEq R] [Fintype B] [DecidableEq B]
    (cut : W ≃ R ⊕ B) :
    Fintype.card (Basis W) = Fintype.card (Basis R) * Fintype.card (Basis B) := by
  simpa [Fintype.card_prod] using Fintype.card_congr (cutBasisEquiv cut)

/-- Exact scaled first- and second-moment complex contractions on the actual `frameHaar` integral. -/
theorem scaled_haarMoments_eq_contractNum {W R B : Type} [Fintype W] [DecidableEq W]
    [Fintype R] [DecidableEq R] [Fintype B] [DecidableEq B]
    (cut : W ≃ R ⊕ B) (h4 : 4 ≤ Fintype.card (Basis W)) {ρ : Density (Basis W)} {r : ℕ}
    (hr : 0 < r) (horb : Orbit ρ r) :
    let a : ℂ := (Fintype.card (Basis R) : ℂ)
    let b : ℂ := (Fintype.card (Basis B) : ℂ)
    ((r : ℂ) ^ 4 * wgQ (a * b)) *
        ((∫ U : Matrix.unitaryGroup (Basis W) ℂ,
          cutPurity cut (ρ.encode U.val (Matrix.mem_unitaryGroup_iff'.mp U.property))
            ∂frameHaar : ℝ) : ℂ) = meanContractNum a b (r : ℂ) ∧
    ((r : ℂ) ^ 4 * wgQ (a * b)) *
        ((∫ U : Matrix.unitaryGroup (Basis W) ℂ,
          (cutPurity cut (ρ.encode U.val (Matrix.mem_unitaryGroup_iff'.mp U.property))) ^ 2
            ∂frameHaar : ℝ) : ℂ) = secondContractNum a b (r : ℂ) := by
  intro a b
  have hD : (Fintype.card (Basis W) : ℂ) = a * b := by
    change (Fintype.card (Basis W) : ℂ) = (Fintype.card (Basis R) : ℂ) * (Fintype.card (Basis B) : ℂ)
    exact_mod_cast cut_card_mul cut
  have hM := scaled_haarAverage_eq_sum_wgZ h4 hr horb
  dsimp only at hM
  rw [hD] at hM
  have hcontract : ∀ u : Perm4Class, (classRep u)⁻¹ = classRep u →
      ((r : ℂ) ^ 4 * wgQ (a * b)) *
        Matrix.trace (cutPermMatrix cut (classRep u) *
          HS.toMatrix (haarAverage (W := W) 4 (densityPower4s 1 ρ))) =
        sumClasses (fun v => classPoly u v a * b ^ classCycles v * wgZ (a * b) (r : ℂ) v) :=
    fun u hinv => by
      rw [← smul_eq_mul, ← Matrix.trace_smul, ← Matrix.mul_smul, hM,
        Matrix.mul_sum, Matrix.trace_sum]
      have hterm : ∀ π : Equiv.Perm (Fin 4),
          Matrix.trace (cutPermMatrix cut (classRep u) *
            (wgZ (a * b) (r : ℂ) (perm4Class π) • copyPermMatrix (I := Basis W) π)) =
            wgZ (a * b) (r : ℂ) (perm4Class π) *
              (a ^ cycleCount4 (classRep u * π) * b ^ cycleCount4 π) := fun π => by
        rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, trace_cutPerm_mul_copyPerm]
      rw [Finset.sum_congr rfl fun π _ => hterm π, sum_perm4_by_class]
      have hclass : ∀ v : Perm4Class,
          (∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin 4) => perm4Class π = v),
              wgZ (a * b) (r : ℂ) (perm4Class π) *
                (a ^ cycleCount4 (classRep u * π) * b ^ cycleCount4 π)) =
            classPoly u v a * b ^ classCycles v * wgZ (a * b) (r : ℂ) v := fun v => by
        have hfix : ∀ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin 4) => perm4Class π = v),
            wgZ (a * b) (r : ℂ) (perm4Class π) *
              (a ^ cycleCount4 (classRep u * π) * b ^ cycleCount4 π) =
              (wgZ (a * b) (r : ℂ) v * b ^ classCycles v) * a ^ cycleCount4 (classRep u * π) :=
          fun π hπ => by
            have hv : perm4Class π = v := (Finset.mem_filter.mp hπ).2
            unfold cycleCount4; rw [hv]; ring
        rw [Finset.sum_congr rfl hfix, ← Finset.mul_sum, sum_class_pow_cycleCount4_invol hinv]
        ring
      dsimp only [sumClasses]
      rw [hclass .id, hclass .trans2, hclass .dbl2, hclass .cyc3, hclass .cyc4]
  constructor
  · rw [haarIntegral_cutPurity_eq_trace]
    exact hcontract .trans2 (by decide)
  · rw [haarIntegral_cutPurity_sq_eq_trace]
    exact hcontract .dbl2 (by decide)

/-- **Exact Real First-Moment Identity:** on the actual `frameHaar` integral,
`∫ U, cutPurity cut (ρ.encode U _) ∂frameHaar = invariantPurity |Basis R| |Basis B| r`. -/
theorem haarIntegral_cutPurity_eq_invariantPurity {W R B : Type} [Fintype W] [DecidableEq W]
    [Fintype R] [DecidableEq R] [Fintype B] [DecidableEq B]
    (cut : W ≃ R ⊕ B) (h4 : 4 ≤ Fintype.card (Basis W)) {ρ : Density (Basis W)} {r : ℕ}
    (hr : 0 < r) (horb : Orbit ρ r) :
    (∫ U : Matrix.unitaryGroup (Basis W) ℂ,
        cutPurity cut (ρ.encode U.val (Matrix.mem_unitaryGroup_iff'.mp U.property)) ∂frameHaar) =
      invariantPurity (Fintype.card (Basis R)) (Fintype.card (Basis B)) r := by
  set aR : ℝ := (Fintype.card (Basis R) : ℝ)
  set bR : ℝ := (Fintype.card (Basis B) : ℝ)
  set rR : ℝ := (r : ℝ)
  set DR : ℝ := aR * bR
  have hDR : (4 : ℝ) ≤ DR := by
    have hDnat : Fintype.card (Basis W) = Fintype.card (Basis R) * Fintype.card (Basis B) :=
      cut_card_mul cut
    have : (4 : ℝ) ≤ (Fintype.card (Basis W) : ℝ) := by exact_mod_cast h4
    simpa [DR, aR, bR, hDnat, Nat.cast_mul] using this
  have hrpos : 0 < rR := by change (0 : ℝ) < (r : ℝ); exact_mod_cast hr
  have hQpos : 0 < DR ^ 2 * (DR ^ 2 - 1) * (DR ^ 2 - 4) * (DR ^ 2 - 9) := wgQ_pos_real hDR
  have hE1C := (scaled_haarMoments_eq_contractNum cut h4 hr horb).1
  rw [meanContractNum_poly] at hE1C
  have hE1R : (rR ^ 4 * (DR ^ 2 * (DR ^ 2 - 1) * (DR ^ 2 - 4) * (DR ^ 2 - 9))) *
      (∫ U : Matrix.unitaryGroup (Basis W) ℂ,
        cutPurity cut (ρ.encode U.val (Matrix.mem_unitaryGroup_iff'.mp U.property)) ∂frameHaar) =
      rR ^ 3 * DR ^ 2 * (DR ^ 2 - 4) * (DR ^ 2 - 9) *
        (rR * aR * (bR ^ 2 - 1) + bR * (aR ^ 2 - 1)) := by
    have hre := congrArg Complex.re hE1C
    simpa only [wgQ, DR, aR, bR, rR, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
      ← Complex.ofReal_pow, ← Complex.ofReal_sub, ← Complex.ofReal_add, ← Complex.ofReal_ofNat,
      ← Complex.ofReal_one, Complex.ofReal_re] using hre
  have hdenom_ne : rR ^ 4 * (DR ^ 2 * (DR ^ 2 - 1) * (DR ^ 2 - 4) * (DR ^ 2 - 9)) ≠ 0 := by
    positivity
  have hD2m1 : aR ^ 2 * bR ^ 2 - 1 ≠ 0 := by
    have : (4 : ℝ) ≤ aR * bR := hDR
    nlinarith
  have hr_ne : rR ≠ 0 := hrpos.ne'
  apply mul_left_cancel₀ hdenom_ne
  rw [hE1R]
  unfold invariantPurity
  field_simp [hD2m1, hr_ne]
  ring

/-- **Exact Real Variance Identity:** on the actual `frameHaar` integral,
`E[Y^2] - (invariantPurity a b r)^2` equals the exact rational expression `haarVarianceExpr a b r`. -/
theorem haarVariance_cutPurity_eq {W R B : Type} [Fintype W] [DecidableEq W]
    [Fintype R] [DecidableEq R] [Fintype B] [DecidableEq B]
    (cut : W ≃ R ⊕ B) (h4 : 4 ≤ Fintype.card (Basis W)) {ρ : Density (Basis W)} {r : ℕ}
    (hr : 0 < r) (horb : Orbit ρ r) :
    let a : ℝ := (Fintype.card (Basis R) : ℝ)
    let b : ℝ := (Fintype.card (Basis B) : ℝ)
    let D : ℝ := (Fintype.card (Basis W) : ℝ)
    (∫ U : Matrix.unitaryGroup (Basis W) ℂ,
        (cutPurity cut (ρ.encode U.val (Matrix.mem_unitaryGroup_iff'.mp U.property))) ^ 2 ∂frameHaar) -
      (invariantPurity a b r) ^ 2 =
      (2 * (a ^ 2 - 1) * (b ^ 2 - 1) * (D - r) *
        ((r : ℝ) * (D - r) * (D ^ 2 + 11) - 5 * (D ^ 2 - 1))) /
        ((r : ℝ) ^ 3 * (D ^ 2 - 9) * (D ^ 2 - 4) * (D ^ 2 - 1) ^ 2) := by
  intro a b D
  have hD_eq : D = a * b := by
    change (Fintype.card (Basis W) : ℝ) = (Fintype.card (Basis R) : ℝ) * (Fintype.card (Basis B) : ℝ)
    exact_mod_cast cut_card_mul cut
  have hD4 : (4 : ℝ) ≤ D := by change (4 : ℝ) ≤ (Fintype.card (Basis W) : ℝ); exact_mod_cast h4
  have hrpos : (0 : ℝ) < r := by exact_mod_cast hr
  have hQpos : 0 < D ^ 2 * (D ^ 2 - 1) * (D ^ 2 - 4) * (D ^ 2 - 9) := wgQ_pos_real hD4
  have hD2m1_pos : 0 < D ^ 2 - 1 := by nlinarith
  have hD2m4_pos : 0 < D ^ 2 - 4 := by nlinarith
  have hD2m9_pos : 0 < D ^ 2 - 9 := by nlinarith
  have hD2_pos : 0 < D ^ 2 := by nlinarith
  have hE2C := (scaled_haarMoments_eq_contractNum cut h4 hr horb).2
  have hpoly := varianceContractNum_poly (Fintype.card (Basis R) : ℂ)
    (Fintype.card (Basis B) : ℂ) (r : ℂ)
  rw [← hE2C] at hpoly
  have hpolyR : ((a * b) ^ 2 - 1) *
      (((r : ℝ) ^ 4 * ((a * b) ^ 2 * ((a * b) ^ 2 - 1) * ((a * b) ^ 2 - 4) * ((a * b) ^ 2 - 9))) *
        (∫ U : Matrix.unitaryGroup (Basis W) ℂ,
          (cutPurity cut (ρ.encode U.val (Matrix.mem_unitaryGroup_iff'.mp U.property))) ^ 2
            ∂frameHaar)) -
      (a * b) ^ 2 * ((a * b) ^ 2 - 4) * ((a * b) ^ 2 - 9) *
        (r : ℝ) ^ 2 * ((r : ℝ) * a * (b ^ 2 - 1) + b * (a ^ 2 - 1)) ^ 2 =
      2 * (r : ℝ) * (a * b) ^ 2 * (a ^ 2 - 1) * (b ^ 2 - 1) * (a * b - r) *
        ((r : ℝ) * (a * b - r) * ((a * b) ^ 2 + 11) - 5 * ((a * b) ^ 2 - 1)) := by
    have hre := congrArg Complex.re hpoly
    simpa only [wgQ, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← Complex.ofReal_pow,
      ← Complex.ofReal_sub, ← Complex.ofReal_add, ← Complex.ofReal_ofNat, ← Complex.ofReal_one,
      Complex.ofReal_re] using hre
  rw [← hD_eq] at hpolyR
  set E2 := ∫ U : Matrix.unitaryGroup (Basis W) ℂ,
      (cutPurity cut (ρ.encode U.val (Matrix.mem_unitaryGroup_iff'.mp U.property))) ^ 2 ∂frameHaar
  have hscale_ne : (r : ℝ) ^ 4 * D ^ 2 * (D ^ 2 - 9) * (D ^ 2 - 4) * (D ^ 2 - 1) ^ 2 ≠ 0 := by
    positivity
  have hr_ne : (r : ℝ) ≠ 0 := hrpos.ne'
  have hD2m1_ab : a ^ 2 * b ^ 2 - 1 ≠ 0 := by rw [← mul_pow, ← hD_eq]; exact hD2m1_pos.ne'
  have hden_ne : (r : ℝ) ^ 3 * (D ^ 2 - 9) * (D ^ 2 - 4) * (D ^ 2 - 1) ^ 2 ≠ 0 := by positivity
  have hinv_eq : invariantPurity a b r =
      ((r : ℝ) * a * (b ^ 2 - 1) + b * (a ^ 2 - 1)) / ((r : ℝ) * (D ^ 2 - 1)) := by
    unfold invariantPurity
    have hD2 : a ^ 2 * b ^ 2 = D ^ 2 := by rw [← mul_pow, ← hD_eq]
    rw [hD2]
    field_simp [hr_ne, hD2m1_pos.ne']
  rw [hinv_eq, div_pow]
  have h1 : (E2 - ((r : ℝ) * a * (b ^ 2 - 1) + b * (a ^ 2 - 1)) ^ 2 / ((r : ℝ) * (D ^ 2 - 1)) ^ 2) *
      ((r : ℝ) ^ 4 * D ^ 2 * (D ^ 2 - 9) * (D ^ 2 - 4) * (D ^ 2 - 1) ^ 2) =
      (D ^ 2 - 1) * (((r : ℝ) ^ 4 * (D ^ 2 * (D ^ 2 - 1) * (D ^ 2 - 4) * (D ^ 2 - 9))) * E2) -
      D ^ 2 * (D ^ 2 - 4) * (D ^ 2 - 9) * (r : ℝ) ^ 2 *
        ((r : ℝ) * a * (b ^ 2 - 1) + b * (a ^ 2 - 1)) ^ 2 := by
    rw [sub_mul]
    have h2 : ((r : ℝ) * a * (b ^ 2 - 1) + b * (a ^ 2 - 1)) ^ 2 / ((r : ℝ) * (D ^ 2 - 1)) ^ 2 *
        ((r : ℝ) ^ 4 * D ^ 2 * (D ^ 2 - 9) * (D ^ 2 - 4) * (D ^ 2 - 1) ^ 2) =
        D ^ 2 * (D ^ 2 - 4) * (D ^ 2 - 9) * (r : ℝ) ^ 2 *
          ((r : ℝ) * a * (b ^ 2 - 1) + b * (a ^ 2 - 1)) ^ 2 := by
      field_simp [hr_ne, hD2m1_pos.ne']
    rw [h2]; ring
  have h3 : ((2 * (a ^ 2 - 1) * (b ^ 2 - 1) * (D - r) *
        ((r : ℝ) * (D - r) * (D ^ 2 + 11) - 5 * (D ^ 2 - 1))) /
        ((r : ℝ) ^ 3 * (D ^ 2 - 9) * (D ^ 2 - 4) * (D ^ 2 - 1) ^ 2)) *
      ((r : ℝ) ^ 4 * D ^ 2 * (D ^ 2 - 9) * (D ^ 2 - 4) * (D ^ 2 - 1) ^ 2) =
      2 * (r : ℝ) * D ^ 2 * (a ^ 2 - 1) * (b ^ 2 - 1) * (D - r) *
        ((r : ℝ) * (D - r) * (D ^ 2 + 11) - 5 * (D ^ 2 - 1)) := by
    field_simp [hr_ne, hD2m1_pos.ne', hD2m4_pos.ne', hD2m9_pos.ne']
  exact mul_right_cancel₀ hscale_ne (by rw [h1, h3]; exact hpolyR)

/-! ### Section 5: Boundary Controls (`a = 1`, `b = 1`, `r = D`) and Numerical Discriminator (`D = 4, a = b = 2, r = 1`) -/

/-- Exact rational variance expression evaluated at `(a, b, r)` with `D = a * b`. -/
def haarVarianceExpr (a b r : ℝ) : ℝ :=
  (2 * (a ^ 2 - 1) * (b ^ 2 - 1) * (a * b - r) *
    (r * (a * b - r) * ((a * b) ^ 2 + 11) - 5 * ((a * b) ^ 2 - 1))) /
    (r ^ 3 * ((a * b) ^ 2 - 9) * ((a * b) ^ 2 - 4) * ((a * b) ^ 2 - 1) ^ 2)

/-- Boundary controls: `a = 1`, `b = 1`, and `r = a * b` all yield variance `0`,
with respective means `1`, `1 / r`, and `1 / a`. -/
theorem control_boundaries (a b r : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (hr : r ≠ 0)
    (hb1 : b ^ 2 - 1 ≠ 0) (ha1 : a ^ 2 - 1 ≠ 0) (hab1 : a ^ 2 * b ^ 2 - 1 ≠ 0) :
    (haarVarianceExpr 1 b r = 0 ∧ invariantPurity 1 b r = 1) ∧
    (haarVarianceExpr a 1 r = 0 ∧ invariantPurity a 1 r = r⁻¹) ∧
    (haarVarianceExpr a b (a * b) = 0 ∧ invariantPurity a b (a * b) = a⁻¹) := by
  refine ⟨⟨by simp [haarVarianceExpr], ?_⟩, ⟨by simp [haarVarianceExpr], ?_⟩,
    ⟨by simp [haarVarianceExpr], ?_⟩⟩
  · unfold invariantPurity; field_simp [hb1]; ring
  · unfold invariantPurity; field_simp [ha1, hr]; ring
  · unfold invariantPurity; field_simp [ha, hb, hab1]; ring

/-- Decisive numerical discriminator (`D = 4, a = 2, b = 2, r = 1`):
`E[Y] = 4 / 5`, `E[Y^2] = 23 / 35`, `Var(Y) = 3 / 175`. -/
theorem control_four_two_two_one :
    invariantPurity 2 2 1 = (4 : ℝ) / 5 ∧
    (secondContractNum 2 2 1 / ((1 : ℂ) ^ 4 * wgQ (2 * 2))) = (23 : ℂ) / 35 ∧
    haarVarianceExpr 2 2 1 = (3 : ℝ) / 175 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold invariantPurity; norm_num
  · simp only [secondContractNum, sumClasses, classCycles, wgZ, wgW, wgQ, classPoly]; norm_num
  · unfold haarVarianceExpr; norm_num

end SixBirdsBH.Limits.Hiddenness.HaarVariance
