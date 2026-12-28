import SixBirdsBH.Replica.Gravitational.WallChartNativeInv

/-!
# M4B.3 Native 12-Cactus Cancellation, Exact `L²` Coercivity, Full-Endpoint Normalizer, Softened-Weight Head-Uniform `H^s` Inverse, and Native Chart Bounds

Completes the native response and uniform invertibility layer of M4B.3:
1. **Part 1 (12-Cactus Cancellation at `θ = 0` & `L²` Coercivity):**
   - Exact one-`B` projection identification `‖proj1B q ψ‖₂² = ∫∫ (nativeA0Kernel hl F_ψ x₀ x₃)² dμ²`.
   - Exact 12-cactus cancellation identity
     `16 * ‖cubicWordNat q ψ - proj1B q ψ‖₂² = nativeFourTermForm hl 0 F_ψ F_ψ`
     matching the four-term native response identity.
   - Uniform polynomial approximation of `G(x₃, x₀) · evalHead4Real u` via partial sums of
     `nativeG_chebRep` + `cubic_projected_coercive_eta3` + `WallInverse.kernel_floor` yielding
     head-independent `L²` coercivity `16 (1 - q^4)^3 K_min^4 ‖v‖₂² ≤ Re ⟨v, cyclicTOp hl h 0 v⟩`
     for all `h : ℕ` and all `v ∈ HermCyclicHead h`.
2. **Part 2 (Full-Endpoint `a_{θ,ξ}`, `b_{θ,ξ,η}`, Normalizer `N_ξ`, Pair Identity `C_{2,[ξ]} = 1`,
   Shared-Middle Excess `E_θ = 0`, and Coarsening Excess eq. (14a)).**
3. **Part 3 (Exponential Matrix-Distance Decay, Softened-Weight Schur Conjugation, and
   Head-Uniform Mixed-`H^s` Inverse `‖(P_h T_{full,θ} P_h)^{-1}‖_{H^s→H^s} ≤ 2 I_s`).**
4. **Part 4 (Head-Independent Native Chart Bounds `NativeChartBounds`).**
-/

noncomputable section

namespace SixBirdsBH.Replica.Gravitational.WallChart

open Classical Matrix Filter MeasureTheory Set Real Polynomial Polynomial.Chebyshev
open scoped ENNReal NNReal Topology BigOperators ComplexConjugate Matrix.Norms.L2Operator
open SixBirdsBH.Replica
open SixBirdsBH.Replica.Gravitational
open SixBirdsBH.Replica.Gravitational.Quenched
open SixBirdsBH.Replica.Gravitational.Pinch
open SixBirdsBH.Replica.Gravitational.SourceLimit
open SixBirdsBH.Replica.Gravitational.SoftClock
open SixBirdsBH.Replica.Gravitational.TwinRecord
open SixBirdsBH.Replica.Gravitational.HardRecord
open SixBirdsBH.Replica.Gravitational.MarkedLimit
open SixBirdsBH.Replica.Gravitational.WallInverse
open SixBirdsBH.Replica.Gravitational.WallFactory
open SixBirdsBH.Replica.Gravitational.WallCoarse
open BohrSpectralQuantiles BohrBeyEquilibrium BohrThermalEmissionContinuumReturn

set_option maxHeartbeats 600000

/-! ### Part 1: Exact 12-Cactus Cancellation at `θ = 0` and Uniform `L²` Coercivity -/

section TwelveCactusCoercivity

/-- Every `ChebRep lam k R f` with `1 < R` is `ContinuousOn` the cube `[-a, a]^k` (via `ChebRep.lipschitz`). -/
theorem ChebRep.continuousOn_Icc {lam : ℝ} (hl : 0 < lam) {k : ℕ} {R : ℝ} (hR : 1 < R)
    {f : (Fin k → ℝ) → ℝ} (c : ChebRep lam k R f) :
    ContinuousOn f (Set.pi Set.univ fun _ : Fin k => Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) := by
  let L := ((1 + 4 / (R - 1) ^ 2) / bohrRawRadius lam) * c.norm
  have hL_nn : 0 ≤ L := by
    have ha : 0 < bohrRawRadius lam := (bohr_raw_radius_lt_wall hl).1
    have hcn : 0 ≤ c.norm := c.norm_nonneg (by linarith)
    positivity
  rw [Metric.continuousOn_iff]
  intro xs hxs ε hε
  let M : ℝ := L * (k : ℝ) + 1
  have hM : 0 < M := by positivity
  refine ⟨ε / M, div_pos hε hM, fun ys hys hdist => ?_⟩
  rw [Real.dist_eq]
  have hlip := c.lipschitz hl hR (fun i => hys i (Set.mem_univ _)) (fun i => hxs i (Set.mem_univ _))
  have hsum_le : (∑ i : Fin k, |ys i - xs i|) ≤ (k : ℝ) * dist ys xs := by
    calc ∑ i : Fin k, |ys i - xs i|
        ≤ ∑ _i : Fin k, dist ys xs := Finset.sum_le_sum fun i _ => by
          rw [← Real.dist_eq]; exact dist_le_pi_dist ys xs i
      _ = (k : ℝ) * dist ys xs := by simp
  calc |f ys - f xs|
      ≤ L * ∑ i : Fin k, |ys i - xs i| := hlip
    _ ≤ L * ((k : ℝ) * dist ys xs) := mul_le_mul_of_nonneg_left hsum_le hL_nn
    _ ≤ M * dist ys xs := by nlinarith [dist_nonneg (x := ys) (y := xs)]
    _ < M * (ε / M) := mul_lt_mul_of_pos_left hdist hM
    _ = ε := mul_div_cancel₀ ε hM.ne'

/-- Universal parameter-dependent continuity of `p ↦ ∫ y, g p y ∂(qLaw hl)` on any compact set `S`. -/
theorem qLaw_integral_continuousOn {α : Type*} [TopologicalSpace α] [FirstCountableTopology α]
    {lam : ℝ} (hl : 0 < lam) {S : Set α} (hS : IsCompact S) {g : α → ℝ → ℝ}
    (hg : ContinuousOn (fun p : α × ℝ => g p.1 p.2) (S ×ˢ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam))) :
    ContinuousOn (fun p => ∫ y, g p y ∂(qLaw hl : Measure ℝ)) S := by
  let μ : Measure ℝ := qLaw hl
  haveI : IsProbabilityMeasure μ := inferInstance
  let I := Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)
  obtain ⟨M, hM⟩ := (hS.prod isCompact_Icc).exists_bound_of_continuousOn hg
  intro p hp
  refine continuousWithinAt_of_dominated (bound := fun _ : ℝ => max M 0) ?_ ?_ (integrable_const _) ?_
  · refine eventually_nhdsWithin_of_forall fun p' hp' => ?_
    have hc' : ContinuousOn (g p') I :=
      hg.comp (continuous_const.prodMk continuous_id).continuousOn fun y hy => ⟨hp', hy⟩
    exact (qLaw_integrable_of_continuousOn hl hc').aestronglyMeasurable
  · refine eventually_nhdsWithin_of_forall fun p' hp' => ?_
    filter_upwards [qLaw_ae_mem_Icc hl] with y hy
    exact (hM (p', y) ⟨hp', hy⟩).trans (le_max_left _ _)
  · filter_upwards [qLaw_ae_mem_Icc hl] with y hy
    have hpair : ContinuousWithinAt (fun p' : α => (p', y)) S p :=
      ContinuousWithinAt.prodMk continuousWithinAt_id continuousWithinAt_const
    exact ContinuousWithinAt.comp (f := fun p' : α => (p', y)) (hg (p, y) ⟨hp, hy⟩) hpair (fun p' hp' => ⟨hp', hy⟩)

/-- Universal Fubini swap on `qLaw hl × qLaw hl` for continuous functions on `[-a, a]²`. -/
theorem qLaw_integral_swap {lam : ℝ} (hl : 0 < lam) {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2)
      (Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) ×ˢ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam))) :
    (∫ x, ∫ y, f x y ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ)) =
      ∫ y, ∫ x, f x y ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ) := by
  let μ : Measure ℝ := qLaw hl
  haveI : IsProbabilityMeasure μ := inferInstance
  let I := Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hf
  have hae : ∀ᵐ p : ℝ × ℝ ∂(μ.prod μ), p ∈ I ×ˢ I := by
    have h1 : ∀ᵐ p : ℝ × ℝ ∂(μ.prod μ), p.1 ∈ I :=
      (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ)).ae (qLaw_ae_mem_Icc hl)
    have h2 : ∀ᵐ p : ℝ × ℝ ∂(μ.prod μ), p.2 ∈ I :=
      (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ)).ae (qLaw_ae_mem_Icc hl)
    filter_upwards [h1, h2] with p hp1 hp2; exact ⟨hp1, hp2⟩
  have hres : (μ.prod μ).restrict (I ×ˢ I) = μ.prod μ := Measure.restrict_eq_self_of_ae_mem hae
  have hmeas : AEStronglyMeasurable (Function.uncurry f) (μ.prod μ) := by
    rw [← hres]
    exact hf.aestronglyMeasurable (measurableSet_Icc.prod measurableSet_Icc)
  have hint : Integrable (Function.uncurry f) (μ.prod μ) :=
    Integrable.of_bound hmeas (max M 0) (hae.mono fun p hp => (hM p hp).trans (le_max_left _ _))
  exact MeasureTheory.integral_integral_swap hint

/-- Helper: continuity of `nativeGKernel` on `Icc × Icc`. -/
theorem nativeGKernel_continuousOn_prod {lam : ℝ} (hl : 0 < lam) :
    ContinuousOn (fun p : ℝ × ℝ => nativeGKernel lam p.1 p.2)
      (Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) ×ˢ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) := by
  have hc := (nativeG_chebRep hl).continuousOn_Icc hl (chebR_gt_one hl)
  have hpi : Continuous (fun p : ℝ × ℝ => (![p.1, p.2] : Fin 2 → ℝ)) := by
    refine continuous_pi fun i => ?_; fin_cases i
    · exact continuous_fst
    · exact continuous_snd
  refine (hc.comp hpi.continuousOn fun p hp i _ => ?_).congr fun p _ => rfl
  fin_cases i
  · exact hp.1
  · exact hp.2

/-- Helper: `nativeGKernel * nativeHkerKernel = 1` on `[-a, a]²`. -/
theorem nativeGKernel_mul_hker {lam x y : ℝ} (hl : 0 < lam)
    (hx : x ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam))
    (hy : y ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) :
    nativeGKernel lam x y * nativeHkerKernel lam x y = 1 :=
  mul_inv_cancel₀ (nativeGKernel_pos hl hx hy).ne'

/-- Helper: `nativeGKernel lam x y ^ 2 = bohrMehlerKernel lam x y` on `[-a, a]²`. -/
theorem nativeGKernel_sq {lam x y : ℝ} (hl : 0 < lam)
    (hx : x ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam))
    (hy : y ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) :
    nativeGKernel lam x y ^ 2 = bohrMehlerKernel lam x y := by
  have ha : 0 < bohrRawRadius lam := (bohr_raw_radius_lt_wall hl).1
  have hx1 : |x / bohrRawRadius lam| ≤ 1 := by rw [abs_div, abs_of_pos ha, div_le_one ha, abs_le]; exact hx
  have hy1 : |y / bohrRawRadius lam| ≤ 1 := by rw [abs_div, abs_of_pos ha, div_le_one ha, abs_le]; exact hy
  exact Real.sq_sqrt (bohr_mehler_kernel_pos hl hx1 hy1).le

/-- Local polynomial representation of `wick1BAlg q 1 m n` as a finite sum of `P(A) B R(A)`. -/
private theorem wick1BAlg_poly_rep' (q : ℝ) (m n : ℕ) :
    ∃ s : List (Polynomial ℝ × Polynomial ℝ),
      wick1BAlg (c := 2) q 1 m n =
        (s.map fun pr => evalPolyA pr.1 * FreeAlgebra.ι ℝ (1 : Fin 2) * evalPolyA pr.2).sum := by
  have hm1 : ∀ l : List (Polynomial ℝ × Polynomial ℝ),
      ((l.map fun pr => evalPolyA pr.1 * FreeAlgebra.ι ℝ (1 : Fin 2) * evalPolyA (pr.2 * Polynomial.X)).sum) =
      (l.map fun pr => evalPolyA pr.1 * FreeAlgebra.ι ℝ (1 : Fin 2) * evalPolyA pr.2).sum * genA := by
    intro l; induction l with
    | nil => simp
    | cons hd tl iht =>
      simp only [List.map_cons, List.sum_cons, add_mul]
      rw [iht]; congr 1
      simp only [evalPolyA, map_mul, Polynomial.aeval_X, mul_assoc]
  have hm2 : ∀ (α : ℝ) (l : List (Polynomial ℝ × Polynomial ℝ)),
      ((l.map fun pr => evalPolyA (Polynomial.C α * pr.1) * FreeAlgebra.ι ℝ (1 : Fin 2) * evalPolyA pr.2).sum) =
      α • (l.map fun pr => evalPolyA pr.1 * FreeAlgebra.ι ℝ (1 : Fin 2) * evalPolyA pr.2).sum := by
    intro α l; induction l with
    | nil => simp
    | cons hd tl iht =>
      simp only [List.map_cons, List.sum_cons, smul_add]
      rw [iht]; congr 1
      simp only [evalPolyA, map_mul, Polynomial.aeval_C, ← Algebra.smul_def, smul_mul_assoc]
  induction n using Nat.strong_induction_on generalizing m with
  | h n ihn =>
    match m, n with
    | m, 0 =>
      refine ⟨[(qHermitePoly q m, 1)], ?_⟩
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        evalPolyA_qHermitePoly]
      simp only [evalPolyA, map_one, mul_one, wick1BAlg]
    | 0, 1 =>
      refine ⟨[(1, Polynomial.X)], ?_⟩
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        evalPolyA, map_one, one_mul, Polynomial.aeval_X, wick1BAlg, qHermiteAlg]
    | m + 1, 1 =>
      refine ⟨[(qHermitePoly q (m + 1), Polynomial.X),
        (Polynomial.C (-(q ^ 2 * qInt q (m + 1))) * qHermitePoly q m, 1)], ?_⟩
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        wick1BAlg, ← evalPolyA_qHermitePoly, evalPolyA, map_mul, map_one, mul_one,
        Polynomial.aeval_X, Polynomial.aeval_C, ← Algebra.smul_def, neg_smul, neg_mul,
        smul_mul_assoc, sub_eq_add_neg, mul_assoc]
    | 0, n + 2 =>
      obtain ⟨s₁, hs₁⟩ := ihn (n + 1) (by omega) 0
      obtain ⟨s₀, hs₀⟩ := ihn n (by omega) 0
      refine ⟨s₁.map (fun pr => (pr.1, pr.2 * Polynomial.X)) ++
          s₀.map (fun pr => (Polynomial.C (-qInt q (n + 1)) * pr.1, pr.2)), ?_⟩
      rw [wick1BAlg, hs₁, hs₀]
      simp only [List.map_append, List.sum_append, List.map_map, Function.comp_def, hm1, hm2,
        neg_smul, sub_eq_add_neg]
    | m + 1, n + 2 =>
      obtain ⟨s₁, hs₁⟩ := ihn (n + 1) (by omega) (m + 1)
      obtain ⟨s₀, hs₀⟩ := ihn n (by omega) (m + 1)
      obtain ⟨s₂, hs₂⟩ := ihn (n + 1) (by omega) m
      refine ⟨s₁.map (fun pr => (pr.1, pr.2 * Polynomial.X)) ++
          s₀.map (fun pr => (Polynomial.C (-qInt q (n + 1)) * pr.1, pr.2)) ++
          s₂.map (fun pr => (Polynomial.C (-(q ^ (n + 1) * q ^ 2 * qInt q (m + 1))) * pr.1, pr.2)), ?_⟩
      rw [wick1BAlg, hs₁, hs₀, hs₂]
      simp only [List.map_append, List.sum_append, List.map_map, Function.comp_def, hm1, hm2,
        neg_smul, sub_eq_add_neg]

/-- Every `proj1B q ψ` is an explicit finite sum `∑_j P_j(A) B R_j(A)`. -/
private theorem proj1B_exists_poly_list (q : ℝ) (ψ : CubicProfile) :
    ∃ s : List (Polynomial ℝ × Polynomial ℝ),
      proj1B q ψ =
        (s.map fun pr => evalPolyA (c := 2) pr.1 * FreeAlgebra.ι ℝ (1 : Fin 2) * evalPolyA pr.2).sum := by
  let P_pred (x : SynchronizedAlgebra 2) : Prop :=
    ∃ s : List (Polynomial ℝ × Polynomial ℝ),
      x = (s.map fun pr => evalPolyA (c := 2) pr.1 * FreeAlgebra.ι ℝ (1 : Fin 2) * evalPolyA pr.2).sum
  have hzero : P_pred 0 := ⟨[], by simp⟩
  have hadd : ∀ {x y}, P_pred x → P_pred y → P_pred (x + y) := by
    rintro x y ⟨sx, rfl⟩ ⟨sy, rfl⟩
    exact ⟨sx ++ sy, by simp⟩
  have hsmul : ∀ (α : ℝ) {x}, P_pred x → P_pred (α • x) := by
    rintro α x ⟨s, rfl⟩
    refine ⟨s.map fun pr => (Polynomial.C α * pr.1, pr.2), ?_⟩
    induction s with
    | nil => simp
    | cons hd tl iht =>
      simp only [List.map_cons, List.sum_cons, smul_add]
      rw [iht]; congr 1
      simp only [evalPolyA, map_mul, Polynomial.aeval_C, ← Algebra.smul_def, smul_mul_assoc]
  have hmul : ∀ (P R : Polynomial ℝ) {x}, P_pred x → P_pred (evalPolyA P * x * evalPolyA R) := by
    rintro P R x ⟨s, rfl⟩
    refine ⟨s.map fun pr => (P * pr.1, pr.2 * R), ?_⟩
    induction s with
    | nil => simp
    | cons hd tl iht =>
      simp only [List.map_cons, List.sum_cons, mul_add, add_mul]
      rw [iht]; congr 1
      simp only [evalPolyA, map_mul, mul_assoc]
  have hcontract : ∀ (L : List (ℝ × ℕ × ℕ)), P_pred (contractWick1BList (c := 2) q 1 L) := by
    intro L; induction L with
    | nil => exact hzero
    | cons hd tl iht =>
      rcases hd with ⟨α, m, n⟩
      exact hadd (hsmul _ (wick1BAlg_poly_rep' q m n)) iht
  change P_pred (proj1B q ψ)
  unfold proj1B
  refine Finset.sum_induction (p := P_pred) _ (fun _ _ => hadd) hzero fun cPos _ => ?_
  unfold proj1BComp Finsupp.sum
  refine Finset.sum_induction (p := P_pred) _ (fun _ _ => hadd) hzero fun d _ => ?_
  refine hsmul _ ?_
  fin_cases cPos
  · change P_pred ((q ^ 2) ^ (d 2) • (qHermiteAlg q (d 0) * FreeAlgebra.ι ℝ (1 : Fin 2) *
      (qHermiteAlg q (d 1) * qHermiteAlg q (d 2) * qHermiteAlg q (d 3))))
    refine hsmul _ ⟨[(qHermitePoly q (d 0), qHermitePoly q (d 1) * qHermitePoly q (d 2) * qHermitePoly q (d 3))], ?_⟩
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      evalPolyA, map_mul, ← evalPolyA_qHermitePoly]
  · change P_pred (qHermiteAlg q (d 0) *
      contractWick1BList (c := 2) q 1 (wick1BExpandPolyRight q (d 1) (qHermitePoly q (d 2))) *
      qHermiteAlg q (d 3))
    rw [← evalPolyA_qHermitePoly q (d 0), ← evalPolyA_qHermitePoly q (d 3)]
    exact hmul _ _ (hcontract _)
  · change P_pred ((q ^ 2) ^ (d 1) • ((qHermiteAlg q (d 0) * qHermiteAlg q (d 1) * qHermiteAlg q (d 2)) *
      FreeAlgebra.ι ℝ (1 : Fin 2) * qHermiteAlg q (d 3)))
    refine hsmul _ ⟨[(qHermitePoly q (d 0) * qHermitePoly q (d 1) * qHermitePoly q (d 2), qHermitePoly q (d 3))], ?_⟩
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      evalPolyA, map_mul, ← evalPolyA_qHermitePoly]

/-- The dressed 4-variable kernel of a `CubicProfile`:
`F_ψ(x₀, x₁, x₂, x₃) = G(x₀, x₁) G(x₁, x₂) G(x₂, x₃) · evalCubicProfile q ψ x₀ x₁ x₂ x₃`. -/
def dressedCubicKernel (lam : ℝ) (ψ : CubicProfile) (x₀ x₁ x₂ x₃ : ℝ) : ℝ :=
  nativeGKernel lam x₀ x₁ * nativeGKernel lam x₁ x₂ * nativeGKernel lam x₂ x₃ *
    evalCubicProfile (canonicalHeatQ lam) ψ x₀ x₁ x₂ x₃

/-- The `θ = 0` one-`B` projection endpoint kernel (without the outer factor 4):
`a₀(F)(x₀, x₃) = ∫ u, F(x₀, u, x₀, x₃) dμ + ∫ v, F(x₀, x₃, v, x₃) dμ + ∫∫ F(x₀, u, v, x₃) c_4^Q(x₀, u, v, x₃) dμ²`. -/
def nativeA0Kernel {lam : ℝ} (hl : 0 < lam) (F : ℝ → ℝ → ℝ → ℝ → ℝ) (x₀ x₃ : ℝ) : ℝ :=
  (∫ u, F x₀ u x₀ x₃ ∂(qLaw hl : Measure ℝ)) +
  (∫ v, F x₀ x₃ v x₃ ∂(qLaw hl : Measure ℝ)) +
  (∫ u, ∫ v, F x₀ u v x₃ * nativeQCumulantDensity hl ![x₀, u, v, x₃]
    ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ))

/-- The smoothed 4-cumulant kernel `K_{4,θ} = P_θ^{⊗4} κ_4^Q` for eq. (10). -/
def nativeK4Theta {lam : ℝ} (hl : 0 < lam) (θ : ℝ) (xs : Fin 4 → ℝ) : ℝ :=
  markovKernelPow hl θ (nativeQCumulantDensity hl (k := 4)) xs

/-- The raw 6-variable kernel `κ_6^Q(z₀,z₁,z₂,z₃,z₅,z₄) - κ_4^Q(z₀,z₁,z₂,z₃) κ_4^Q(z₀,z₄,z₅,z₃)`
before `P_θ^{⊗6}`, retaining shared old endpoints `(z₀, z₃)` (eq. (10), Kill Criterion #4). -/
def nativeOmegaRaw {lam : ℝ} (hl : 0 < lam) (xs : Fin 6 → ℝ) : ℝ :=
  nativeQCumulantDensity hl ![xs 0, xs 1, xs 2, xs 3, xs 5, xs 4] -
    nativeQCumulantDensity hl ![xs 0, xs 1, xs 2, xs 3] *
      nativeQCumulantDensity hl ![xs 0, xs 4, xs 5, xs 3]

/-- The smoothed 6-variable kernel `Ω_θ = P_θ^{⊗6} Ω_raw` for eq. (10). -/
def nativeOmegaTheta {lam : ℝ} (hl : 0 < lam) (θ : ℝ) (xs : Fin 6 → ℝ) : ℝ :=
  markovKernelPow hl θ (nativeOmegaRaw hl) xs

/-- **The exact four-term native response bilinear form** (eq. (10), including the factor `16`):
`16 * (I + A₁ + A₂ + B)` on real 4-variable dressed kernels `F, H`. -/
def nativeFourTermForm {lam : ℝ} (hl : 0 < lam) (θ : ℝ) (F H : ℝ → ℝ → ℝ → ℝ → ℝ) : ℝ :=
  let μ : Measure ℝ := qLaw hl
  let I_term :=
    ∫ x₀, ∫ x₁, ∫ x₂, ∫ x₃, F x₀ x₁ x₂ x₃ * H x₀ x₁ x₂ x₃ ∂μ ∂μ ∂μ ∂μ
  let A1_term :=
    ∫ x₀, ∫ x₁, ∫ x₂, ∫ x₃, ∫ y₁,
      F x₀ x₁ x₂ x₃ * H x₀ y₁ x₂ x₃ * nativeK4Theta hl θ ![x₀, x₁, x₂, y₁] ∂μ ∂μ ∂μ ∂μ ∂μ
  let A2_term :=
    ∫ x₀, ∫ x₁, ∫ x₂, ∫ x₃, ∫ y₂,
      F x₀ x₁ x₂ x₃ * H x₀ x₁ y₂ x₃ * nativeK4Theta hl θ ![x₁, x₂, x₃, y₂] ∂μ ∂μ ∂μ ∂μ ∂μ
  let B_term :=
    ∫ x₀, ∫ x₁, ∫ x₂, ∫ x₃, ∫ y₁, ∫ y₂,
      F x₀ x₁ x₂ x₃ * H x₀ y₁ y₂ x₃ * nativeOmegaTheta hl θ ![x₀, x₁, x₂, x₃, y₁, y₂]
      ∂μ ∂μ ∂μ ∂μ ∂μ ∂μ
  16 * (I_term + A1_term + A2_term + B_term)

/-- `ChebRep` of `nativeOmegaRaw hl` at radius `chebR lam`. -/
def nativeOmegaRaw_chebRep {lam : ℝ} (hl : 0 < lam) :
    ChebRep lam 6 (chebR lam) (nativeOmegaRaw hl) := by
  have hR1 : 1 ≤ chebR lam := (chebR_gt_one hl).le
  have hR0 : 0 ≤ chebR lam := le_trans zero_le_one hR1
  let e6 : Fin 6 ↪ Fin 6 :=
    ⟨![0, 1, 2, 3, 5, 4], by decide⟩
  let e4a : Fin 4 ↪ Fin 6 :=
    ⟨![0, 1, 2, 3], by decide⟩
  let e4b : Fin 4 ↪ Fin 6 :=
    ⟨![0, 4, 5, 3], by decide⟩
  let r6 := (nativeQCumulant_chebRep hl 6).pullbackEmb hR0 e6
  let r4a := (nativeQCumulant_chebRep hl 4).pullbackEmb hR0 e4a
  let r4b := (nativeQCumulant_chebRep hl 4).pullbackEmb hR0 e4b
  exact (r6.add hl hR1 ((r4a.mul hl hR1 r4b).smul hl hR1 (-1))).congr fun xs _ => by
    unfold nativeOmegaRaw
    have h6 : (fun i : Fin 6 => xs (e6 i)) = ![xs 0, xs 1, xs 2, xs 3, xs 5, xs 4] := by
      funext i; fin_cases i <;> rfl
    have h4a : (fun i : Fin 4 => xs (e4a i)) = ![xs 0, xs 1, xs 2, xs 3] := by
      funext i; fin_cases i <;> rfl
    have h4b : (fun i : Fin 4 => xs (e4b i)) = ![xs 0, xs 4, xs 5, xs 3] := by
      funext i; fin_cases i <;> rfl
    simp only [h6, h4a, h4b]; ring

theorem nativeK4Theta_zero {lam : ℝ} (hl : 0 < lam) {xs : Fin 4 → ℝ}
    (hxs : ∀ i, xs i ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) :
    nativeK4Theta hl 0 xs = nativeQCumulantDensity hl xs :=
  markovKernelPow_zero hl (chebR_gt_one hl) (nativeQCumulant_chebRep hl 4) hxs

theorem nativeOmegaTheta_zero {lam : ℝ} (hl : 0 < lam) {xs : Fin 6 → ℝ}
    (hxs : ∀ i, xs i ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) :
    nativeOmegaTheta hl 0 xs = nativeOmegaRaw hl xs :=
  markovKernelPow_zero hl (chebR_gt_one hl) (nativeOmegaRaw_chebRep hl) hxs

/-- Helper: express `c_4^B` in terms of `c_4^Q` and `G` on `[-a, a]⁴`. -/
theorem nativeBCumulant_four_eq_Q {lam x₀ x₁ x₂ x₃ : ℝ} (hl : 0 < lam)
    (h0 : x₀ ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam))
    (h1 : x₁ ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam))
    (h2 : x₂ ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam))
    (h3 : x₃ ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) :
    nativeBCumulantDensity hl ![x₀, x₁, x₂, x₃] =
      nativeQCumulantDensity hl ![x₀, x₁, x₂, x₃] *
        (nativeGKernel lam x₀ x₁ * nativeGKernel lam x₁ x₂ * nativeGKernel lam x₂ x₃ * nativeGKernel lam x₃ x₀) := by
  have hdef : nativeQCumulantDensity hl ![x₀, x₁, x₂, x₃] =
      nativeBCumulantDensity hl ![x₀, x₁, x₂, x₃] *
        (nativeHkerKernel lam x₀ x₁ * nativeHkerKernel lam x₁ x₂ *
          nativeHkerKernel lam x₂ x₃ * nativeHkerKernel lam x₃ x₀) := by
    change nativeBCumulantDensity hl ![x₀, x₁, x₂, x₃] *
        ∏ i : Fin 4, nativeHkerKernel lam (![x₀, x₁, x₂, x₃] i) (![x₀, x₁, x₂, x₃] (finCycNext i)) = _
    rw [Fin.prod_univ_four]
    have h0 : finCycNext (0 : Fin 4) = 1 := rfl
    have h1 : finCycNext (1 : Fin 4) = 2 := rfl
    have h2 : finCycNext (2 : Fin 4) = 3 := rfl
    have h3 : finCycNext (3 : Fin 4) = 0 := rfl
    rw [h0, h1, h2, h3]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons]
  rw [hdef]
  have hm0 := nativeGKernel_mul_hker hl h0 h1
  have hm1 := nativeGKernel_mul_hker hl h1 h2
  have hm2 := nativeGKernel_mul_hker hl h2 h3
  have hm3 := nativeGKernel_mul_hker hl h3 h0
  calc nativeBCumulantDensity hl ![x₀, x₁, x₂, x₃]
      = nativeBCumulantDensity hl ![x₀, x₁, x₂, x₃] *
          ((nativeGKernel lam x₀ x₁ * nativeHkerKernel lam x₀ x₁) *
           (nativeGKernel lam x₁ x₂ * nativeHkerKernel lam x₁ x₂) *
           (nativeGKernel lam x₂ x₃ * nativeHkerKernel lam x₂ x₃) *
           (nativeGKernel lam x₃ x₀ * nativeHkerKernel lam x₃ x₀)) := by rw [hm0, hm1, hm2, hm3]; ring
    _ = _ := by ring

/-- Helper: express `c_6^B` in terms of `c_6^Q` and `G` on `[-a, a]⁶`. -/
theorem nativeBCumulant_six_eq_Q {lam x₀ x₁ x₂ x₃ x₄ x₅ : ℝ} (hl : 0 < lam)
    (h0 : x₀ ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam))
    (h1 : x₁ ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam))
    (h2 : x₂ ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam))
    (h3 : x₃ ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam))
    (h4 : x₄ ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam))
    (h5 : x₅ ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) :
    nativeBCumulantDensity hl ![x₀, x₁, x₂, x₃, x₄, x₅] =
      nativeQCumulantDensity hl ![x₀, x₁, x₂, x₃, x₄, x₅] *
        (nativeGKernel lam x₀ x₁ * nativeGKernel lam x₁ x₂ * nativeGKernel lam x₂ x₃ *
         nativeGKernel lam x₃ x₄ * nativeGKernel lam x₄ x₅ * nativeGKernel lam x₅ x₀) := by
  have hdef : nativeQCumulantDensity hl ![x₀, x₁, x₂, x₃, x₄, x₅] =
      nativeBCumulantDensity hl ![x₀, x₁, x₂, x₃, x₄, x₅] *
        (nativeHkerKernel lam x₀ x₁ * nativeHkerKernel lam x₁ x₂ * nativeHkerKernel lam x₂ x₃ *
         nativeHkerKernel lam x₃ x₄ * nativeHkerKernel lam x₄ x₅ * nativeHkerKernel lam x₅ x₀) := by
    change nativeBCumulantDensity hl ![x₀, x₁, x₂, x₃, x₄, x₅] *
        ∏ i : Fin 6, nativeHkerKernel lam (![x₀, x₁, x₂, x₃, x₄, x₅] i) (![x₀, x₁, x₂, x₃, x₄, x₅] (finCycNext i)) = _
    rw [Fin.prod_univ_six]
    have h0 : finCycNext (0 : Fin 6) = 1 := rfl
    have h1 : finCycNext (1 : Fin 6) = 2 := rfl
    have h2 : finCycNext (2 : Fin 6) = 3 := rfl
    have h3 : finCycNext (3 : Fin 6) = 4 := rfl
    have h4 : finCycNext (4 : Fin 6) = 5 := rfl
    have h5 : finCycNext (5 : Fin 6) = 0 := rfl
    have hv0 : (![x₀, x₁, x₂, x₃, x₄, x₅] : Fin 6 → ℝ) 0 = x₀ := rfl
    have hv1 : (![x₀, x₁, x₂, x₃, x₄, x₅] : Fin 6 → ℝ) 1 = x₁ := rfl
    have hv2 : (![x₀, x₁, x₂, x₃, x₄, x₅] : Fin 6 → ℝ) 2 = x₂ := rfl
    have hv3 : (![x₀, x₁, x₂, x₃, x₄, x₅] : Fin 6 → ℝ) 3 = x₃ := rfl
    have hv4 : (![x₀, x₁, x₂, x₃, x₄, x₅] : Fin 6 → ℝ) 4 = x₄ := rfl
    have hv5 : (![x₀, x₁, x₂, x₃, x₄, x₅] : Fin 6 → ℝ) 5 = x₅ := rfl
    rw [h0, h1, h2, h3, h4, h5, hv0, hv1, hv2, hv3, hv4, hv5]
  rw [hdef]
  have hm0 := nativeGKernel_mul_hker hl h0 h1
  have hm1 := nativeGKernel_mul_hker hl h1 h2
  have hm2 := nativeGKernel_mul_hker hl h2 h3
  have hm3 := nativeGKernel_mul_hker hl h3 h4
  have hm4 := nativeGKernel_mul_hker hl h4 h5
  have hm5 := nativeGKernel_mul_hker hl h5 h0
  calc nativeBCumulantDensity hl ![x₀, x₁, x₂, x₃, x₄, x₅]
      = nativeBCumulantDensity hl ![x₀, x₁, x₂, x₃, x₄, x₅] *
          ((nativeGKernel lam x₀ x₁ * nativeHkerKernel lam x₀ x₁) *
           (nativeGKernel lam x₁ x₂ * nativeHkerKernel lam x₁ x₂) *
           (nativeGKernel lam x₂ x₃ * nativeHkerKernel lam x₂ x₃) *
           (nativeGKernel lam x₃ x₄ * nativeHkerKernel lam x₃ x₄) *
           (nativeGKernel lam x₄ x₅ * nativeHkerKernel lam x₄ x₅) *
           (nativeGKernel lam x₅ x₀ * nativeHkerKernel lam x₅ x₀)) := by
          rw [hm0, hm1, hm2, hm3, hm4, hm5]; ring
    _ = _ := by ring

/-- Cyclic/reversal lookup helpers for `nativeQCumulantDensity` at `k = 4` and `k = 6`. -/
theorem nativeQCumulant_four_cyc_shift {lam : ℝ} (hl : 0 < lam) (a b c d : ℝ) :
    nativeQCumulantDensity hl ![b, c, d, a] = nativeQCumulantDensity hl ![a, b, c, d] := by
  have h := nativeQCumulantDensity_cyc hl ![a, b, c, d]
  have hfun : (![a, b, c, d] ∘ finCycNext) = ![b, c, d, a] := by
    funext i; fin_cases i <;> rfl
  rwa [hfun] at h

theorem nativeQCumulant_four_rev {lam : ℝ} (hl : 0 < lam) (a b c d : ℝ) :
    nativeQCumulantDensity hl ![d, c, b, a] = nativeQCumulantDensity hl ![a, b, c, d] := by
  have h := nativeQCumulantDensity_rev hl ![a, b, c, d]
  have hfun : (![a, b, c, d] ∘ Fin.rev) = ![d, c, b, a] := by
    funext i; fin_cases i <;> rfl
  rwa [hfun] at h

theorem nativeQCumulant_six_cyc_shift {lam : ℝ} (hl : 0 < lam) (a b c d e f : ℝ) :
    nativeQCumulantDensity hl ![b, c, d, e, f, a] = nativeQCumulantDensity hl ![a, b, c, d, e, f] := by
  have h := nativeQCumulantDensity_cyc hl ![a, b, c, d, e, f]
  have hfun : (![a, b, c, d, e, f] ∘ finCycNext) = ![b, c, d, e, f, a] := by
    funext i; fin_cases i <;> rfl
  rwa [hfun] at h

theorem nativeQCumulant_six_rev {lam : ℝ} (hl : 0 < lam) (a b c d e f : ℝ) :
    nativeQCumulantDensity hl ![f, e, d, c, b, a] = nativeQCumulantDensity hl ![a, b, c, d, e, f] := by
  have h := nativeQCumulantDensity_rev hl ![a, b, c, d, e, f]
  have hfun : (![a, b, c, d, e, f] ∘ Fin.rev) = ![f, e, d, c, b, a] := by
    funext i; fin_cases i <;> rfl
  rwa [hfun] at h

/-- Exact inner product of two one-`B` words `P₁(A) B R₁(A)` and `P₂(A) B R₂(A)` in `L²(τ)`. -/
theorem synchronizedTrace_oneB_inner {lam : ℝ} (hl : 0 < lam) (P₁ R₁ P₂ R₂ : Polynomial ℝ) :
    synchronizedTrace (nativeQ (canonicalHeatQ lam))
      (star (evalPolyA (c := 2) P₁ * FreeAlgebra.ι ℝ (1 : Fin 2) * evalPolyA R₁) *
        (evalPolyA (c := 2) P₂ * FreeAlgebra.ι ℝ (1 : Fin 2) * evalPolyA R₂)) =
      ∫ x₀, ∫ x₃,
        (P₁.eval x₀ * R₁.eval x₃ * nativeGKernel lam x₀ x₃) *
        (P₂.eval x₀ * R₂.eval x₃ * nativeGKernel lam x₀ x₃)
        ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ) := by
  let q := canonicalHeatQ lam
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hq1 : q ≤ 1 := (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hl)).le
  have hstar : ∀ P : Polynomial ℝ, star (evalPolyA (c := 2) P) = evalPolyA P := fun P => by
    rw [evalPolyA, Polynomial.aeval_eq_sum_range, star_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [star_smul_sync, star_pow, genA, FreeAlgebra.star_ι]
  have hword : synchronizedTrace (nativeQ q)
      (star (evalPolyA (c := 2) P₁ * FreeAlgebra.ι ℝ (1 : Fin 2) * evalPolyA R₁) *
        (evalPolyA (c := 2) P₂ * FreeAlgebra.ι ℝ (1 : Fin 2) * evalPolyA R₂)) =
      synchronizedTrace (nativeQ q)
        ((List.ofFn fun i : Fin 2 => evalPolyA (c := 2) (![P₁ * P₂, R₂ * R₁] i) * FreeAlgebra.ι ℝ (1 : Fin 2)).prod) := by
    simp only [StarMul.star_mul, hstar, FreeAlgebra.star_ι]
    have h1 : evalPolyA (c := 2) R₁ * (FreeAlgebra.ι ℝ (1 : Fin 2) * evalPolyA P₁) *
          (evalPolyA P₂ * FreeAlgebra.ι ℝ (1 : Fin 2) * evalPolyA R₂) =
        (evalPolyA R₁ * FreeAlgebra.ι ℝ (1 : Fin 2) * evalPolyA (P₁ * P₂) * FreeAlgebra.ι ℝ (1 : Fin 2)) *
          evalPolyA R₂ := by
      simp only [evalPolyA, map_mul, mul_assoc]
    rw [h1, synchronized_trace_cyclic (nativeQ q) (nativeQ_mem_Icc hq0 hq1) (nativeQ_symm q)]
    have h2 : evalPolyA (c := 2) R₂ *
          (evalPolyA R₁ * FreeAlgebra.ι ℝ (1 : Fin 2) * evalPolyA (P₁ * P₂) * FreeAlgebra.ι ℝ (1 : Fin 2)) =
        (evalPolyA (R₂ * R₁) * FreeAlgebra.ι ℝ (1 : Fin 2)) *
          (evalPolyA (P₁ * P₂) * FreeAlgebra.ι ℝ (1 : Fin 2)) := by
      simp only [evalPolyA, map_mul, mul_assoc]
    rw [h2, synchronized_trace_cyclic (nativeQ q) (nativeQ_mem_Icc hq0 hq1) (nativeQ_symm q)]
    congr 1
    simp [List.ofFn_succ]
  rw [hword, synchronizedTrace_abPoly_eq_sum_cactus hl ![P₁ * P₂, R₂ * R₁],
    sum_nativeCactusVal_two hl (nativeBCumulantDensity_continuousOn hl)
      (fun r hr => nativeBCumulantDensity_odd_eq_zero hl hr) _
      (fun i => (Polynomial.continuous _).continuousOn)]
  refine integral_congr_ae ?_
  filter_upwards [qLaw_ae_mem_Icc hl] with x₀ hx₀
  refine integral_congr_ae ?_
  filter_upwards [qLaw_ae_mem_Icc hl] with x₃ hx₃
  rw [nativeBCumulantDensity_two_eq_mehler hl hx₀ hx₃, ← nativeGKernel_sq hl hx₀ hx₃]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Polynomial.eval_mul]; ring

/-- Helper: continuity of `nativeGKernel` composed with two coordinates on `Icc⁴`. -/
theorem nativeGKernel_continuousOn_coord {lam : ℝ} (hl : 0 < lam) (i j : Fin 4) :
    ContinuousOn (fun xs : Fin 4 → ℝ => nativeGKernel lam (xs i) (xs j))
      (Set.pi Set.univ fun _ : Fin 4 => Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) := by
  have hmap : Continuous (fun xs : Fin 4 → ℝ => (xs i, xs j)) :=
    (continuous_apply i).prodMk (continuous_apply j)
  have hc := (nativeGKernel_continuousOn_prod hl).comp hmap.continuousOn
    (fun (xs : Fin 4 → ℝ) (h : xs ∈ Set.pi Set.univ fun _ : Fin 4 => Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) =>
      ⟨h i (Set.mem_univ _), h j (Set.mem_univ _)⟩)
  exact hc

/-- Continuity on `Icc⁴` of `dressedCubicKernel lam ψ` (and of a single basis tuple). -/
theorem dressedCubicKernel_continuousOn {lam : ℝ} (hl : 0 < lam) (ψ : CubicProfile) :
    ContinuousOn (fun xs : Fin 4 → ℝ => dressedCubicKernel lam ψ (xs 0) (xs 1) (xs 2) (xs 3))
      (Set.pi Set.univ fun _ : Fin 4 => Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) := by
  have hg01 := nativeGKernel_continuousOn_coord hl 0 1
  have hg12 := nativeGKernel_continuousOn_coord hl 1 2
  have hg23 := nativeGKernel_continuousOn_coord hl 2 3
  have hcoord : ∀ i : Fin 4, Continuous (fun xs : Fin 4 → ℝ => xs i) := fun i => continuous_apply i
  have heval : Continuous (fun xs : Fin 4 → ℝ =>
      evalCubicProfile (canonicalHeatQ lam) ψ (xs 0) (xs 1) (xs 2) (xs 3)) := by
    unfold evalCubicProfile Finsupp.sum
    refine continuous_finset_sum _ fun d _ => ?_
    exact (((continuous_const.mul ((qHermitePoly _ (d 0)).continuous.comp (hcoord 0))).mul
      ((qHermitePoly _ (d 1)).continuous.comp (hcoord 1))).mul
      ((qHermitePoly _ (d 2)).continuous.comp (hcoord 2))).mul
      ((qHermitePoly _ (d 3)).continuous.comp (hcoord 3))
  exact ((hg01.mul hg12).mul hg23).mul heval.continuousOn

/-- Continuity on `Icc × Icc` of `nativeA0Kernel hl F` for any `F` continuous on `Icc⁴`. -/
theorem nativeA0Kernel_continuousOn {lam : ℝ} (hl : 0 < lam) {F : ℝ → ℝ → ℝ → ℝ → ℝ}
    (hF : ContinuousOn (fun xs : Fin 4 → ℝ => F (xs 0) (xs 1) (xs 2) (xs 3))
      (Set.pi Set.univ fun _ : Fin 4 => Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam))) :
    ContinuousOn (fun p : ℝ × ℝ => nativeA0Kernel hl F p.1 p.2)
      (Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) ×ˢ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) := by
  let I := Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)
  let K2 := I ×ˢ I
  have hK2 : IsCompact K2 := isCompact_Icc.prod isCompact_Icc
  have h1 : ContinuousOn (fun p : ℝ × ℝ => ∫ u, F p.1 u p.1 p.2 ∂(qLaw hl : Measure ℝ)) K2 := by
    refine qLaw_integral_continuousOn hl hK2 (g := fun p u => F p.1 u p.1 p.2) ?_
    have hmap : Continuous (fun z : (ℝ × ℝ) × ℝ => (![z.1.1, z.2, z.1.1, z.1.2] : Fin 4 → ℝ)) := by
      refine continuous_pi fun i => ?_; fin_cases i
      · exact continuous_fst.comp continuous_fst
      · exact continuous_snd
      · exact continuous_fst.comp continuous_fst
      · exact continuous_snd.comp continuous_fst
    exact (hF.comp hmap.continuousOn fun z hz i _ => by fin_cases i; exact hz.1.1; exact hz.2; exact hz.1.1; exact hz.1.2)
  have h2 : ContinuousOn (fun p : ℝ × ℝ => ∫ v, F p.1 p.2 v p.2 ∂(qLaw hl : Measure ℝ)) K2 := by
    refine qLaw_integral_continuousOn hl hK2 (g := fun p v => F p.1 p.2 v p.2) ?_
    have hmap : Continuous (fun z : (ℝ × ℝ) × ℝ => (![z.1.1, z.1.2, z.2, z.1.2] : Fin 4 → ℝ)) := by
      refine continuous_pi fun i => ?_; fin_cases i
      · exact continuous_fst.comp continuous_fst
      · exact continuous_snd.comp continuous_fst
      · exact continuous_snd
      · exact continuous_snd.comp continuous_fst
    exact (hF.comp hmap.continuousOn fun z hz i _ => by fin_cases i; exact hz.1.1; exact hz.1.2; exact hz.2; exact hz.1.2)
  have h3_inner : ContinuousOn (fun q : (ℝ × ℝ) × ℝ =>
      ∫ v, F q.1.1 q.2 v q.1.2 * nativeQCumulantDensity hl ![q.1.1, q.2, v, q.1.2] ∂(qLaw hl : Measure ℝ))
      (K2 ×ˢ I) := by
    refine qLaw_integral_continuousOn hl (hK2.prod isCompact_Icc)
      (g := fun q v => F q.1.1 q.2 v q.1.2 * nativeQCumulantDensity hl ![q.1.1, q.2, v, q.1.2]) ?_
    have hmap : Continuous (fun z : ((ℝ × ℝ) × ℝ) × ℝ => (![z.1.1.1, z.1.2, z.2, z.1.1.2] : Fin 4 → ℝ)) := by
      refine continuous_pi fun i => ?_; fin_cases i
      · exact continuous_fst.comp (continuous_fst.comp continuous_fst)
      · exact continuous_snd.comp continuous_fst
      · exact continuous_snd
      · exact continuous_snd.comp (continuous_fst.comp continuous_fst)
    have hmaps : Set.MapsTo (fun z : ((ℝ × ℝ) × ℝ) × ℝ => (![z.1.1.1, z.1.2, z.2, z.1.1.2] : Fin 4 → ℝ))
        ((K2 ×ˢ I) ×ˢ I) (Set.pi Set.univ fun _ : Fin 4 => I) := fun z hz i _ => by
      fin_cases i; exact hz.1.1.1; exact hz.1.2; exact hz.2; exact hz.1.1.2
    exact (hF.comp hmap.continuousOn hmaps).mul
      (((nativeQCumulant_chebRep hl 4).continuousOn_Icc hl (chebR_gt_one hl)).comp hmap.continuousOn hmaps)
  have h3 : ContinuousOn (fun p : ℝ × ℝ =>
      ∫ u, ∫ v, F p.1 u v p.2 * nativeQCumulantDensity hl ![p.1, u, v, p.2]
        ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ)) K2 :=
    qLaw_integral_continuousOn hl hK2 h3_inner
  exact (h1.add h2).add h3

/-- Exact inner product of a one-`B` word `P(A) B R(A)` with a cubic word `cubicWordNat q ψ`:
`τ((P(A) B R(A))^* W(ψ)) = ∫∫ P(x₀) R(x₃) G(x₀, x₃) · nativeA0Kernel hl (dressedCubicKernel lam ψ) x₀ x₃ dμ²`. -/
theorem synchronizedTrace_oneB_cubic_eq {lam : ℝ} (hl : 0 < lam)
    (P R : Polynomial ℝ) (ψ : CubicProfile) :
    synchronizedTrace (nativeQ (canonicalHeatQ lam))
      (star (evalPolyA (c := 2) P * FreeAlgebra.ι ℝ (1 : Fin 2) * evalPolyA R) *
        cubicWordNat (canonicalHeatQ lam) ψ) =
      ∫ x₀, ∫ x₃,
        (P.eval x₀ * R.eval x₃ * nativeGKernel lam x₀ x₃) *
          nativeA0Kernel hl (dressedCubicKernel lam ψ) x₀ x₃
        ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ) := by
  let q := canonicalHeatQ lam
  let μ : Measure ℝ := qLaw hl
  haveI : IsProbabilityMeasure μ := inferInstance
  let I := Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)
  let K2 := I ×ˢ I
  have hK2 : IsCompact K2 := isCompact_Icc.prod isCompact_Icc
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hq1 : q ≤ 1 := (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hl)).le
  have hstar : ∀ Q : Polynomial ℝ, star (evalPolyA (c := 2) Q) = evalPolyA Q := fun Q => by
    rw [evalPolyA, Polynomial.aeval_eq_sum_range, star_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [star_smul_sync, star_pow, genA, FreeAlgebra.star_ι]
  have hG_c := nativeGKernel_continuousOn_prod hl
  let F_d (d : Fin 4 → ℕ) (x₀ x₁ x₂ x₃ : ℝ) : ℝ :=
    nativeGKernel lam x₀ x₁ * nativeGKernel lam x₁ x₂ * nativeGKernel lam x₂ x₃ *
      ((qHermitePoly q (d 0)).eval x₀ * (qHermitePoly q (d 1)).eval x₁ *
       (qHermitePoly q (d 2)).eval x₂ * (qHermitePoly q (d 3)).eval x₃)
  have hFd_cont : ∀ d : Fin 4 → ℕ, ContinuousOn (fun xs : Fin 4 → ℝ => F_d d (xs 0) (xs 1) (xs 2) (xs 3))
      (Set.pi Set.univ fun _ : Fin 4 => I) := fun d => by
    have hg01 := nativeGKernel_continuousOn_coord hl 0 1
    have hg12 := nativeGKernel_continuousOn_coord hl 1 2
    have hg23 := nativeGKernel_continuousOn_coord hl 2 3
    have hcoord : ∀ i : Fin 4, Continuous (fun xs : Fin 4 → ℝ => xs i) := fun i => continuous_apply i
    have hp : Continuous (fun xs : Fin 4 → ℝ =>
        (qHermitePoly q (d 0)).eval (xs 0) * (qHermitePoly q (d 1)).eval (xs 1) *
        (qHermitePoly q (d 2)).eval (xs 2) * (qHermitePoly q (d 3)).eval (xs 3)) :=
      ((((qHermitePoly q (d 0)).continuous.comp (hcoord 0)).mul
        ((qHermitePoly q (d 1)).continuous.comp (hcoord 1))).mul
        ((qHermitePoly q (d 2)).continuous.comp (hcoord 2))).mul
        ((qHermitePoly q (d 3)).continuous.comp (hcoord 3))
    exact ((hg01.mul hg12).mul hg23).mul hp.continuousOn
  have hbasis : ∀ d : Fin 4 → ℕ,
      synchronizedTrace (nativeQ q)
        (star (evalPolyA (c := 2) P * FreeAlgebra.ι ℝ (1 : Fin 2) * evalPolyA R) *
          cubicBasisWord (c := 2) 1 1 1 q d) =
        ∫ x₀, ∫ x₃,
          (P.eval x₀ * R.eval x₃ * nativeGKernel lam x₀ x₃) *
            nativeA0Kernel hl (F_d d) x₀ x₃ ∂μ ∂μ := by
    intro d
    let ps : Fin 4 → Polynomial ℝ :=
      ![qHermitePoly q (d 3) * R, P * qHermitePoly q (d 0), qHermitePoly q (d 1), qHermitePoly q (d 2)]
    have hword : synchronizedTrace (nativeQ q)
        (star (evalPolyA (c := 2) P * FreeAlgebra.ι ℝ (1 : Fin 2) * evalPolyA R) *
          cubicBasisWord (c := 2) 1 1 1 q d) =
        synchronizedTrace (nativeQ q)
          ((List.ofFn fun i : Fin 4 => evalPolyA (c := 2) (ps i) * FreeAlgebra.ι ℝ (1 : Fin 2)).prod) := by
      unfold cubicBasisWord
      simp only [StarMul.star_mul, hstar, FreeAlgebra.star_ι]
      have h1 : evalPolyA (c := 2) R * (FreeAlgebra.ι ℝ (1 : Fin 2) * evalPolyA P) *
            (qHermiteAlg q (d 0) * FreeAlgebra.ι ℝ (1 : Fin 2) * qHermiteAlg q (d 1) *
              FreeAlgebra.ι ℝ (1 : Fin 2) * qHermiteAlg q (d 2) * FreeAlgebra.ι ℝ (1 : Fin 2) *
              qHermiteAlg q (d 3)) =
          (evalPolyA R * FreeAlgebra.ι ℝ (1 : Fin 2) * evalPolyA (P * qHermitePoly q (d 0)) *
            FreeAlgebra.ι ℝ (1 : Fin 2) * evalPolyA (qHermitePoly q (d 1)) * FreeAlgebra.ι ℝ (1 : Fin 2) *
            evalPolyA (qHermitePoly q (d 2)) * FreeAlgebra.ι ℝ (1 : Fin 2)) *
            evalPolyA (qHermitePoly q (d 3)) := by
        simp only [← evalPolyA_qHermitePoly, evalPolyA, map_mul, mul_assoc]
      rw [h1, synchronized_trace_cyclic (nativeQ q) (nativeQ_mem_Icc hq0 hq1) (nativeQ_symm q)]
      congr 1
      simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one,
        ps, evalPolyA, map_mul, Matrix.cons_val_zero, Matrix.cons_val_succ, mul_assoc]
    rw [hword, synchronizedTrace_abPoly_eq_sum_cactus hl ps,
      sum_nativeCactusVal_four hl (nativeBCumulantDensity_continuousOn hl)
        (fun r hr => nativeBCumulantDensity_odd_eq_zero hl hr) _
        (fun i => (Polynomial.continuous _).continuousOn)]
    -- Identify the integrand inside `∫ x₃` as `∫ x₀, (P x₀ R x₃ G(x₀,x₃)) * (a_conn + a_NC2 + a_NC1)` and swap `(x₃, x₀)`!
    have hcont_P : ∀ i : Fin 4, ContinuousOn (fun x => (ps i).eval x) I :=
      fun i => (Polynomial.continuous _).continuousOn
    have hstep_x3 : ∀ x₃ ∈ I,
        ((ps 0).eval x₃ * ∫ x₀, ∫ u, ∫ v,
            nativeBCumulantDensity hl ![x₃, x₀, u, v] * (ps 1).eval x₀ * (ps 2).eval u * (ps 3).eval v
            ∂μ ∂μ ∂μ) +
        ((ps 0).eval x₃ * (ps 2).eval x₃ *
            (∫ x₀, nativeBCumulantDensity hl ![x₃, x₀] * (ps 1).eval x₀ ∂μ) *
            (∫ v, nativeBCumulantDensity hl ![x₃, v] * (ps 3).eval v ∂μ)) +
        ((ps 0).eval x₃ * ∫ x₀, nativeBCumulantDensity hl ![x₃, x₀] * (ps 3).eval x₀ * (ps 1).eval x₀ *
            (∫ u, nativeBCumulantDensity hl ![x₀, u] * (ps 2).eval u ∂μ) ∂μ) =
        ∫ x₀, (P.eval x₀ * R.eval x₃ * nativeGKernel lam x₀ x₃) * nativeA0Kernel hl (F_d d) x₀ x₃ ∂μ := by
      intro x₃ hx₃
      have ht1 : ((ps 0).eval x₃ * ∫ x₀, ∫ u, ∫ v,
            nativeBCumulantDensity hl ![x₃, x₀, u, v] * (ps 1).eval x₀ * (ps 2).eval u * (ps 3).eval v
            ∂μ ∂μ ∂μ) =
          ∫ x₀, (P.eval x₀ * R.eval x₃ * nativeGKernel lam x₀ x₃) *
            (∫ u, ∫ v, F_d d x₀ u v x₃ * nativeQCumulantDensity hl ![x₀, u, v, x₃] ∂μ ∂μ) ∂μ := by
        rw [← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [qLaw_ae_mem_Icc hl] with x₀ hx₀
        rw [← integral_const_mul, ← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [qLaw_ae_mem_Icc hl] with u hu
        rw [← integral_const_mul, ← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [qLaw_ae_mem_Icc hl] with v hv
        rw [nativeBCumulant_four_eq_Q hl hx₃ hx₀ hu hv, nativeQCumulant_four_cyc_shift hl x₃ x₀ u v]
        dsimp only [ps, F_d]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
          Matrix.head_cons, Matrix.tail_cons, Polynomial.eval_mul, nativeGKernel_symm lam x₃ x₀]
        ring
      have ht2 : ((ps 0).eval x₃ * (ps 2).eval x₃ *
            (∫ x₀, nativeBCumulantDensity hl ![x₃, x₀] * (ps 1).eval x₀ ∂μ) *
            (∫ v, nativeBCumulantDensity hl ![x₃, v] * (ps 3).eval v ∂μ)) =
          ∫ x₀, (P.eval x₀ * R.eval x₃ * nativeGKernel lam x₀ x₃) *
            (∫ v, F_d d x₀ x₃ v x₃ ∂μ) ∂μ := by
        rw [show (ps 0).eval x₃ * (ps 2).eval x₃ *
              (∫ x₀, nativeBCumulantDensity hl ![x₃, x₀] * (ps 1).eval x₀ ∂μ) *
              (∫ v, nativeBCumulantDensity hl ![x₃, v] * (ps 3).eval v ∂μ) =
            ((ps 0).eval x₃ * (ps 2).eval x₃ *
              (∫ v, nativeBCumulantDensity hl ![x₃, v] * (ps 3).eval v ∂μ)) *
              (∫ x₀, nativeBCumulantDensity hl ![x₃, x₀] * (ps 1).eval x₀ ∂μ) by ring]
        rw [← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [qLaw_ae_mem_Icc hl] with x₀ hx₀
        rw [show ((ps 0).eval x₃ * (ps 2).eval x₃ * ∫ v, nativeBCumulantDensity hl ![x₃, v] * (ps 3).eval v ∂μ) *
              (nativeBCumulantDensity hl ![x₃, x₀] * (ps 1).eval x₀) =
            ((ps 0).eval x₃ * (ps 2).eval x₃ * nativeBCumulantDensity hl ![x₃, x₀] * (ps 1).eval x₀) *
              (∫ v, nativeBCumulantDensity hl ![x₃, v] * (ps 3).eval v ∂μ) by ring]
        rw [← integral_const_mul, ← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [qLaw_ae_mem_Icc hl] with v hv
        rw [nativeBCumulantDensity_two_eq_mehler hl hx₃ hx₀, ← nativeGKernel_sq hl hx₃ hx₀,
          nativeBCumulantDensity_two_eq_mehler hl hx₃ hv, ← nativeGKernel_sq hl hx₃ hv]
        dsimp only [ps, F_d]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
          Matrix.head_cons, Matrix.tail_cons, Polynomial.eval_mul, nativeGKernel_symm lam x₃ x₀,
          nativeGKernel_symm lam v x₃]
        ring
      have ht3 : ((ps 0).eval x₃ * ∫ x₀, nativeBCumulantDensity hl ![x₃, x₀] * (ps 3).eval x₀ * (ps 1).eval x₀ *
            (∫ u, nativeBCumulantDensity hl ![x₀, u] * (ps 2).eval u ∂μ) ∂μ) =
          ∫ x₀, (P.eval x₀ * R.eval x₃ * nativeGKernel lam x₀ x₃) *
            (∫ u, F_d d x₀ u x₀ x₃ ∂μ) ∂μ := by
        rw [← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [qLaw_ae_mem_Icc hl] with x₀ hx₀
        rw [show (ps 0).eval x₃ * (nativeBCumulantDensity hl ![x₃, x₀] * (ps 3).eval x₀ * (ps 1).eval x₀ *
              ∫ u, nativeBCumulantDensity hl ![x₀, u] * (ps 2).eval u ∂μ) =
            ((ps 0).eval x₃ * nativeBCumulantDensity hl ![x₃, x₀] * (ps 3).eval x₀ * (ps 1).eval x₀) *
              ∫ u, nativeBCumulantDensity hl ![x₀, u] * (ps 2).eval u ∂μ by ring]
        rw [← integral_const_mul, ← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [qLaw_ae_mem_Icc hl] with u hu
        rw [nativeBCumulantDensity_two_eq_mehler hl hx₃ hx₀, ← nativeGKernel_sq hl hx₃ hx₀,
          nativeBCumulantDensity_two_eq_mehler hl hx₀ hu, ← nativeGKernel_sq hl hx₀ hu]
        dsimp only [ps, F_d]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
          Matrix.head_cons, Matrix.tail_cons, Polynomial.eval_mul, nativeGKernel_symm lam x₃ x₀,
          nativeGKernel_symm lam u x₀]
        ring
      rw [ht1, ht2, ht3]
      -- Combine the 3 integrals in `x₀` using `integral_add`!
      have hmap0 : Continuous (fun x₀ : ℝ => (x₀, x₃)) := continuous_id.prodMk continuous_const
      have hG0_c : ContinuousOn (fun x₀ : ℝ => nativeGKernel lam x₀ x₃) I := by
        have hc := hG_c.comp hmap0.continuousOn (fun (x₀ : ℝ) (hx₀ : x₀ ∈ I) => ⟨hx₀, hx₃⟩)
        exact hc
      have hfac_c : ContinuousOn (fun x₀ => P.eval x₀ * R.eval x₃ * nativeGKernel lam x₀ x₃) I :=
        ((P.continuous.continuousOn.mul continuousOn_const).mul hG0_c)
      have ha_c := nativeA0Kernel_continuousOn hl (hFd_cont d)
      have hmap1 : Continuous (fun z : ℝ × ℝ => (![z.1, z.2, z.1, x₃] : Fin 4 → ℝ)) :=
        continuous_pi fun i => by fin_cases i; exact continuous_fst; exact continuous_snd; exact continuous_fst; exact continuous_const
      have hmap2 : Continuous (fun z : ℝ × ℝ => (![z.1, x₃, z.2, x₃] : Fin 4 → ℝ)) :=
        continuous_pi fun i => by fin_cases i; exact continuous_fst; exact continuous_const; exact continuous_snd; exact continuous_const
      have hc1 : ContinuousOn (fun x₀ => ∫ u, F_d d x₀ u x₀ x₃ ∂μ) I :=
        qLaw_integral_continuousOn hl isCompact_Icc (g := fun x₀ u => F_d d x₀ u x₀ x₃)
          (((hFd_cont d).comp hmap1.continuousOn
            (fun (z : ℝ × ℝ) (hz : z ∈ I ×ˢ I) (i : Fin 4) _ => by fin_cases i; exact hz.1; exact hz.2; exact hz.1; exact hx₃)).congr fun _ _ => rfl)
      have hc2 : ContinuousOn (fun x₀ => ∫ v, F_d d x₀ x₃ v x₃ ∂μ) I :=
        qLaw_integral_continuousOn hl isCompact_Icc (g := fun x₀ v => F_d d x₀ x₃ v x₃)
          (((hFd_cont d).comp hmap2.continuousOn
            (fun (z : ℝ × ℝ) (hz : z ∈ I ×ˢ I) (i : Fin 4) _ => by fin_cases i; exact hz.1; exact hx₃; exact hz.2; exact hx₃)).congr fun _ _ => rfl)
      have hc3 : ContinuousOn (fun x₀ => ∫ u, ∫ v, F_d d x₀ u v x₃ * nativeQCumulantDensity hl ![x₀, u, v, x₃] ∂μ ∂μ) I := by
        have hsum : ContinuousOn (fun x₀ => nativeA0Kernel hl (F_d d) x₀ x₃) I := by
          have hc := ha_c.comp hmap0.continuousOn (fun (x₀ : ℝ) (hx₀ : x₀ ∈ I) => ⟨hx₀, hx₃⟩)
          exact hc
        exact ((hsum.sub hc1).sub hc2).congr fun x₀ _ => by unfold nativeA0Kernel; ring
      have hi1 : Integrable (fun x₀ => (P.eval x₀ * R.eval x₃ * nativeGKernel lam x₀ x₃) *
          (∫ u, F_d d x₀ u x₀ x₃ ∂μ)) μ :=
        qLaw_integrable_of_continuousOn hl (hfac_c.mul hc1)
      have hi2 : Integrable (fun x₀ => (P.eval x₀ * R.eval x₃ * nativeGKernel lam x₀ x₃) *
          (∫ v, F_d d x₀ x₃ v x₃ ∂μ)) μ :=
        qLaw_integrable_of_continuousOn hl (hfac_c.mul hc2)
      have hi3 : Integrable (fun x₀ => (P.eval x₀ * R.eval x₃ * nativeGKernel lam x₀ x₃) *
          (∫ u, ∫ v, F_d d x₀ u v x₃ * nativeQCumulantDensity hl ![x₀, u, v, x₃] ∂μ ∂μ)) μ :=
        qLaw_integrable_of_continuousOn hl (hfac_c.mul hc3)
      have hi32 : Integrable (fun x₀ =>
          (P.eval x₀ * R.eval x₃ * nativeGKernel lam x₀ x₃) *
            (∫ u, ∫ v, F_d d x₀ u v x₃ * nativeQCumulantDensity hl ![x₀, u, v, x₃] ∂μ ∂μ) +
          (P.eval x₀ * R.eval x₃ * nativeGKernel lam x₀ x₃) *
            (∫ v, F_d d x₀ x₃ v x₃ ∂μ)) μ := hi3.add hi2
      rw [← integral_add hi3 hi2, ← integral_add hi32 hi1]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x₀ => ?_)
      unfold nativeA0Kernel; ring
    have heq_swap : (∫ x₃,
        ((ps 0).eval x₃ * ∫ x₀, ∫ u, ∫ v,
            nativeBCumulantDensity hl ![x₃, x₀, u, v] * (ps 1).eval x₀ * (ps 2).eval u * (ps 3).eval v
            ∂μ ∂μ ∂μ) +
        ((ps 0).eval x₃ * (ps 2).eval x₃ *
            (∫ x₀, nativeBCumulantDensity hl ![x₃, x₀] * (ps 1).eval x₀ ∂μ) *
            (∫ v, nativeBCumulantDensity hl ![x₃, v] * (ps 3).eval v ∂μ)) +
        ((ps 0).eval x₃ * ∫ x₀, nativeBCumulantDensity hl ![x₃, x₀] * (ps 3).eval x₀ * (ps 1).eval x₀ *
            (∫ u, nativeBCumulantDensity hl ![x₀, u] * (ps 2).eval u ∂μ) ∂μ) ∂μ) =
        ∫ x₃, ∫ x₀, (P.eval x₀ * R.eval x₃ * nativeGKernel lam x₀ x₃) *
          nativeA0Kernel hl (F_d d) x₀ x₃ ∂μ ∂μ :=
      integral_congr_ae ((qLaw_ae_mem_Icc hl).mono hstep_x3)
    rw [heq_swap]
    refine qLaw_integral_swap hl ?_
    have hswap_map : ContinuousOn (fun p : ℝ × ℝ => (p.2, p.1)) K2 :=
      (continuous_snd.prodMk continuous_fst).continuousOn
    have hswap_maps : Set.MapsTo (fun p : ℝ × ℝ => (p.2, p.1)) K2 K2 := fun p hp => ⟨hp.2, hp.1⟩
    have hG_sw : ContinuousOn (fun p : ℝ × ℝ => nativeGKernel lam p.2 p.1) K2 := by
      have hc := hG_c.comp hswap_map hswap_maps; exact hc
    have hA_sw : ContinuousOn (fun p : ℝ × ℝ => nativeA0Kernel hl (F_d d) p.2 p.1) K2 := by
      have hc := (nativeA0Kernel_continuousOn hl (hFd_cont d)).comp hswap_map hswap_maps; exact hc
    exact (((P.continuous.comp continuous_snd).continuousOn.mul
        (R.continuous.comp continuous_fst).continuousOn).mul hG_sw).mul hA_sw
  -- Sum over `d ∈ ψ.support`!
  unfold cubicWordNat Finsupp.sum
  rw [Finset.mul_sum, map_sum]
  have hsum_lhs : (∑ d ∈ ψ.support, synchronizedTrace (nativeQ q)
        (star (evalPolyA (c := 2) P * FreeAlgebra.ι ℝ (1 : Fin 2) * evalPolyA R) *
          (ψ d • cubicBasisWord (c := 2) 1 1 1 q d))) =
      ∑ d ∈ ψ.support, ∫ x₀, ∫ x₃,
        (P.eval x₀ * R.eval x₃ * nativeGKernel lam x₀ x₃) *
          (ψ d * nativeA0Kernel hl (F_d d) x₀ x₃) ∂μ ∂μ := by
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [mul_smul_comm, map_smul, smul_eq_mul, hbasis d, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x₀ => ?_)
    dsimp only; rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x₃ => by ring)
  rw [hsum_lhs]
  have hint_outer : ∀ d : Fin 4 → ℕ, Integrable (fun x₀ => ∫ x₃,
      (P.eval x₀ * R.eval x₃ * nativeGKernel lam x₀ x₃) *
        (ψ d * nativeA0Kernel hl (F_d d) x₀ x₃) ∂μ) μ := fun d => by
    refine qLaw_integrable_of_continuousOn hl (qLaw_integral_continuousOn hl isCompact_Icc ?_)
    exact ((((P.continuous.comp continuous_fst).continuousOn.mul
        (R.continuous.comp continuous_snd).continuousOn).mul hG_c)).mul
      (continuousOn_const.mul (nativeA0Kernel_continuousOn hl (hFd_cont d)))
  rw [← integral_finset_sum _ (fun d _ => hint_outer d)]
  refine integral_congr_ae ?_
  filter_upwards [qLaw_ae_mem_Icc hl] with x₀ hx₀
  have hint_inner : ∀ d : Fin 4 → ℕ, Integrable (fun x₃ =>
      (P.eval x₀ * R.eval x₃ * nativeGKernel lam x₀ x₃) *
        (ψ d * nativeA0Kernel hl (F_d d) x₀ x₃)) μ := fun d => by
    have hm3 : Continuous (fun x₃ : ℝ => (x₀, x₃)) := continuous_const.prodMk continuous_id
    have hG3 : ContinuousOn (fun x₃ : ℝ => nativeGKernel lam x₀ x₃) I := by
      have hc := hG_c.comp hm3.continuousOn (fun (x₃ : ℝ) (hx₃ : x₃ ∈ I) => ⟨hx₀, hx₃⟩); exact hc
    have hA3 : ContinuousOn (fun x₃ : ℝ => nativeA0Kernel hl (F_d d) x₀ x₃) I := by
      have hc := (nativeA0Kernel_continuousOn hl (hFd_cont d)).comp hm3.continuousOn
        (fun (x₃ : ℝ) (hx₃ : x₃ ∈ I) => ⟨hx₀, hx₃⟩); exact hc
    exact qLaw_integrable_of_continuousOn hl
      (((continuousOn_const.mul R.continuous.continuousOn).mul hG3).mul (continuousOn_const.mul hA3))
  rw [← integral_finset_sum _ (fun d _ => hint_inner d)]
  refine integral_congr_ae ?_
  filter_upwards [qLaw_ae_mem_Icc hl] with x₃ hx₃
  rw [← Finset.mul_sum]
  congr 1
  -- Show `∑ d ∈ ψ.support, ψ d * nativeA0Kernel hl (F_d d) x₀ x₃ = nativeA0Kernel hl (dressedCubicKernel lam ψ) x₀ x₃`!
  unfold nativeA0Kernel
  simp_rw [mul_add, Finset.sum_add_distrib]
  congr 1; congr 1
  · simp_rw [← integral_const_mul]
    have hiu : ∀ d : Fin 4 → ℕ, Integrable (fun u => ψ d * F_d d x₀ u x₀ x₃) μ := fun d => by
      have hmu : Continuous (fun u : ℝ => (![x₀, u, x₀, x₃] : Fin 4 → ℝ)) :=
        continuous_pi fun i => by fin_cases i; exact continuous_const; exact continuous_id; exact continuous_const; exact continuous_const
      have hcu : ContinuousOn (fun u : ℝ => F_d d x₀ u x₀ x₃) I := by
        have hc := (hFd_cont d).comp hmu.continuousOn
          (fun (u : ℝ) (hu : u ∈ I) (i : Fin 4) _ => by fin_cases i; exact hx₀; exact hu; exact hx₀; exact hx₃)
        exact hc
      exact qLaw_integrable_of_continuousOn hl (continuousOn_const.mul hcu)
    rw [← integral_finset_sum _ fun d _ => hiu d]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    dsimp only; unfold dressedCubicKernel evalCubicProfile Finsupp.sum
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => by dsimp only [F_d]; ring
  · simp_rw [← integral_const_mul]
    have hiv : ∀ d : Fin 4 → ℕ, Integrable (fun v => ψ d * F_d d x₀ x₃ v x₃) μ := fun d => by
      have hmv : Continuous (fun v : ℝ => (![x₀, x₃, v, x₃] : Fin 4 → ℝ)) :=
        continuous_pi fun i => by fin_cases i; exact continuous_const; exact continuous_const; exact continuous_id; exact continuous_const
      have hcv : ContinuousOn (fun v : ℝ => F_d d x₀ x₃ v x₃) I := by
        have hc := (hFd_cont d).comp hmv.continuousOn
          (fun (v : ℝ) (hv : v ∈ I) (i : Fin 4) _ => by fin_cases i; exact hx₀; exact hx₃; exact hv; exact hx₃)
        exact hc
      exact qLaw_integrable_of_continuousOn hl (continuousOn_const.mul hcv)
    rw [← integral_finset_sum _ fun d _ => hiv d]
    refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
    dsimp only; unfold dressedCubicKernel evalCubicProfile Finsupp.sum
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => by dsimp only [F_d]; ring
  · have hQ_c := (nativeQCumulant_chebRep hl 4).continuousOn_Icc hl (chebR_gt_one hl)
    have hinner_d : ∀ d : Fin 4 → ℕ, ContinuousOn (fun p : ℝ × ℝ =>
        ψ d * (F_d d x₀ p.1 p.2 x₃ * nativeQCumulantDensity hl ![x₀, p.1, p.2, x₃])) K2 := fun d => by
      have hmap : Continuous (fun p : ℝ × ℝ => (![x₀, p.1, p.2, x₃] : Fin 4 → ℝ)) := by
        refine continuous_pi fun i => ?_; fin_cases i
        · exact continuous_const
        · exact continuous_fst
        · exact continuous_snd
        · exact continuous_const
      have hmaps : Set.MapsTo (fun p : ℝ × ℝ => (![x₀, p.1, p.2, x₃] : Fin 4 → ℝ)) K2
          (Set.pi Set.univ fun _ : Fin 4 => I) := fun p hp i _ => by
        fin_cases i; exact hx₀; exact hp.1; exact hp.2; exact hx₃
      have hc1 : ContinuousOn (fun p : ℝ × ℝ => F_d d x₀ p.1 p.2 x₃) K2 := by
        have hc := (hFd_cont d).comp hmap.continuousOn hmaps; exact hc
      have hc2 : ContinuousOn (fun p : ℝ × ℝ => nativeQCumulantDensity hl ![x₀, p.1, p.2, x₃]) K2 := by
        have hc := hQ_c.comp hmap.continuousOn hmaps; exact hc
      exact continuousOn_const.mul (hc1.mul hc2)
    have hlhs3 : (∑ d ∈ ψ.support, ψ d * ∫ u, ∫ v, F_d d x₀ u v x₃ * nativeQCumulantDensity hl ![x₀, u, v, x₃] ∂μ ∂μ) =
        ∑ d ∈ ψ.support, ∫ u, ∫ v, ψ d * (F_d d x₀ u v x₃ * nativeQCumulantDensity hl ![x₀, u, v, x₃]) ∂μ ∂μ := by
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [← integral_const_mul]; refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
      dsimp only; rw [← integral_const_mul]
    rw [hlhs3, ← integral_finset_sum _ fun d _ =>
      qLaw_integrable_of_continuousOn hl (qLaw_integral_continuousOn hl isCompact_Icc (hinner_d d))]
    refine integral_congr_ae ?_
    filter_upwards [qLaw_ae_mem_Icc hl] with u hu
    have hmu2 : Continuous (fun v : ℝ => (u, v)) := continuous_const.prodMk continuous_id
    have hiv2 : ∀ d : Fin 4 → ℕ, Integrable (fun v =>
        ψ d * (F_d d x₀ u v x₃ * nativeQCumulantDensity hl ![x₀, u, v, x₃])) μ := fun d => by
      have hc := (hinner_d d).comp hmu2.continuousOn (fun (v : ℝ) (hv : v ∈ I) => ⟨hu, hv⟩)
      exact qLaw_integrable_of_continuousOn hl hc
    rw [← integral_finset_sum _ fun d _ => hiv2 d]
    refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
    dsimp only; unfold dressedCubicKernel evalCubicProfile Finsupp.sum
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun d _ => by dsimp only [F_d]; ring

/-- **Exact `L²` norm-squared of the one-`B` projection `proj1B q ψ`:**
`‖proj1B q ψ‖₂² = ∫∫ (nativeA0Kernel hl (dressedCubicKernel lam ψ) x₀ x₃)² dμ(x₀) dμ(x₃)`. -/
theorem proj1B_norm_sq_eq_integral_a0_sq {lam : ℝ} (hl : 0 < lam) (ψ : CubicProfile) :
    synchronizedTrace (nativeQ (canonicalHeatQ lam))
      (star (proj1B (canonicalHeatQ lam) ψ) * proj1B (canonicalHeatQ lam) ψ) =
      ∫ x₀, ∫ x₃, (nativeA0Kernel hl (dressedCubicKernel lam ψ) x₀ x₃) ^ 2
        ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ) := by
  let q := canonicalHeatQ lam
  let μ : Measure ℝ := qLaw hl
  haveI : IsProbabilityMeasure μ := inferInstance
  let I := Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)
  let K2 := I ×ˢ I
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hq1 : q ≤ 1 := (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hl)).le
  obtain ⟨s, hs⟩ := proj1B_exists_poly_list q ψ
  let g (x₀ x₃ : ℝ) : ℝ :=
    (s.map fun pr => pr.1.eval x₀ * pr.2.eval x₃ * nativeGKernel lam x₀ x₃).sum
  have hG_c := nativeGKernel_continuousOn_prod hl
  have hg_cont : ContinuousOn (Function.uncurry g) K2 := by
    have hgen : ∀ l : List (Polynomial ℝ × Polynomial ℝ), ContinuousOn
        (fun p : ℝ × ℝ => (l.map fun pr => pr.1.eval p.1 * pr.2.eval p.2 * nativeGKernel lam p.1 p.2).sum) K2 := by
      intro l; induction l with
      | nil => simp; exact continuousOn_const
      | cons hd tl iht =>
        simp only [List.map_cons, List.sum_cons]
        exact ((((hd.1.continuous.comp continuous_fst).continuousOn.mul
          (hd.2.continuous.comp continuous_snd).continuousOn).mul hG_c)).add iht
    exact hgen s
  have ha0_cont : ContinuousOn (fun p : ℝ × ℝ => nativeA0Kernel hl (dressedCubicKernel lam ψ) p.1 p.2) K2 :=
    nativeA0Kernel_continuousOn hl (dressedCubicKernel_continuousOn hl ψ)
  -- Step 1: For any `P, R`, `τ((P(A) B R(A))^* proj1B q ψ) = ∫∫ (P x₀ R x₃ G(x₀,x₃)) g(x₀,x₃) dμ²`
  have hinner_g : ∀ P R : Polynomial ℝ,
      synchronizedTrace (nativeQ q)
        (star (evalPolyA (c := 2) P * FreeAlgebra.ι ℝ (1 : Fin 2) * evalPolyA R) * proj1B q ψ) =
        ∫ x₀, ∫ x₃, (P.eval x₀ * R.eval x₃ * nativeGKernel lam x₀ x₃) * g x₀ x₃ ∂μ ∂μ := by
    intro P R
    rw [hs]
    have hgen : ∀ l : List (Polynomial ℝ × Polynomial ℝ),
        synchronizedTrace (nativeQ q)
          (star (evalPolyA (c := 2) P * FreeAlgebra.ι ℝ (1 : Fin 2) * evalPolyA R) *
            (l.map fun pr => evalPolyA (c := 2) pr.1 * FreeAlgebra.ι ℝ (1 : Fin 2) * evalPolyA pr.2).sum) =
          ∫ x₀, ∫ x₃, (P.eval x₀ * R.eval x₃ * nativeGKernel lam x₀ x₃) *
            (l.map fun pr => pr.1.eval x₀ * pr.2.eval x₃ * nativeGKernel lam x₀ x₃).sum ∂μ ∂μ := by
      intro l; induction l with
      | nil => simp
      | cons hd tl iht =>
        simp only [List.map_cons, List.sum_cons, mul_add, map_add]
        rw [synchronizedTrace_oneB_inner hl P R hd.1 hd.2, iht]
        have htl_c : ContinuousOn (fun p : ℝ × ℝ =>
            (P.eval p.1 * R.eval p.2 * nativeGKernel lam p.1 p.2) *
              (tl.map fun pr => pr.1.eval p.1 * pr.2.eval p.2 * nativeGKernel lam p.1 p.2).sum) K2 := by
          have h1 : ContinuousOn (fun p : ℝ × ℝ =>
              (tl.map fun pr => pr.1.eval p.1 * pr.2.eval p.2 * nativeGKernel lam p.1 p.2).sum) K2 := by
            clear iht; induction tl with
            | nil => simp; exact continuousOn_const
            | cons h2 t2 ih2 =>
              simp only [List.map_cons, List.sum_cons]
              exact ((((h2.1.continuous.comp continuous_fst).continuousOn.mul
                (h2.2.continuous.comp continuous_snd).continuousOn).mul hG_c)).add ih2
          exact ((((P.continuous.comp continuous_fst).continuousOn.mul
            (R.continuous.comp continuous_snd).continuousOn).mul hG_c)).mul h1
        have hhd_c : ContinuousOn (fun p : ℝ × ℝ =>
            (P.eval p.1 * R.eval p.2 * nativeGKernel lam p.1 p.2) *
              (hd.1.eval p.1 * hd.2.eval p.2 * nativeGKernel lam p.1 p.2)) K2 :=
          ((((P.continuous.comp continuous_fst).continuousOn.mul
            (R.continuous.comp continuous_snd).continuousOn).mul hG_c)).mul
          ((((hd.1.continuous.comp continuous_fst).continuousOn.mul
            (hd.2.continuous.comp continuous_snd).continuousOn).mul hG_c))
        rw [← integral_add (qLaw_integrable_of_continuousOn hl (qLaw_integral_continuousOn hl isCompact_Icc hhd_c))
            (qLaw_integrable_of_continuousOn hl (qLaw_integral_continuousOn hl isCompact_Icc htl_c))]
        refine integral_congr_ae ?_
        filter_upwards [qLaw_ae_mem_Icc hl] with x₀ hx₀
        have hi1 : Integrable (fun x₃ => (P.eval x₀ * R.eval x₃ * nativeGKernel lam x₀ x₃) *
            (hd.1.eval x₀ * hd.2.eval x₃ * nativeGKernel lam x₀ x₃)) μ :=
          qLaw_integrable_of_continuousOn hl
            (hhd_c.comp ((continuous_const.prodMk continuous_id).continuousOn (s := I)) fun x₃ hx₃ => ⟨hx₀, hx₃⟩)
        have hi2 : Integrable (fun x₃ => (P.eval x₀ * R.eval x₃ * nativeGKernel lam x₀ x₃) *
            (tl.map fun pr => pr.1.eval x₀ * pr.2.eval x₃ * nativeGKernel lam x₀ x₃).sum) μ :=
          qLaw_integrable_of_continuousOn hl
            (htl_c.comp ((continuous_const.prodMk continuous_id).continuousOn (s := I)) fun x₃ hx₃ => ⟨hx₀, hx₃⟩)
        rw [← integral_add hi1 hi2]
    exact hgen s
  -- Step 2: `g = a0` a.e. on `μ × μ` by testing against `H_m(A) B H_n(A)`!
  have hae_eq : ∀ᵐ x₀ ∂μ, ∀ᵐ x₃ ∂μ,
      g x₀ x₃ = nativeA0Kernel hl (dressedCubicKernel lam ψ) x₀ x₃ := by
    have hmn_zero : ∀ n : ℕ, ∀ᵐ x₀ ∂μ,
        (∫ x₃, (qHermitePoly q n).eval x₃ * (nativeGKernel lam x₀ x₃ *
          (g x₀ x₃ - nativeA0Kernel hl (dressedCubicKernel lam ψ) x₀ x₃)) ∂μ) = 0 := by
      intro n
      have hc0 : ContinuousOn (fun x₀ => ∫ x₃, (qHermitePoly q n).eval x₃ * (nativeGKernel lam x₀ x₃ *
            (g x₀ x₃ - nativeA0Kernel hl (dressedCubicKernel lam ψ) x₀ x₃)) ∂μ) I :=
        qLaw_integral_continuousOn hl isCompact_Icc
          (((qHermitePoly q n).continuous.comp continuous_snd).continuousOn.mul
            (hG_c.mul (hg_cont.sub ha0_cont)))
      refine ae_eq_of_integral_qHermite_eq hl hc0 continuousOn_const fun m => ?_
      simp only [mul_zero, integral_zero]
      -- Show `∫ x₀, H_m(x₀) * ∫ x₃, H_n(x₃) * G * (g - a0) = τ((H_m B H_n)^* (proj1B - W)) = 0`!
      have horth : synchronizedTrace (nativeQ q)
          (star (evalPolyA (c := 2) (qHermitePoly q m) * FreeAlgebra.ι ℝ (1 : Fin 2) * evalPolyA (qHermitePoly q n)) *
            (cubicWordNat q ψ - proj1B q ψ)) = 0 :=
        inOneBSubspace_poly_mul (qHermitePoly q m) (qHermitePoly q n) q hq0 hq1 ψ
      rw [mul_sub, map_sub, sub_eq_zero, synchronizedTrace_oneB_cubic_eq hl, hinner_g] at horth
      have hc_diff : ContinuousOn (fun p : ℝ × ℝ =>
          ((qHermitePoly q m).eval p.1 * (qHermitePoly q n).eval p.2 * nativeGKernel lam p.1 p.2) *
            g p.1 p.2) K2 :=
        (((((qHermitePoly q m).continuous.comp continuous_fst).continuousOn.mul
          ((qHermitePoly q n).continuous.comp continuous_snd).continuousOn).mul hG_c)).mul hg_cont
      have hc_a0 : ContinuousOn (fun p : ℝ × ℝ =>
          ((qHermitePoly q m).eval p.1 * (qHermitePoly q n).eval p.2 * nativeGKernel lam p.1 p.2) *
            nativeA0Kernel hl (dressedCubicKernel lam ψ) p.1 p.2) K2 :=
        (((((qHermitePoly q m).continuous.comp continuous_fst).continuousOn.mul
          ((qHermitePoly q n).continuous.comp continuous_snd).continuousOn).mul hG_c)).mul ha0_cont
      have hsub0 : (∫ x₀, ((∫ x₃, ((qHermitePoly q m).eval x₀ * (qHermitePoly q n).eval x₃ * nativeGKernel lam x₀ x₃) * g x₀ x₃ ∂μ) -
          (∫ x₃, ((qHermitePoly q m).eval x₀ * (qHermitePoly q n).eval x₃ * nativeGKernel lam x₀ x₃) *
            nativeA0Kernel hl (dressedCubicKernel lam ψ) x₀ x₃ ∂μ)) ∂μ) = 0 := by
        rw [integral_sub (qLaw_integrable_of_continuousOn hl (qLaw_integral_continuousOn hl isCompact_Icc hc_diff))
            (qLaw_integrable_of_continuousOn hl (qLaw_integral_continuousOn hl isCompact_Icc hc_a0)), horth, sub_self]
      rw [← hsub0]
      refine integral_congr_ae ?_
      filter_upwards [qLaw_ae_mem_Icc hl] with x₀ hx₀
      have hi1 : Integrable (fun x₃ => ((qHermitePoly q m).eval x₀ * (qHermitePoly q n).eval x₃ * nativeGKernel lam x₀ x₃) *
          g x₀ x₃) μ :=
        qLaw_integrable_of_continuousOn hl
          (hc_diff.comp ((continuous_const.prodMk continuous_id).continuousOn (s := I)) fun x₃ hx₃ => ⟨hx₀, hx₃⟩)
      have hi2 : Integrable (fun x₃ => ((qHermitePoly q m).eval x₀ * (qHermitePoly q n).eval x₃ * nativeGKernel lam x₀ x₃) *
          nativeA0Kernel hl (dressedCubicKernel lam ψ) x₀ x₃) μ :=
        qLaw_integrable_of_continuousOn hl
          (hc_a0.comp ((continuous_const.prodMk continuous_id).continuousOn (s := I)) fun x₃ hx₃ => ⟨hx₀, hx₃⟩)
      rw [← integral_const_mul, ← integral_sub hi1 hi2]
      exact integral_congr_ae (Filter.Eventually.of_forall fun x₃ => by dsimp only [q]; ring)
    filter_upwards [qLaw_ae_mem_Icc hl, ae_all_iff.mpr hmn_zero] with x₀ hx₀ hall
    have hc3 : ContinuousOn (fun x₃ => nativeGKernel lam x₀ x₃ *
        (g x₀ x₃ - nativeA0Kernel hl (dressedCubicKernel lam ψ) x₀ x₃)) I :=
      (hG_c.comp (continuous_const.prodMk continuous_id).continuousOn fun x₃ hx₃ => ⟨hx₀, hx₃⟩).mul
        ((hg_cont.sub ha0_cont).comp (continuous_const.prodMk continuous_id).continuousOn fun x₃ hx₃ => ⟨hx₀, hx₃⟩)
    have hae3 := ae_eq_of_integral_qHermite_eq hl hc3 continuousOn_const fun n => by
      change (∫ x₃, (qHermitePoly q n).eval x₃ * (nativeGKernel lam x₀ x₃ *
        (g x₀ x₃ - nativeA0Kernel hl (dressedCubicKernel lam ψ) x₀ x₃)) ∂μ) =
        ∫ x₃, (qHermitePoly q n).eval x₃ * 0 ∂μ
      simp only [mul_zero, integral_zero]; exact hall n
    filter_upwards [qLaw_ae_mem_Icc hl, hae3] with x₃ hx₃ hmul0
    have hGpos := nativeGKernel_pos hl hx₀ hx₃
    have hdiff0 : g x₀ x₃ - nativeA0Kernel hl (dressedCubicKernel lam ψ) x₀ x₃ = 0 :=
      (mul_eq_zero.mp hmul0).resolve_left hGpos.ne'
    linarith
  -- Step 3: `‖proj1B q ψ‖₂² = ∫∫ g² dμ² = ∫∫ a0² dμ²`!
  have hnorm_g : synchronizedTrace (nativeQ q) (star (proj1B q ψ) * proj1B q ψ) =
      ∫ x₀, ∫ x₃, (g x₀ x₃) ^ 2 ∂μ ∂μ := by
    have hgen : ∀ l : List (Polynomial ℝ × Polynomial ℝ),
        synchronizedTrace (nativeQ q)
          (star (l.map fun pr => evalPolyA (c := 2) pr.1 * FreeAlgebra.ι ℝ (1 : Fin 2) * evalPolyA pr.2).sum *
            proj1B q ψ) =
          ∫ x₀, ∫ x₃, (l.map fun pr => pr.1.eval x₀ * pr.2.eval x₃ * nativeGKernel lam x₀ x₃).sum *
            g x₀ x₃ ∂μ ∂μ := by
      intro l; induction l with
      | nil => simp
      | cons hd tl iht =>
        simp only [List.map_cons, List.sum_cons, star_add, add_mul, map_add]
        rw [hinner_g hd.1 hd.2, iht]
        have hhd_c : ContinuousOn (fun p : ℝ × ℝ =>
            (hd.1.eval p.1 * hd.2.eval p.2 * nativeGKernel lam p.1 p.2) * g p.1 p.2) K2 :=
          ((((hd.1.continuous.comp continuous_fst).continuousOn.mul
            (hd.2.continuous.comp continuous_snd).continuousOn).mul hG_c)).mul hg_cont
        have htl_c : ContinuousOn (fun p : ℝ × ℝ =>
            (tl.map fun pr => pr.1.eval p.1 * pr.2.eval p.2 * nativeGKernel lam p.1 p.2).sum * g p.1 p.2) K2 := by
          have h1 : ContinuousOn (fun p : ℝ × ℝ =>
              (tl.map fun pr => pr.1.eval p.1 * pr.2.eval p.2 * nativeGKernel lam p.1 p.2).sum) K2 := by
            clear iht; induction tl with
            | nil => simp; exact continuousOn_const
            | cons h2 t2 ih2 =>
              simp only [List.map_cons, List.sum_cons]
              exact ((((h2.1.continuous.comp continuous_fst).continuousOn.mul
                (h2.2.continuous.comp continuous_snd).continuousOn).mul hG_c)).add ih2
          exact h1.mul hg_cont
        rw [← integral_add (qLaw_integrable_of_continuousOn hl (qLaw_integral_continuousOn hl isCompact_Icc hhd_c))
            (qLaw_integrable_of_continuousOn hl (qLaw_integral_continuousOn hl isCompact_Icc htl_c))]
        refine integral_congr_ae ?_
        filter_upwards [qLaw_ae_mem_Icc hl] with x₀ hx₀
        have hi1 : Integrable (fun x₃ => (hd.1.eval x₀ * hd.2.eval x₃ * nativeGKernel lam x₀ x₃) * g x₀ x₃) μ :=
          qLaw_integrable_of_continuousOn hl
            (hhd_c.comp ((continuous_const.prodMk continuous_id).continuousOn (s := I)) fun x₃ hx₃ => ⟨hx₀, hx₃⟩)
        have hi2 : Integrable (fun x₃ =>
            (tl.map fun pr => pr.1.eval x₀ * pr.2.eval x₃ * nativeGKernel lam x₀ x₃).sum * g x₀ x₃) μ :=
          qLaw_integrable_of_continuousOn hl
            (htl_c.comp ((continuous_const.prodMk continuous_id).continuousOn (s := I)) fun x₃ hx₃ => ⟨hx₀, hx₃⟩)
        rw [← integral_add hi1 hi2]
    rw [show star (proj1B q ψ) * proj1B q ψ =
        star (s.map fun pr => evalPolyA (c := 2) pr.1 * FreeAlgebra.ι ℝ (1 : Fin 2) * evalPolyA pr.2).sum *
          proj1B q ψ by rw [← hs], hgen s]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x₀ =>
      integral_congr_ae (Filter.Eventually.of_forall fun x₃ => by dsimp only [g]; ring))
  rw [hnorm_g]
  refine integral_congr_ae ?_
  filter_upwards [hae_eq] with x₀ hx₀
  refine integral_congr_ae ?_
  filter_upwards [hx₀] with x₃ hx₃
  rw [hx₃]

end TwelveCactusCoercivity

end SixBirdsBH.Replica.Gravitational.WallChart
