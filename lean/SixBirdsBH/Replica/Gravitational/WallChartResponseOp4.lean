import SixBirdsBH.Replica.Gravitational.WallChartResponseOp3

noncomputable section

namespace SixBirdsBH.Replica.Gravitational.WallChart

open Classical Matrix Filter MeasureTheory MeasureTheory.Measure Set Real ProbabilityTheory Polynomial.Chebyshev
open scoped ENNReal NNReal Topology BigOperators ComplexConjugate Matrix.Norms.L2Operator
open SixBirdsQGGR
open SixBirdsBH.Replica
open SixBirdsBH.Replica.Scrambling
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
open SixBirdsBH.Closure.Approximate.MeckesConcentration
open BohrSpectralQuantiles BohrBeyEquilibrium BohrThermalEmissionContinuumReturn

set_option maxHeartbeats 400000

/-! ### Section 4: `B` Zero-`h`-Loss Comparison (Preserving Kill Criterion #4) -/

section BZeroHLoss

/-- Linearity of `qHermiteCoeff` under subtraction of `ChebRep` functions. -/
theorem qHermiteCoeff_sub {lam : ℝ} (hl : 0 < lam) {k : ℕ} {f₁ f₂ : (Fin k → ℝ) → ℝ}
    (c₁ : ChebRep lam k (chebR lam) f₁) (c₂ : ChebRep lam k (chebR lam) f₂) (qs : Fin k → ℕ) :
    qHermiteCoeff hl (fun xs => f₁ xs - f₂ xs) qs =
      qHermiteCoeff hl f₁ qs - qHermiteCoeff hl f₂ qs := by
  let μ : Measure ℝ := qLaw hl
  let μk : Measure (Fin k → ℝ) := Measure.pi fun _ : Fin k => μ
  haveI : IsProbabilityMeasure μ := inferInstance
  haveI : IsProbabilityMeasure μk := inferInstance
  have hR : 1 < chebR lam := chebR_gt_one hl
  have hI_ae : ∀ᵐ xs : Fin k → ℝ ∂μk, ∀ i : Fin k, xs i ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) :=
    ae_all_iff.mpr fun i =>
      (MeasureTheory.measurePreserving_eval (fun _ : Fin k => μ) i).quasiMeasurePreserving.ae (qLaw_ae_mem_Icc hl)
  have hres : μk.restrict (Set.pi Set.univ fun _ : Fin k => Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) = μk :=
    Measure.restrict_eq_self_of_ae_mem (hI_ae.mono fun xs hxs i _ => hxs i)
  have hint : ∀ {f : (Fin k → ℝ) → ℝ} (c : ChebRep lam k (chebR lam) f),
      Integrable (fun xs : Fin k → ℝ => f xs * ∏ i : Fin k, orthoQHermite lam (qs i) (xs i)) μk := by
    intro f c
    have hcont : ContinuousOn (fun xs : Fin k → ℝ => f xs * ∏ i : Fin k, orthoQHermite lam (qs i) (xs i))
        (Set.pi Set.univ fun _ : Fin k => Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) :=
      (c.continuousOn_Icc hl hR).mul
        (continuous_finset_prod _ fun i _ => (orthoQHermite_continuous lam (qs i)).comp (continuous_apply i)).continuousOn
    exact qLaw_pi_integrable_of_continuousOn hl hcont
  unfold qHermiteCoeff
  have hsub : (fun xs : Fin k → ℝ => (f₁ xs - f₂ xs) * ∏ i : Fin k, orthoQHermite lam (qs i) (xs i)) =
      fun xs => f₁ xs * (∏ i : Fin k, orthoQHermite lam (qs i) (xs i)) -
        f₂ xs * (∏ i : Fin k, orthoQHermite lam (qs i) (xs i)) := funext fun xs => sub_mul _ _ _
  rw [hsub, integral_sub (hint c₁) (hint c₂)]

/-- Linearity of `markovKernelPow` under subtraction of `ChebRep` functions for `θ ≥ 0`. -/
theorem markovKernelPow_sub {lam : ℝ} (hl : 0 < lam) {k : ℕ} {f₁ f₂ : (Fin k → ℝ) → ℝ}
    (c₁ : ChebRep lam k (chebR lam) f₁) (c₂ : ChebRep lam k (chebR lam) f₂)
    {θ : ℝ} (hθ : 0 ≤ θ) {xs : Fin k → ℝ}
    (hxs : ∀ i, xs i ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) :
    markovKernelPow hl θ (fun ys => f₁ ys - f₂ ys) xs =
      markovKernelPow hl θ f₁ xs - markovKernelPow hl θ f₂ xs := by
  have hR : 1 < chebR lam := chebR_gt_one hl
  have hBq : 0 < qHermiteConst lam := qHermiteConst_pos hl
  have hsum : ∀ {f : (Fin k → ℝ) → ℝ} (c : ChebRep lam k (chebR lam) f),
      Summable (fun qs : Fin k → ℕ =>
        Real.exp (-((∑ i : Fin k, qs i : ℕ) : ℝ) * θ) * qHermiteCoeff hl f qs *
          ∏ i : Fin k, orthoQHermite lam (qs i) (xs i)) := by
    intro f c
    have hcoeff_bd : ∀ qs : Fin k → ℕ, |qHermiteCoeff hl f qs| ≤
        ∑' ps : Fin k → ℕ, |c.coeff ps| * ∏ i : Fin k, |chebToQHCoeff hl (ps i) (qs i)| := by
      intro qs
      rw [qHermiteCoeff_eq_tsum_cheb hl c qs]
      have hsc : Summable (fun ps : Fin k → ℕ => |c.coeff ps|) :=
        c.summable_weighted.of_nonneg_of_le (fun _ => abs_nonneg _) fun ps =>
          le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ hR.le)
      have hs1 : Summable (fun ps : Fin k → ℕ => |c.coeff ps| * ∏ i : Fin k, |chebToQHCoeff hl (ps i) (qs i)|) :=
        hsc.of_nonneg_of_le (fun _ => by positivity) fun ps =>
          mul_le_of_le_one_right (abs_nonneg _)
            (Finset.prod_le_one (fun _ _ => abs_nonneg _) fun i _ => chebToQHCoeff_abs_le_one hl (ps i) (qs i))
      have hs2 : Summable (fun ps : Fin k → ℕ => ‖c.coeff ps * ∏ i : Fin k, chebToQHCoeff hl (ps i) (qs i)‖) :=
        hs1.congr fun ps => by rw [Real.norm_eq_abs, abs_mul, Finset.abs_prod]
      exact (norm_tsum_le_tsum_norm hs2).trans_eq (tsum_congr fun ps => by rw [Real.norm_eq_abs, abs_mul, Finset.abs_prod])
    have hsum_cheb2 : Summable (fun ps : Fin k → ℕ => |c.coeff ps| * ∏ i : Fin k, ((ps i : ℝ) + 1) ^ 2) :=
      chebRep_summable_poly hl c 2
    let g (ps qs : Fin k → ℕ) : ℝ :=
      |c.coeff ps| * (∏ i : Fin k, |chebToQHCoeff hl (ps i) (qs i)|) *
        ((qHermiteConst lam) ^ k * ∏ i : Fin k, ((qs i : ℝ) + 1))
    have hg_prod : Summable (fun p : (Fin k → ℕ) × (Fin k → ℕ) => g p.1 p.2) := by
      rw [summable_prod_of_nonneg (fun _ => by dsimp only [g]; positivity)]
      refine ⟨fun ps => summable_of_ne_finset_zero (s := Fintype.piFinset fun i => Finset.range (ps i + 1)) fun qs hnot => ?_, ?_⟩
      · rw [Fintype.mem_piFinset] at hnot; push_neg at hnot
        obtain ⟨i, hi⟩ := hnot; rw [Finset.mem_range, not_lt] at hi
        dsimp only [g]
        rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [chebToQHCoeff_eq_zero_of_lt hl (by omega), abs_zero]),
          mul_zero, zero_mul]
      · refine (hsum_cheb2.mul_left ((qHermiteConst lam) ^ k)).of_nonneg_of_le (fun _ => tsum_nonneg fun _ => by dsimp only [g]; positivity) fun ps => ?_
        let box : Finset (Fin k → ℕ) := Fintype.piFinset fun i => Finset.range (ps i + 1)
        rw [tsum_eq_sum (s := box) fun qs hnot => by
          dsimp only [box] at hnot; rw [Fintype.mem_piFinset] at hnot; push_neg at hnot
          obtain ⟨i, hi⟩ := hnot; rw [Finset.mem_range, not_lt] at hi
          dsimp only [g]
          rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [chebToQHCoeff_eq_zero_of_lt hl (by omega), abs_zero]),
            mul_zero, zero_mul]]
        have hbox_le : ∀ qs ∈ box, g ps qs ≤ (qHermiteConst lam) ^ k * |c.coeff ps| * ∏ i : Fin k, ((ps i : ℝ) + 1) := by
          intro qs hqs
          dsimp only [g]
          have h1 : (∏ i : Fin k, |chebToQHCoeff hl (ps i) (qs i)|) ≤ 1 :=
            Finset.prod_le_one (fun _ _ => abs_nonneg _) fun i _ => chebToQHCoeff_abs_le_one hl (ps i) (qs i)
          have h2 : (∏ i : Fin k, ((qs i : ℝ) + 1)) ≤ ∏ i : Fin k, ((ps i : ℝ) + 1) :=
            Finset.prod_le_prod (fun _ _ => by positivity) fun i _ => by
              exact_mod_cast Nat.add_le_add_right (Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp hqs i))) 1
          calc |c.coeff ps| * (∏ i, |chebToQHCoeff hl (ps i) (qs i)|) * ((qHermiteConst lam) ^ k * ∏ i, ((qs i : ℝ) + 1))
              ≤ |c.coeff ps| * 1 * ((qHermiteConst lam) ^ k * ∏ i, ((ps i : ℝ) + 1)) := by gcongr
            _ = (qHermiteConst lam) ^ k * |c.coeff ps| * ∏ i, ((ps i : ℝ) + 1) := by ring
        calc ∑ qs ∈ box, g ps qs ≤ ∑ _qs ∈ box, ((qHermiteConst lam) ^ k * |c.coeff ps| * ∏ i, ((ps i : ℝ) + 1)) :=
              Finset.sum_le_sum hbox_le
          _ = (box.card : ℝ) * ((qHermiteConst lam) ^ k * |c.coeff ps| * ∏ i, ((ps i : ℝ) + 1)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ = (qHermiteConst lam) ^ k * (|c.coeff ps| * ∏ i, ((ps i : ℝ) + 1) ^ 2) := by
              have hcard : (box.card : ℝ) = ∏ i : Fin k, ((ps i : ℝ) + 1) := by
                dsimp only [box]; rw [Fintype.card_piFinset]; push_cast
                exact Finset.prod_congr rfl fun i _ => by simp
              rw [hcard]
              have hsq : (∏ i : Fin k, ((ps i : ℝ) + 1)) * (∏ i : Fin k, ((ps i : ℝ) + 1)) =
                  ∏ i : Fin k, ((ps i : ℝ) + 1) ^ 2 := by
                rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun i _ => (sq _).symm
              calc (∏ i, ((ps i : ℝ) + 1)) * ((qHermiteConst lam) ^ k * |c.coeff ps| * ∏ i, ((ps i : ℝ) + 1))
                  = (qHermiteConst lam) ^ k * (|c.coeff ps| * ((∏ i, ((ps i : ℝ) + 1)) * (∏ i, ((ps i : ℝ) + 1)))) := by ring
                _ = _ := by rw [hsq]
    have hg_swap : Summable (fun qs : Fin k → ℕ => ∑' ps : Fin k → ℕ, g ps qs) :=
      ((summable_prod_of_nonneg (fun _ => by
        dsimp only [g]
        exact mul_nonneg (mul_nonneg (abs_nonneg _) (Finset.prod_nonneg fun _ _ => abs_nonneg _))
          (mul_nonneg (pow_nonneg (qHermiteConst_pos hl).le _)
            (Finset.prod_nonneg fun _ _ => add_nonneg (Nat.cast_nonneg _) zero_le_one)))).mp
        (hg_prod.comp_injective (Equiv.prodComm _ _).injective)).2
    refine Summable.of_norm_bounded hg_swap fun qs => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), Finset.abs_prod]
    have hexp : Real.exp (-((∑ i : Fin k, qs i : ℕ) : ℝ) * θ) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) (∑ i : Fin k, qs i)])
    have hE : (∏ i : Fin k, |orthoQHermite lam (qs i) (xs i)|) ≤ (qHermiteConst lam) ^ k * ∏ i : Fin k, ((qs i : ℝ) + 1) := by
      calc ∏ i : Fin k, |orthoQHermite lam (qs i) (xs i)|
          ≤ ∏ i : Fin k, (qHermiteConst lam * ((qs i : ℝ) + 1)) :=
            Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun i _ => orthoQHermite_abs_le hl (qs i) (hxs i)
        _ = (qHermiteConst lam) ^ k * ∏ i : Fin k, ((qs i : ℝ) + 1) := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
    calc Real.exp (-((∑ i : Fin k, qs i : ℕ) : ℝ) * θ) * |qHermiteCoeff hl f qs| * ∏ i, |orthoQHermite lam (qs i) (xs i)|
        ≤ 1 * (∑' ps, |c.coeff ps| * ∏ i, |chebToQHCoeff hl (ps i) (qs i)|) *
            ((qHermiteConst lam) ^ k * ∏ i, ((qs i : ℝ) + 1)) :=
          mul_le_mul (mul_le_mul hexp (hcoeff_bd qs) (abs_nonneg _) zero_le_one) hE (by positivity) (by positivity)
      _ = ∑' ps, g ps qs := by rw [one_mul, ← tsum_mul_right]
  unfold markovKernelPow
  simp_rw [qHermiteCoeff_sub hl c₁ c₂, mul_sub, sub_mul]
  exact (hsum c₁).tsum_sub (hsum c₂)

/-- Permutation embedding `![0, 1, 2, 3, 5, 4] : Fin 6 ↪ Fin 6` for `nativeB6Fun`. -/
def b6Perm : Fin 6 ↪ Fin 6 := ⟨![0, 1, 2, 3, 5, 4], by decide⟩

/-- The `κ₆` part of `nativeOmegaRaw`. -/
def nativeB6Fun {lam : ℝ} (hl : 0 < lam) (xs : Fin 6 → ℝ) : ℝ :=
  nativeQCumulantDensity hl ![xs 0, xs 1, xs 2, xs 3, xs 5, xs 4]

/-- The `κ₄ · κ₄` part of `nativeOmegaRaw` (retaining shared old endpoints `xs 0, xs 3`). -/
def nativeB44Fun {lam : ℝ} (hl : 0 < lam) (xs : Fin 6 → ℝ) : ℝ :=
  nativeQCumulantDensity hl ![xs 0, xs 1, xs 2, xs 3] *
  nativeQCumulantDensity hl ![xs 0, xs 4, xs 5, xs 3]

/-- `ChebRep` of `nativeB6Fun hl` at radius `chebR lam`. -/
def nativeB6Fun_chebRep {lam : ℝ} (hl : 0 < lam) : ChebRep lam 6 (chebR lam) (nativeB6Fun hl) :=
  ((nativeQCumulant_chebRep hl 6).pullbackEmb (le_trans zero_le_one (chebR_gt_one hl).le) b6Perm).congr fun xs _ => by
    unfold nativeB6Fun b6Perm; congr 1; funext i; fin_cases i <;> rfl

/-- `ChebRep` of `nativeB44Fun hl` at radius `chebR lam`. -/
def nativeB44Fun_chebRep {lam : ℝ} (hl : 0 < lam) : ChebRep lam 6 (chebR lam) (nativeB44Fun hl) := by
  have hR1 : 1 ≤ chebR lam := (chebR_gt_one hl).le
  have hR0 : 0 ≤ chebR lam := le_trans zero_le_one hR1
  let e4a : Fin 4 ↪ Fin 6 := ⟨![0, 1, 2, 3], by decide⟩
  let e4b : Fin 4 ↪ Fin 6 := ⟨![0, 4, 5, 3], by decide⟩
  let r4a := (nativeQCumulant_chebRep hl 4).pullbackEmb hR0 e4a
  let r4b := (nativeQCumulant_chebRep hl 4).pullbackEmb hR0 e4b
  exact (r4a.mul hl hR1 r4b).congr fun xs _ => by
    unfold nativeB44Fun
    have h4a : (fun i : Fin 4 => xs (e4a i)) = ![xs 0, xs 1, xs 2, xs 3] := by funext i; fin_cases i <;> rfl
    have h4b : (fun i : Fin 4 => xs (e4b i)) = ![xs 0, xs 4, xs 5, xs 3] := by funext i; fin_cases i <;> rfl
    simp only [h4a, h4b]

/-- Exact `κ₆` part of `nativeMatB hl h θ m n`. -/
def nativeMatB6 {lam : ℝ} (hl : 0 < lam) (h : ℕ) (θ : ℝ) (m n : HeadIdx4 h) : ℝ :=
  let μ : Measure ℝ := qLaw hl
  16 * ∫ x₀, ∫ x₁, ∫ x₂, ∫ x₃, ∫ y₁, ∫ y₂,
    fullDressedBasis4 lam m.val x₀ x₁ x₂ x₃ * fullDressedBasis4 lam n.val x₀ y₁ y₂ x₃ *
      markovKernelPow hl θ (nativeB6Fun hl) ![x₀, x₁, x₂, x₃, y₁, y₂] ∂μ ∂μ ∂μ ∂μ ∂μ ∂μ

/-- Exact `κ₄ · κ₄` part of `nativeMatB hl h θ m n`. -/
def nativeMatB44 {lam : ℝ} (hl : 0 < lam) (h : ℕ) (θ : ℝ) (m n : HeadIdx4 h) : ℝ :=
  let μ : Measure ℝ := qLaw hl
  16 * ∫ x₀, ∫ x₁, ∫ x₂, ∫ x₃, ∫ y₁, ∫ y₂,
    fullDressedBasis4 lam m.val x₀ x₁ x₂ x₃ * fullDressedBasis4 lam n.val x₀ y₁ y₂ x₃ *
      markovKernelPow hl θ (nativeB44Fun hl) ![x₀, x₁, x₂, x₃, y₁, y₂] ∂μ ∂μ ∂μ ∂μ ∂μ ∂μ

private theorem fullDressedBasis4_fin6_0123_continuousOn {lam : ℝ} (hl : 0 < lam) (m : Fin 4 → ℕ) :
    ContinuousOn (fun xs : Fin 6 → ℝ => fullDressedBasis4 lam m (xs 0) (xs 1) (xs 2) (xs 3))
      (Set.pi Set.univ fun _ : Fin 6 => Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) := by
  have hmap : Continuous (fun xs : Fin 6 → ℝ => ![xs 0, xs 1, xs 2, xs 3]) :=
    continuous_pi fun i => by fin_cases i <;> exact continuous_apply _
  have heq : (fun xs : Fin 6 → ℝ => fullDressedBasis4 lam m (xs 0) (xs 1) (xs 2) (xs 3)) =
      (fun ys : Fin 4 → ℝ => fullDressedBasis4 lam m (ys 0) (ys 1) (ys 2) (ys 3)) ∘
        (fun xs : Fin 6 → ℝ => ![xs 0, xs 1, xs 2, xs 3]) := by
    funext xs; dsimp only [Function.comp_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons]
  rw [heq]
  exact (fullDressedBasis4_continuousOn hl m).comp hmap.continuousOn fun xs hxs i _ => by
    fin_cases i <;> exact hxs _ (Set.mem_univ _)

private theorem fullDressedBasis4_fin6_0453_continuousOn {lam : ℝ} (hl : 0 < lam) (n : Fin 4 → ℕ) :
    ContinuousOn (fun xs : Fin 6 → ℝ => fullDressedBasis4 lam n (xs 0) (xs 4) (xs 5) (xs 3))
      (Set.pi Set.univ fun _ : Fin 6 => Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) := by
  have hmap : Continuous (fun xs : Fin 6 → ℝ => ![xs 0, xs 4, xs 5, xs 3]) :=
    continuous_pi fun i => by fin_cases i <;> exact continuous_apply _
  have heq : (fun xs : Fin 6 → ℝ => fullDressedBasis4 lam n (xs 0) (xs 4) (xs 5) (xs 3)) =
      (fun ys : Fin 4 → ℝ => fullDressedBasis4 lam n (ys 0) (ys 1) (ys 2) (ys 3)) ∘
        (fun xs : Fin 6 → ℝ => ![xs 0, xs 4, xs 5, xs 3]) := by
    funext xs; dsimp only [Function.comp_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons]
  rw [heq]
  exact (fullDressedBasis4_continuousOn hl n).comp hmap.continuousOn fun xs hxs i _ => by
    fin_cases i <;> exact hxs _ (Set.mem_univ _)

/-- Exact split `nativeMatB = nativeMatB6 - nativeMatB44` for `θ ≥ 0`. -/
theorem nativeMatB_eq_sub {lam : ℝ} (hl : 0 < lam) (h : ℕ) {θ : ℝ} (hθ : 0 ≤ θ)
    (m n : HeadIdx4 h) :
    nativeMatB hl h θ m n = nativeMatB6 hl h θ m n - nativeMatB44 hl h θ m n := by
  let μ : Measure ℝ := qLaw hl
  let μ6 : Measure (Fin 6 → ℝ) := Measure.pi fun _ : Fin 6 => μ
  haveI : IsProbabilityMeasure μ := inferInstance
  haveI : IsProbabilityMeasure μ6 := inferInstance
  let R₁ := (1 + chebR lam) / 2
  have hR₁ : 1 < R₁ := by dsimp only [R₁]; linarith [chebR_gt_one hl]
  have hR₁lt : R₁ < chebR lam := by dsimp only [R₁]; linarith [chebR_gt_one hl]
  obtain ⟨cOm, _⟩ := markovKernelPow_chebRep hl hR₁.le hR₁lt hθ (nativeOmegaRaw_chebRep hl)
  obtain ⟨cB6, _⟩ := markovKernelPow_chebRep hl hR₁.le hR₁lt hθ (nativeB6Fun_chebRep hl)
  obtain ⟨cB44, _⟩ := markovKernelPow_chebRep hl hR₁.le hR₁lt hθ (nativeB44Fun_chebRep hl)
  have hF1 := fullDressedBasis4_fin6_0123_continuousOn hl m.val
  have hF2 := fullDressedBasis4_fin6_0453_continuousOn hl n.val
  have hpiOm := pi_integral_fin6_curried hl
    (f := fun x₀ x₁ x₂ x₃ y₁ y₂ => fullDressedBasis4 lam m.val x₀ x₁ x₂ x₃ * fullDressedBasis4 lam n.val x₀ y₁ y₂ x₃ *
      markovKernelPow hl θ (nativeOmegaRaw hl) ![x₀, x₁, x₂, x₃, y₁, y₂])
    (((hF1.mul hF2).mul (cOm.continuousOn_Icc hl hR₁)).congr fun xs _ => by
      have hvec : ![xs 0, xs 1, xs 2, xs 3, xs 4, xs 5] = xs := by funext i; fin_cases i <;> rfl
      simp only [hvec, Pi.mul_apply])
  have hpiB6 := pi_integral_fin6_curried hl
    (f := fun x₀ x₁ x₂ x₃ y₁ y₂ => fullDressedBasis4 lam m.val x₀ x₁ x₂ x₃ * fullDressedBasis4 lam n.val x₀ y₁ y₂ x₃ *
      markovKernelPow hl θ (nativeB6Fun hl) ![x₀, x₁, x₂, x₃, y₁, y₂])
    (((hF1.mul hF2).mul (cB6.continuousOn_Icc hl hR₁)).congr fun xs _ => by
      have hvec : ![xs 0, xs 1, xs 2, xs 3, xs 4, xs 5] = xs := by funext i; fin_cases i <;> rfl
      simp only [hvec, Pi.mul_apply])
  have hpiB44 := pi_integral_fin6_curried hl
    (f := fun x₀ x₁ x₂ x₃ y₁ y₂ => fullDressedBasis4 lam m.val x₀ x₁ x₂ x₃ * fullDressedBasis4 lam n.val x₀ y₁ y₂ x₃ *
      markovKernelPow hl θ (nativeB44Fun hl) ![x₀, x₁, x₂, x₃, y₁, y₂])
    (((hF1.mul hF2).mul (cB44.continuousOn_Icc hl hR₁)).congr fun xs _ => by
      have hvec : ![xs 0, xs 1, xs 2, xs 3, xs 4, xs 5] = xs := by funext i; fin_cases i <;> rfl
      simp only [hvec, Pi.mul_apply])
  unfold nativeMatB nativeMatB6 nativeMatB44 nativeOmegaTheta; dsimp only
  rw [← hpiOm, ← hpiB6, ← hpiB44, ← mul_sub]
  congr 1
  have hI_ae : ∀ᵐ xs : Fin 6 → ℝ ∂μ6, ∀ i : Fin 6, xs i ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) :=
    ae_all_iff.mpr fun i =>
      (MeasureTheory.measurePreserving_eval (fun _ : Fin 6 => μ) i).quasiMeasurePreserving.ae (qLaw_ae_mem_Icc hl)
  have hvec_eq : ∀ xs : Fin 6 → ℝ, ![xs 0, xs 1, xs 2, xs 3, xs 4, xs 5] = xs := fun xs => by
    funext i; fin_cases i <;> rfl
  have hae : (fun xs : Fin 6 → ℝ =>
        fullDressedBasis4 lam m.val (xs 0) (xs 1) (xs 2) (xs 3) *
        fullDressedBasis4 lam n.val (xs 0) (xs 4) (xs 5) (xs 3) *
        markovKernelPow hl θ (nativeOmegaRaw hl) ![xs 0, xs 1, xs 2, xs 3, xs 4, xs 5]) =ᵐ[μ6]
      fun xs =>
        fullDressedBasis4 lam m.val (xs 0) (xs 1) (xs 2) (xs 3) *
        fullDressedBasis4 lam n.val (xs 0) (xs 4) (xs 5) (xs 3) *
        markovKernelPow hl θ (nativeB6Fun hl) ![xs 0, xs 1, xs 2, xs 3, xs 4, xs 5] -
        fullDressedBasis4 lam m.val (xs 0) (xs 1) (xs 2) (xs 3) *
        fullDressedBasis4 lam n.val (xs 0) (xs 4) (xs 5) (xs 3) *
        markovKernelPow hl θ (nativeB44Fun hl) ![xs 0, xs 1, xs 2, xs 3, xs 4, xs 5] :=
    hI_ae.mono fun xs hxs => by
      simp only [hvec_eq]
      have hsub : nativeOmegaRaw hl = fun ys => nativeB6Fun hl ys - nativeB44Fun hl ys := rfl
      rw [hsub, markovKernelPow_sub hl (nativeB6Fun_chebRep hl) (nativeB44Fun_chebRep hl) hθ hxs, mul_sub]
  rw [integral_congr_ae hae, integral_sub
    (qLaw_pi_integrable_of_continuousOn hl (((hF1.mul hF2).mul (cB6.continuousOn_Icc hl hR₁)).congr fun xs _ => by simp only [hvec_eq, Pi.mul_apply]))
    (qLaw_pi_integrable_of_continuousOn hl (((hF1.mul hF2).mul (cB44.continuousOn_Icc hl hR₁)).congr fun xs _ => by simp only [hvec_eq, Pi.mul_apply]))]

/-- 1D factor for `nativeMatB6` at coordinate `i : Fin 4`. -/
def nativeB6Factor {lam : ℝ} (hl : 0 < lam) (θ : ℝ) (r r' : Fin 4 → ℕ) (qs : Fin 6 → ℕ)
    {h : ℕ} (m n : HeadIdx4 h) (i : Fin 4) : ℝ :=
  match i with
  | 0 => ∑ p ∈ Finset.range (r 0 + r' 0 + 1), tripleQH hl (r 0) (r' 0) p * nativePairKernel hl θ p (qs 0) (m.val 0) (n.val 0)
  | 1 => native1DCoeff hl θ (r 1) (m.val 1) (qs 1) * native1DCoeff hl θ (r' 1) (n.val 1) (qs 4)
  | 2 => native1DCoeff hl θ (r 2) (m.val 2) (qs 2) * native1DCoeff hl θ (r' 2) (n.val 2) (qs 5)
  | 3 => ∑ p ∈ Finset.range (r 3 + r' 3 + 1), tripleQH hl (r 3) (r' 3) p * nativePairKernel hl θ p (qs 3) (m.val 3) (n.val 3)

/-- 1D factor for the PM-averaged `κ₆` matrix at coordinate `i : Fin 4`. -/
def pmB6Factor {lam : ℝ} (hl : 0 < lam) {J₀ : ℕ} (hJ₀ : 0 < J₀) (τ b : ℝ)
    (r r' : Fin 4 → ℕ) (qs : Fin 6 → ℕ) {h : ℕ} (m n : HeadIdx4 h) (i : Fin 4) : ℝ :=
  match i with
  | 0 => ∑ p ∈ Finset.range (r 0 + r' 0 + 1), tripleQH hl (r 0) (r' 0) p *
           ∑ α : Fin J₀, pmPairKernel hl hJ₀ τ b α p (m.val 0) (n.val 0) * cellProbAvg hl hJ₀ α (orthoQHermite lam (qs 0))
  | 1 => (∑ α : Fin J₀, pmCellCoeff hl hJ₀ τ b α (r 1) (m.val 1) * cellProbAvg hl hJ₀ α (orthoQHermite lam (qs 1))) *
         (∑ α : Fin J₀, pmCellCoeff hl hJ₀ τ b α (r' 1) (n.val 1) * cellProbAvg hl hJ₀ α (orthoQHermite lam (qs 4)))
  | 2 => (∑ α : Fin J₀, pmCellCoeff hl hJ₀ τ b α (r 2) (m.val 2) * cellProbAvg hl hJ₀ α (orthoQHermite lam (qs 2))) *
         (∑ α : Fin J₀, pmCellCoeff hl hJ₀ τ b α (r' 2) (n.val 2) * cellProbAvg hl hJ₀ α (orthoQHermite lam (qs 5)))
  | 3 => ∑ p ∈ Finset.range (r 3 + r' 3 + 1), tripleQH hl (r 3) (r' 3) p *
           ∑ α : Fin J₀, pmPairKernel hl hJ₀ τ b α p (m.val 3) (n.val 3) * cellProbAvg hl hJ₀ α (orthoQHermite lam (qs 3))

/-- Exact `tsum` expansion of `nativeMatB6 hl h θ m n` in terms of `∏ i : Fin 4, nativeB6Factor`. -/
theorem nativeMatB6_eq_tsum {lam : ℝ} (hl : 0 < lam) (h : ℕ) {θ : ℝ} (hθ : 0 ≤ θ)
    (m n : HeadIdx4 h) :
    let cG4 := nativeG4_chebRep hl
    let cB6 := nativeB6Fun_chebRep hl
    let box4 (q : Fin 4 → ℕ) : Finset (Fin 4 → ℕ) := Fintype.piFinset fun i => Finset.range (q i + 1)
    let box6 (q : Fin 6 → ℕ) : Finset (Fin 6 → ℕ) := Fintype.piFinset fun i => Finset.range (q i + 1)
    nativeMatB6 hl h θ m n =
      ∑' t : (Fin 4 → ℕ) × (Fin 4 → ℕ) × (Fin 6 → ℕ),
        16 * cG4.coeff t.1 * cG4.coeff t.2.1 * cB6.coeff t.2.2 *
          ∑ r ∈ box4 t.1, ∑ r' ∈ box4 t.2.1, ∑ qs ∈ box6 t.2.2,
            (∏ i : Fin 4, chebToQHCoeff hl (t.1 i) (r i)) *
            (∏ j : Fin 4, chebToQHCoeff hl (t.2.1 j) (r' j)) *
            (∏ k : Fin 6, chebToQHCoeff hl (t.2.2 k) (qs k)) *
            ∏ i : Fin 4, nativeB6Factor hl θ r r' qs m n i := by
  intro cG4 cB6 box4 box6
  let μ : Measure ℝ := qLaw hl
  let μ6 : Measure (Fin 6 → ℝ) := Measure.pi fun _ : Fin 6 => μ
  haveI : IsProbabilityMeasure μ := inferInstance
  haveI : IsProbabilityMeasure μ6 := inferInstance
  have hR : 1 < chebR lam := chebR_gt_one hl
  have ha : 0 < bohrRawRadius lam := (bohr_raw_radius_lt_wall hl).1
  have hBq : 0 < qHermiteConst lam := qHermiteConst_pos hl
  let R₁ := (1 + chebR lam) / 2
  have hR₁ : 1 < R₁ := by dsimp only [R₁]; linarith
  have hR₁lt : R₁ < chebR lam := by dsimp only [R₁]; linarith
  obtain ⟨cB6θ, _⟩ := markovKernelPow_chebRep hl hR₁.le hR₁lt hθ cB6
  have hF1 := fullDressedBasis4_fin6_0123_continuousOn hl m.val
  have hF2 := fullDressedBasis4_fin6_0453_continuousOn hl n.val
  unfold nativeMatB6; dsimp only
  have hpiB6_cur := pi_integral_fin6_curried hl
    (f := fun x₀ x₁ x₂ x₃ y₁ y₂ => fullDressedBasis4 lam m.val x₀ x₁ x₂ x₃ * fullDressedBasis4 lam n.val x₀ y₁ y₂ x₃ *
      markovKernelPow hl θ (nativeB6Fun hl) ![x₀, x₁, x₂, x₃, y₁, y₂])
    (((hF1.mul hF2).mul (cB6θ.continuousOn_Icc hl hR₁)).congr fun xs _ => by
      have hvec : ![xs 0, xs 1, xs 2, xs 3, xs 4, xs 5] = xs := by funext i; fin_cases i <;> rfl
      simp only [hvec, Pi.mul_apply])
  rw [← hpiB6_cur]
  have hvec_eq_int : (∫ xs : Fin 6 → ℝ,
        fullDressedBasis4 lam m.val (xs 0) (xs 1) (xs 2) (xs 3) *
        fullDressedBasis4 lam n.val (xs 0) (xs 4) (xs 5) (xs 3) *
        markovKernelPow hl θ (nativeB6Fun hl) ![xs 0, xs 1, xs 2, xs 3, xs 4, xs 5] ∂μ6) =
      ∫ xs : Fin 6 → ℝ,
        fullDressedBasis4 lam m.val (xs 0) (xs 1) (xs 2) (xs 3) *
        fullDressedBasis4 lam n.val (xs 0) (xs 4) (xs 5) (xs 3) *
        markovKernelPow hl θ (nativeB6Fun hl) xs ∂μ6 :=
    integral_congr_ae (Eventually.of_forall fun xs => by
      dsimp only
      have hvec : ![xs 0, xs 1, xs 2, xs 3, xs 4, xs 5] = xs := by funext i; fin_cases i <;> rfl
      rw [hvec])
  rw [hvec_eq_int]
  have hI_ae : ∀ᵐ xs : Fin 6 → ℝ ∂μ6, ∀ k : Fin 6, xs k ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) :=
    ae_all_iff.mpr fun k =>
      (MeasureTheory.measurePreserving_eval (fun _ : Fin 6 => μ) k).quasiMeasurePreserving.ae (qLaw_ae_mem_Icc hl)
  let phiG1 (l : Fin 4 → ℕ) (xs : Fin 6 → ℝ) : ℝ :=
    cG4.coeff l * ∏ i : Fin 4, (T ℝ (l i : ℤ)).eval (xs (![0, 1, 2, 3] i) / bohrRawRadius lam)
  let phiG2 (l' : Fin 4 → ℕ) (xs : Fin 6 → ℝ) : ℝ :=
    cG4.coeff l' * ∏ i : Fin 4, (T ℝ (l' i : ℤ)).eval (xs (![0, 4, 5, 3] i) / bohrRawRadius lam)
  let phiK (ps : Fin 6 → ℕ) (xs : Fin 6 → ℝ) : ℝ :=
    cB6.coeff ps * ∏ k : Fin 6, ∑ q ∈ Finset.range (ps k + 1),
      chebToQHCoeff hl (ps k) q * Real.exp (-θ * (q : ℝ)) * orthoQHermite lam q (xs k)
  let term (t : (Fin 4 → ℕ) × (Fin 4 → ℕ) × (Fin 6 → ℕ)) (xs : Fin 6 → ℝ) : ℝ :=
    phiG1 t.1 xs * phiG2 t.2.1 xs * phiK t.2.2 xs *
      (orthoBasis4 lam m.val ![xs 0, xs 1, xs 2, xs 3] * orthoBasis4 lam n.val ![xs 0, xs 4, xs 5, xs 3])
  let M_mn : ℝ := (qHermiteConst lam) ^ 8 * (∏ i : Fin 4, ((m.val i : ℝ) + 1)) * (∏ j : Fin 4, ((n.val j : ℝ) + 1))
  have hMmn_nn : 0 ≤ M_mn := by dsimp only [M_mn]; positivity
  have hsumG0 : Summable (fun l : Fin 4 → ℕ => |cG4.coeff l|) :=
    cG4.summable_weighted.of_nonneg_of_le (fun _ => abs_nonneg _) fun l => le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ hR.le)
  have hsumK2 : Summable (fun ps : Fin 6 → ℕ => |cB6.coeff ps| * ∏ k : Fin 6, ((ps k : ℝ) + 1) ^ 2) :=
    chebRep_summable_poly hl cB6 2
  let B_term (t : (Fin 4 → ℕ) × (Fin 4 → ℕ) × (Fin 6 → ℕ)) : ℝ :=
    |cG4.coeff t.1| * |cG4.coeff t.2.1| * ((qHermiteConst lam) ^ 6 * (|cB6.coeff t.2.2| * ∏ k : Fin 6, ((t.2.2 k : ℝ) + 1) ^ 2)) * M_mn
  have hB_sum : Summable B_term := by
    have h2 : Summable (fun q : (Fin 4 → ℕ) × (Fin 6 → ℕ) =>
        |cG4.coeff q.1| * ((qHermiteConst lam) ^ 6 * (|cB6.coeff q.2| * ∏ k : Fin 6, ((q.2 k : ℝ) + 1) ^ 2))) :=
      hsumG0.mul_of_nonneg (hsumK2.mul_left _) (fun _ => abs_nonneg _) (fun _ => by positivity)
    exact ((hsumG0.mul_of_nonneg h2 (fun _ => abs_nonneg _) (fun _ => by positivity)).mul_right M_mn).congr
      fun t => by dsimp only [B_term]; ring
  have hterm_meas : ∀ t, AEStronglyMeasurable (term t) μ6 := by
    intro t
    have h1 : Continuous (phiG1 t.1) := continuous_const.mul (continuous_finset_prod _ fun i _ =>
      ((T ℝ (t.1 i : ℤ)).continuous).comp ((continuous_apply (![0, 1, 2, 3] i)).div_const _))
    have h2 : Continuous (phiG2 t.2.1) := continuous_const.mul (continuous_finset_prod _ fun i _ =>
      ((T ℝ (t.2.1 i : ℤ)).continuous).comp ((continuous_apply (![0, 4, 5, 3] i)).div_const _))
    have h3 : Continuous (phiK t.2.2) := continuous_const.mul (continuous_finset_prod _ fun k _ =>
      continuous_finset_sum _ fun q _ => continuous_const.mul ((orthoQHermite_continuous lam q).comp (continuous_apply k)))
    have h4 : Continuous (fun xs : Fin 6 → ℝ => orthoBasis4 lam m.val ![xs 0, xs 1, xs 2, xs 3]) :=
      continuous_finset_prod _ fun i _ => (orthoQHermite_continuous lam (m.val i)).comp (by fin_cases i <;> exact continuous_apply _)
    have h5 : Continuous (fun xs : Fin 6 → ℝ => orthoBasis4 lam n.val ![xs 0, xs 4, xs 5, xs 3]) :=
      continuous_finset_prod _ fun j _ => (orthoQHermite_continuous lam (n.val j)).comp (by fin_cases j <;> exact continuous_apply _)
    exact (((h1.mul h2).mul h3).mul (h4.mul h5)).aestronglyMeasurable
  have hphiK_bd : ∀ (ps : Fin 6 → ℕ) (xs : Fin 6 → ℝ),
      (∀ k : Fin 6, xs k ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) →
      |phiK ps xs| ≤ (qHermiteConst lam) ^ 6 * (|cB6.coeff ps| * ∏ k : Fin 6, ((ps k : ℝ) + 1) ^ 2) := by
    intro ps xs hxs
    dsimp only [phiK]; rw [abs_mul, Finset.abs_prod]
    have hprod : (∏ k : Fin 6, |∑ q ∈ Finset.range (ps k + 1),
          chebToQHCoeff hl (ps k) q * Real.exp (-θ * (q : ℝ)) * orthoQHermite lam q (xs k)|) ≤
        (qHermiteConst lam) ^ 6 * ∏ k : Fin 6, ((ps k : ℝ) + 1) ^ 2 := by
      calc ∏ k : Fin 6, |∑ q ∈ Finset.range (ps k + 1), _|
          ≤ ∏ k : Fin 6, (qHermiteConst lam * ((ps k : ℝ) + 1) ^ 2) := by
            refine Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun k _ => ?_
            refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
            calc ∑ q ∈ Finset.range (ps k + 1), |chebToQHCoeff hl (ps k) q * Real.exp (-θ * (q : ℝ)) * orthoQHermite lam q (xs k)|
                ≤ ∑ _q ∈ Finset.range (ps k + 1), (qHermiteConst lam * ((ps k : ℝ) + 1)) := by
                  refine Finset.sum_le_sum fun q hq => ?_
                  have hqle : ((q : ℝ) + 1) ≤ (ps k : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right (Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)) 1
                  have hexp : Real.exp (-θ * (q : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) q])
                  rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
                  calc _ ≤ 1 * 1 * (qHermiteConst lam * ((q : ℝ) + 1)) :=
                        mul_le_mul (mul_le_mul (chebToQHCoeff_abs_le_one hl (ps k) q) hexp (Real.exp_pos _).le zero_le_one)
                          (orthoQHermite_abs_le hl q (hxs k)) (abs_nonneg _) (by norm_num)
                    _ ≤ qHermiteConst lam * ((ps k : ℝ) + 1) := by rw [one_mul, one_mul]; gcongr
              _ = ((ps k + 1 : ℕ) : ℝ) * (qHermiteConst lam * ((ps k : ℝ) + 1)) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
              _ = qHermiteConst lam * ((ps k : ℝ) + 1) ^ 2 := by push_cast; ring
        _ = (qHermiteConst lam) ^ 6 * ∏ k : Fin 6, ((ps k : ℝ) + 1) ^ 2 := by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
    calc |cB6.coeff ps| * _ ≤ |cB6.coeff ps| * ((qHermiteConst lam) ^ 6 * ∏ k, ((ps k : ℝ) + 1) ^ 2) :=
          mul_le_mul_of_nonneg_left hprod (abs_nonneg _)
      _ = _ := by ring
  have hterm_bd : ∀ t, ∀ᵐ xs : Fin 6 → ℝ ∂μ6, ‖term t xs‖ ≤ B_term t := by
    intro t
    refine hI_ae.mono fun xs hxs => ?_
    dsimp only [term, B_term]; rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
    have hG1 : |phiG1 t.1 xs| ≤ |cG4.coeff t.1| := by
      dsimp only [phiG1]; rw [abs_mul, Finset.abs_prod]
      exact mul_le_of_le_one_right (abs_nonneg _) (Finset.prod_le_one (fun _ _ => abs_nonneg _) fun i _ =>
        abs_eval_T_real_le_one _ (by rw [abs_div, abs_of_pos ha, div_le_one ha, abs_le]; exact hxs _))
    have hG2 : |phiG2 t.2.1 xs| ≤ |cG4.coeff t.2.1| := by
      dsimp only [phiG2]; rw [abs_mul, Finset.abs_prod]
      exact mul_le_of_le_one_right (abs_nonneg _) (Finset.prod_le_one (fun _ _ => abs_nonneg _) fun i _ =>
        abs_eval_T_real_le_one _ (by rw [abs_div, abs_of_pos ha, div_le_one ha, abs_le]; exact hxs _))
    have hE1 : |orthoBasis4 lam m.val ![xs 0, xs 1, xs 2, xs 3]| ≤ (qHermiteConst lam) ^ 4 * ∏ i : Fin 4, ((m.val i : ℝ) + 1) := by
      unfold orthoBasis4; rw [Finset.abs_prod]
      calc ∏ i : Fin 4, |orthoQHermite lam (m.val i) (![xs 0, xs 1, xs 2, xs 3] i)|
          ≤ ∏ i : Fin 4, (qHermiteConst lam * ((m.val i : ℝ) + 1)) :=
            Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun i _ =>
              orthoQHermite_abs_le hl (m.val i) (by fin_cases i <;> exact hxs _)
        _ = (qHermiteConst lam) ^ 4 * ∏ i : Fin 4, ((m.val i : ℝ) + 1) := by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
    have hE2 : |orthoBasis4 lam n.val ![xs 0, xs 4, xs 5, xs 3]| ≤ (qHermiteConst lam) ^ 4 * ∏ j : Fin 4, ((n.val j : ℝ) + 1) := by
      unfold orthoBasis4; rw [Finset.abs_prod]
      calc ∏ j : Fin 4, |orthoQHermite lam (n.val j) (![xs 0, xs 4, xs 5, xs 3] j)|
          ≤ ∏ j : Fin 4, (qHermiteConst lam * ((n.val j : ℝ) + 1)) :=
            Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun j _ =>
              orthoQHermite_abs_le hl (n.val j) (by fin_cases j <;> exact hxs _)
        _ = (qHermiteConst lam) ^ 4 * ∏ j : Fin 4, ((n.val j : ℝ) + 1) := by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
    have hE12 : |orthoBasis4 lam m.val ![xs 0, xs 1, xs 2, xs 3] * orthoBasis4 lam n.val ![xs 0, xs 4, xs 5, xs 3]| ≤ M_mn := by
      rw [abs_mul]
      calc _ ≤ ((qHermiteConst lam) ^ 4 * ∏ i, ((m.val i : ℝ) + 1)) * ((qHermiteConst lam) ^ 4 * ∏ j, ((n.val j : ℝ) + 1)) :=
            mul_le_mul hE1 hE2 (abs_nonneg _) (by positivity)
        _ = M_mn := by dsimp only [M_mn]; ring
    exact mul_le_mul (mul_le_mul (mul_le_mul hG1 hG2 (abs_nonneg _) (abs_nonneg _)) (hphiK_bd t.2.2 xs hxs) (abs_nonneg _) (by positivity))
      hE12 (abs_nonneg _) (by positivity)
  have hterm_int : ∀ t, Integrable (term t) μ6 := fun t => Integrable.of_bound (hterm_meas t) (B_term t) (hterm_bd t)
  have hae_eq : (fun xs : Fin 6 → ℝ =>
        fullDressedBasis4 lam m.val (xs 0) (xs 1) (xs 2) (xs 3) *
        fullDressedBasis4 lam n.val (xs 0) (xs 4) (xs 5) (xs 3) *
        markovKernelPow hl θ (nativeB6Fun hl) xs) =ᵐ[μ6]
      fun xs => ∑' t : (Fin 4 → ℕ) × (Fin 4 → ℕ) × (Fin 6 → ℕ), term t xs := by
    refine hI_ae.mono fun xs hxs => ?_
    have h1 : nativeGKernel lam (xs 0) (xs 1) * nativeGKernel lam (xs 1) (xs 2) *
        nativeGKernel lam (xs 2) (xs 3) * nativeGKernel lam (xs 3) (xs 0) = ∑' l, phiG1 l xs := by
      have hvec : ![xs 0, xs 1, xs 2, xs 3] = fun i : Fin 4 => xs (![0, 1, 2, 3] i) := by funext i; fin_cases i <;> rfl
      have := cG4.eq_eval ![xs 0, xs 1, xs 2, xs 3] (fun i => by fin_cases i <;> exact hxs _)
      simpa only [phiG1, hvec] using this
    have h2 : nativeGKernel lam (xs 0) (xs 4) * nativeGKernel lam (xs 4) (xs 5) *
        nativeGKernel lam (xs 5) (xs 3) * nativeGKernel lam (xs 3) (xs 0) = ∑' l', phiG2 l' xs := by
      have hvec : ![xs 0, xs 4, xs 5, xs 3] = fun i : Fin 4 => xs (![0, 4, 5, 3] i) := by funext i; fin_cases i <;> rfl
      have := cG4.eq_eval ![xs 0, xs 4, xs 5, xs 3] (fun i => by fin_cases i <;> exact hxs _)
      simpa only [phiG2, hvec] using this
    have h3 : markovKernelPow hl θ (nativeB6Fun hl) xs = ∑' ps, phiK ps xs :=
      markovKernelPow_eq_tsum_cheb hl cB6 hθ hxs
    have hs1 : Summable (fun l => ‖phiG1 l xs‖) :=
      hsumG0.of_nonneg_of_le (fun _ => norm_nonneg _) fun l => by
        rw [Real.norm_eq_abs]; dsimp only [phiG1]; rw [abs_mul, Finset.abs_prod]
        exact mul_le_of_le_one_right (abs_nonneg _) (Finset.prod_le_one (fun _ _ => abs_nonneg _) fun i _ =>
          abs_eval_T_real_le_one _ (by rw [abs_div, abs_of_pos ha, div_le_one ha, abs_le]; exact hxs _))
    have hs2 : Summable (fun l' => ‖phiG2 l' xs‖) :=
      hsumG0.of_nonneg_of_le (fun _ => norm_nonneg _) fun l' => by
        rw [Real.norm_eq_abs]; dsimp only [phiG2]; rw [abs_mul, Finset.abs_prod]
        exact mul_le_of_le_one_right (abs_nonneg _) (Finset.prod_le_one (fun _ _ => abs_nonneg _) fun i _ =>
          abs_eval_T_real_le_one _ (by rw [abs_div, abs_of_pos ha, div_le_one ha, abs_le]; exact hxs _))
    have hs3 : Summable (fun ps => ‖phiK ps xs‖) :=
      (hsumK2.mul_left ((qHermiteConst lam) ^ 6)).of_nonneg_of_le (fun _ => norm_nonneg _) fun ps => by
        rw [Real.norm_eq_abs]; exact hphiK_bd ps xs hxs
    have hs23 : Summable (fun q : (Fin 4 → ℕ) × (Fin 6 → ℕ) => ‖phiG2 q.1 xs * phiK q.2 xs‖) :=
      (hs2.mul_of_nonneg hs3 (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)).congr fun _ => (norm_mul _ _).symm
    dsimp only; unfold fullDressedBasis4
    rw [h1, h2, h3]
    calc ((∑' l, phiG1 l xs) * orthoBasis4 lam m.val ![xs 0, xs 1, xs 2, xs 3]) *
          ((∑' l', phiG2 l' xs) * orthoBasis4 lam n.val ![xs 0, xs 4, xs 5, xs 3]) * (∑' ps, phiK ps xs)
        = ((∑' l, phiG1 l xs) * ((∑' l', phiG2 l' xs) * (∑' ps, phiK ps xs))) *
            (orthoBasis4 lam m.val ![xs 0, xs 1, xs 2, xs 3] * orthoBasis4 lam n.val ![xs 0, xs 4, xs 5, xs 3]) := by ring
      _ = ((∑' l, phiG1 l xs) * (∑' q : (Fin 4 → ℕ) × (Fin 6 → ℕ), phiG2 q.1 xs * phiK q.2 xs)) * _ := by
            rw [tsum_mul_tsum_of_summable_norm hs2 hs3]
      _ = (∑' t : (Fin 4 → ℕ) × (Fin 4 → ℕ) × (Fin 6 → ℕ), phiG1 t.1 xs * (phiG2 t.2.1 xs * phiK t.2.2 xs)) * _ := by
            rw [tsum_mul_tsum_of_summable_norm hs1 hs23]
      _ = ∑' t, term t xs := by
            rw [← tsum_mul_right]; exact tsum_congr fun t => by dsimp only [term]; ring
  rw [integral_congr_ae hae_eq, MeasureTheory.integral_tsum hterm_meas (by
    refine ne_of_lt (lt_of_le_of_lt (ENNReal.tsum_le_tsum (g := fun t => ENNReal.ofReal (B_term t)) fun t => ?_) ?_)
    · rw [← ofReal_integral_norm_eq_lintegral_enorm (hterm_int t)]
      exact ENNReal.ofReal_le_ofReal (by
        calc ∫ xs, ‖term t xs‖ ∂μ6 ≤ ∫ _xs, B_term t ∂μ6 := integral_mono_ae (hterm_int t).norm (integrable_const _) (hterm_bd t)
          _ = B_term t := by simp [MeasureTheory.integral_const, probReal_univ])
    · rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by dsimp only [B_term]; positivity) hB_sum]
      exact ENNReal.ofReal_lt_top), ← tsum_mul_left]
  refine tsum_congr fun ⟨l, l', ps⟩ => ?_
  -- Expand `term (l, l', ps) xs` into `box4 l × box4 l' × box6 ps` and integrate coordinatewise!
  let piece (r r' : Fin 4 → ℕ) (qs : Fin 6 → ℕ) (xs : Fin 6 → ℝ) : ℝ :=
    (∏ i : Fin 4, chebToQHCoeff hl (l i) (r i)) *
    (∏ j : Fin 4, chebToQHCoeff hl (l' j) (r' j)) *
    (∏ k : Fin 6, chebToQHCoeff hl (ps k) (qs k)) *
    ((orthoQHermite lam (r 0) (xs 0) * orthoQHermite lam (r' 0) (xs 0) * orthoQHermite lam (m.val 0) (xs 0) *
        orthoQHermite lam (n.val 0) (xs 0) * (Real.exp (-θ * (qs 0 : ℝ)) * orthoQHermite lam (qs 0) (xs 0))) *
     (orthoQHermite lam (r 1) (xs 1) * orthoQHermite lam (m.val 1) (xs 1) * (Real.exp (-θ * (qs 1 : ℝ)) * orthoQHermite lam (qs 1) (xs 1))) *
     (orthoQHermite lam (r 2) (xs 2) * orthoQHermite lam (m.val 2) (xs 2) * (Real.exp (-θ * (qs 2 : ℝ)) * orthoQHermite lam (qs 2) (xs 2))) *
     (orthoQHermite lam (r 3) (xs 3) * orthoQHermite lam (r' 3) (xs 3) * orthoQHermite lam (m.val 3) (xs 3) *
        orthoQHermite lam (n.val 3) (xs 3) * (Real.exp (-θ * (qs 3 : ℝ)) * orthoQHermite lam (qs 3) (xs 3))) *
     (orthoQHermite lam (r' 1) (xs 4) * orthoQHermite lam (n.val 1) (xs 4) * (Real.exp (-θ * (qs 4 : ℝ)) * orthoQHermite lam (qs 4) (xs 4))) *
     (orthoQHermite lam (r' 2) (xs 5) * orthoQHermite lam (n.val 2) (xs 5) * (Real.exp (-θ * (qs 5 : ℝ)) * orthoQHermite lam (qs 5) (xs 5))))
  have hae_exp : term (l, l', ps) =ᵐ[μ6]
      fun xs => cG4.coeff l * cG4.coeff l' * cB6.coeff ps *
        ∑ r ∈ box4 l, ∑ r' ∈ box4 l', ∑ qs ∈ box6 ps, piece r r' qs xs := by
    refine hI_ae.mono fun xs hxs => ?_
    have hT1 : (∏ i : Fin 4, (T ℝ (l i : ℤ)).eval (xs (![0, 1, 2, 3] i) / bohrRawRadius lam)) =
        ∑ r ∈ box4 l, (∏ i : Fin 4, chebToQHCoeff hl (l i) (r i)) *
          ∏ i : Fin 4, orthoQHermite lam (r i) (xs (![0, 1, 2, 3] i)) := by
      have h1 : ∀ i : Fin 4, (T ℝ (l i : ℤ)).eval (xs (![0, 1, 2, 3] i) / bohrRawRadius lam) =
          ∑ r ∈ Finset.range (l i + 1), chebToQHCoeff hl (l i) r * orthoQHermite lam r (xs (![0, 1, 2, 3] i)) :=
        fun i => chebT_eq_sum_orthoQHermite hl (l i) (hxs _)
      simp_rw [h1, Finset.prod_univ_sum]; dsimp only [box4]
      exact Finset.sum_congr rfl fun r _ => Finset.prod_mul_distrib
    have hT2 : (∏ i : Fin 4, (T ℝ (l' i : ℤ)).eval (xs (![0, 4, 5, 3] i) / bohrRawRadius lam)) =
        ∑ r' ∈ box4 l', (∏ i : Fin 4, chebToQHCoeff hl (l' i) (r' i)) *
          ∏ i : Fin 4, orthoQHermite lam (r' i) (xs (![0, 4, 5, 3] i)) := by
      have h1 : ∀ i : Fin 4, (T ℝ (l' i : ℤ)).eval (xs (![0, 4, 5, 3] i) / bohrRawRadius lam) =
          ∑ r' ∈ Finset.range (l' i + 1), chebToQHCoeff hl (l' i) r' * orthoQHermite lam r' (xs (![0, 4, 5, 3] i)) :=
        fun i => chebT_eq_sum_orthoQHermite hl (l' i) (hxs _)
      simp_rw [h1, Finset.prod_univ_sum]; dsimp only [box4]
      exact Finset.sum_congr rfl fun r' _ => Finset.prod_mul_distrib
    have hTK : (∏ k : Fin 6, ∑ q ∈ Finset.range (ps k + 1),
          chebToQHCoeff hl (ps k) q * Real.exp (-θ * (q : ℝ)) * orthoQHermite lam q (xs k)) =
        ∑ qs ∈ box6 ps, (∏ k : Fin 6, chebToQHCoeff hl (ps k) (qs k)) *
          ∏ k : Fin 6, (Real.exp (-θ * (qs k : ℝ)) * orthoQHermite lam (qs k) (xs k)) := by
      rw [Finset.prod_univ_sum]; dsimp only [box6]
      refine Finset.sum_congr rfl fun qs _ => ?_
      rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun k _ => mul_assoc _ _ _
    dsimp only [term, phiG1, phiG2, phiK]
    rw [hT1, hT2, hTK]
    have hexp6 : ∀ (s₁ s₂ : Finset (Fin 4 → ℕ)) (s₃ : Finset (Fin 6 → ℕ))
        (a : (Fin 4 → ℕ) → ℝ) (b : (Fin 4 → ℕ) → ℝ) (c : (Fin 6 → ℕ) → ℝ) (w : ℝ),
        (((∑ x ∈ s₁, a x) * ∑ y ∈ s₂, b y) * ∑ z ∈ s₃, c z) * w =
        ∑ x ∈ s₁, ∑ y ∈ s₂, ∑ z ∈ s₃, a x * b y * c z * w := by
      intro s₁ s₂ s₃ a b c w
      rw [Finset.sum_mul (s := s₁), Finset.sum_mul (s := s₁), Finset.sum_mul (s := s₁)]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum (s := s₂), Finset.sum_mul (s := s₂), Finset.sum_mul (s := s₂)]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.mul_sum (s := s₃), Finset.sum_mul (s := s₃)]
    have hpull : ∀ (c1 c2 c3 s1 s2 s3 w : ℝ),
        (c1 * s1) * (c2 * s2) * (c3 * s3) * w = (c1 * c2 * c3) * (((s1 * s2) * s3) * w) := by intros; ring
    rw [hpull]
    congr 1
    rw [hexp6 (box4 l) (box4 l') (box6 ps)]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun r' _ => Finset.sum_congr rfl fun qs _ => ?_
    dsimp only [piece]; unfold orthoBasis4
    simp only [Fin.prod_univ_four, Fin.prod_univ_six, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    ring
  have hpiece_int : ∀ r r' qs, Integrable (piece r r' qs) μ6 := fun r r' qs => by
    refine qLaw_pi_integrable_of_continuousOn hl (Continuous.continuousOn ?_)
    have hq : ∀ (k : ℕ) (i : Fin 6), Continuous (fun xs : Fin 6 → ℝ => orthoQHermite lam k (xs i)) :=
      fun k i => (orthoQHermite_continuous lam k).comp (continuous_apply i)
    have h0 : Continuous (fun xs : Fin 6 → ℝ =>
        orthoQHermite lam (r 0) (xs 0) * orthoQHermite lam (r' 0) (xs 0) * orthoQHermite lam (m.val 0) (xs 0) *
        orthoQHermite lam (n.val 0) (xs 0) * (Real.exp (-θ * (qs 0 : ℝ)) * orthoQHermite lam (qs 0) (xs 0))) :=
      ((((hq (r 0) 0).mul (hq (r' 0) 0)).mul (hq (m.val 0) 0)).mul (hq (n.val 0) 0)).mul (continuous_const.mul (hq (qs 0) 0))
    have h1 : Continuous (fun xs : Fin 6 → ℝ =>
        orthoQHermite lam (r 1) (xs 1) * orthoQHermite lam (m.val 1) (xs 1) * (Real.exp (-θ * (qs 1 : ℝ)) * orthoQHermite lam (qs 1) (xs 1))) :=
      ((hq (r 1) 1).mul (hq (m.val 1) 1)).mul (continuous_const.mul (hq (qs 1) 1))
    have h2 : Continuous (fun xs : Fin 6 → ℝ =>
        orthoQHermite lam (r 2) (xs 2) * orthoQHermite lam (m.val 2) (xs 2) * (Real.exp (-θ * (qs 2 : ℝ)) * orthoQHermite lam (qs 2) (xs 2))) :=
      ((hq (r 2) 2).mul (hq (m.val 2) 2)).mul (continuous_const.mul (hq (qs 2) 2))
    have h3 : Continuous (fun xs : Fin 6 → ℝ =>
        orthoQHermite lam (r 3) (xs 3) * orthoQHermite lam (r' 3) (xs 3) * orthoQHermite lam (m.val 3) (xs 3) *
        orthoQHermite lam (n.val 3) (xs 3) * (Real.exp (-θ * (qs 3 : ℝ)) * orthoQHermite lam (qs 3) (xs 3))) :=
      ((((hq (r 3) 3).mul (hq (r' 3) 3)).mul (hq (m.val 3) 3)).mul (hq (n.val 3) 3)).mul (continuous_const.mul (hq (qs 3) 3))
    have h4 : Continuous (fun xs : Fin 6 → ℝ =>
        orthoQHermite lam (r' 1) (xs 4) * orthoQHermite lam (n.val 1) (xs 4) * (Real.exp (-θ * (qs 4 : ℝ)) * orthoQHermite lam (qs 4) (xs 4))) :=
      ((hq (r' 1) 4).mul (hq (n.val 1) 4)).mul (continuous_const.mul (hq (qs 4) 4))
    have h5 : Continuous (fun xs : Fin 6 → ℝ =>
        orthoQHermite lam (r' 2) (xs 5) * orthoQHermite lam (n.val 2) (xs 5) * (Real.exp (-θ * (qs 5 : ℝ)) * orthoQHermite lam (qs 5) (xs 5))) :=
      ((hq (r' 2) 5).mul (hq (n.val 2) 5)).mul (continuous_const.mul (hq (qs 5) 5))
    exact continuous_const.mul (((((h0.mul h1).mul h2).mul h3).mul h4).mul h5)
  rw [integral_congr_ae hae_exp, integral_const_mul,
    integral_finset_sum _ fun r _ => integrable_finset_sum _ fun r' _ => integrable_finset_sum _ fun qs _ => hpiece_int r r' qs]
  rw [← mul_assoc, ← mul_assoc, ← mul_assoc]
  congr 1; refine Finset.sum_congr rfl fun r _ => ?_
  rw [integral_finset_sum _ fun r' _ => integrable_finset_sum _ fun qs _ => hpiece_int r r' qs]
  refine Finset.sum_congr rfl fun r' _ => ?_
  rw [integral_finset_sum _ fun qs _ => hpiece_int r r' qs]
  refine Finset.sum_congr rfl fun qs _ => ?_
  let f6 (k : Fin 6) (x : ℝ) : ℝ :=
    match k with
    | 0 => orthoQHermite lam (r 0) x * orthoQHermite lam (r' 0) x * orthoQHermite lam (m.val 0) x *
             orthoQHermite lam (n.val 0) x * (Real.exp (-θ * (qs 0 : ℝ)) * orthoQHermite lam (qs 0) x)
    | 1 => orthoQHermite lam (r 1) x * orthoQHermite lam (m.val 1) x * (Real.exp (-θ * (qs 1 : ℝ)) * orthoQHermite lam (qs 1) x)
    | 2 => orthoQHermite lam (r 2) x * orthoQHermite lam (m.val 2) x * (Real.exp (-θ * (qs 2 : ℝ)) * orthoQHermite lam (qs 2) x)
    | 3 => orthoQHermite lam (r 3) x * orthoQHermite lam (r' 3) x * orthoQHermite lam (m.val 3) x *
             orthoQHermite lam (n.val 3) x * (Real.exp (-θ * (qs 3 : ℝ)) * orthoQHermite lam (qs 3) x)
    | 4 => orthoQHermite lam (r' 1) x * orthoQHermite lam (n.val 1) x * (Real.exp (-θ * (qs 4 : ℝ)) * orthoQHermite lam (qs 4) x)
    | 5 => orthoQHermite lam (r' 2) x * orthoQHermite lam (n.val 2) x * (Real.exp (-θ * (qs 5 : ℝ)) * orthoQHermite lam (qs 5) x)
  have hpiece_eq : piece r r' qs = fun xs =>
      ((∏ i : Fin 4, chebToQHCoeff hl (l i) (r i)) *
       (∏ j : Fin 4, chebToQHCoeff hl (l' j) (r' j)) *
       (∏ k : Fin 6, chebToQHCoeff hl (ps k) (qs k))) * ∏ k : Fin 6, f6 k (xs k) := by
    funext xs; dsimp only [piece]; congr 1; rw [Fin.prod_univ_six]
  rw [hpiece_eq, integral_const_mul, MeasureTheory.integral_fintype_prod_eq_prod (f := f6)]
  congr 1
  have hpair : ∀ (a1 a2 m1 n1 q1 : ℕ),
      (∫ x, orthoQHermite lam a1 x * orthoQHermite lam a2 x * orthoQHermite lam m1 x *
        orthoQHermite lam n1 x * (Real.exp (-θ * (q1 : ℝ)) * orthoQHermite lam q1 x) ∂μ) =
      ∑ p ∈ Finset.range (a1 + a2 + 1), tripleQH hl a1 a2 p * nativePairKernel hl θ p q1 m1 n1 := by
    intro a1 a2 m1 n1 q1
    have hae1 : (fun x => orthoQHermite lam a1 x * orthoQHermite lam a2 x * orthoQHermite lam m1 x *
          orthoQHermite lam n1 x * (Real.exp (-θ * (q1 : ℝ)) * orthoQHermite lam q1 x)) =ᵐ[μ]
        fun x => ∑ p ∈ Finset.range (a1 + a2 + 1), tripleQH hl a1 a2 p *
          (Real.exp (-θ * (q1 : ℝ)) * (orthoQHermite lam p x * orthoQHermite lam q1 x *
            orthoQHermite lam m1 x * orthoQHermite lam n1 x)) :=
      (qLaw_ae_mem_Icc hl).mono fun x hx => by
        dsimp only
        rw [orthoQHermite_mul_eq_sum hl a1 a2 hx, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
        exact Finset.sum_congr rfl fun p _ => by ring
    have hpi : ∀ p ∈ Finset.range (a1 + a2 + 1),
        Integrable (fun x => tripleQH hl a1 a2 p *
          (Real.exp (-θ * (q1 : ℝ)) * (orthoQHermite lam p x * orthoQHermite lam q1 x *
            orthoQHermite lam m1 x * orthoQHermite lam n1 x))) μ := fun p _ =>
      qLaw_integrable_of_continuousOn hl (Continuous.continuousOn
        (continuous_const.mul (continuous_const.mul ((((orthoQHermite_continuous lam p).mul
          (orthoQHermite_continuous lam q1)).mul (orthoQHermite_continuous lam m1)).mul
          (orthoQHermite_continuous lam n1)))))
    rw [integral_congr_ae hae1, integral_finset_sum _ hpi]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [integral_const_mul, integral_const_mul, ← quadQH_eq_integral hl p q1 m1 n1]; rfl
  have hsingle : ∀ (a1 m1 q1 : ℕ),
      (∫ x, orthoQHermite lam a1 x * orthoQHermite lam m1 x * (Real.exp (-θ * (q1 : ℝ)) * orthoQHermite lam q1 x) ∂μ) =
      native1DCoeff hl θ a1 m1 q1 := by
    intro a1 m1 q1
    have : (fun x => orthoQHermite lam a1 x * orthoQHermite lam m1 x * (Real.exp (-θ * (q1 : ℝ)) * orthoQHermite lam q1 x)) =
        fun x => Real.exp (-θ * (q1 : ℝ)) * (orthoQHermite lam a1 x * orthoQHermite lam m1 x * orthoQHermite lam q1 x) :=
      funext fun x => by ring
    rw [this, integral_const_mul]; rfl
  rw [Fin.prod_univ_six, Fin.prod_univ_four]
  simp only [f6, nativeB6Factor, hpair, hsingle]; ring

private theorem b6_hpair_sum {lam : ℝ} (hl : 0 < lam) (s h : ℕ)
    (a1 a2 l1 l2 : ℕ) (K : ℕ → ℕ → ℕ → ℂ) (C_K : ℝ)
    (hCK : 0 ≤ C_K) (hl1 : ((a1 : ℝ) + 1) ≤ (l1 : ℝ) + 1) (hl2 : ((a2 : ℝ) + 1) ≤ (l2 : ℝ) + 1)
    (hK : ∀ p, (∀ j : Fin (h + 1), ∑ q : Fin (h + 1), (((j.val : ℝ) + 1) ^ s / ((q.val : ℝ) + 1) ^ s) * ‖K p j.val q.val‖ ≤
        C_K * ((p : ℝ) + 1) ^ (s + 4)) ∧
      (∀ q : Fin (h + 1), ∑ j : Fin (h + 1), (((j.val : ℝ) + 1) ^ s / ((q.val : ℝ) + 1) ^ s) * ‖K p j.val q.val‖ ≤
        C_K * ((p : ℝ) + 1) ^ (s + 4))) :
    let S (j q : ℕ) : ℂ := ∑ p ∈ Finset.range (a1 + a2 + 1), (tripleQH hl a1 a2 p : ℂ) * K p j q
    (∀ j : Fin (h + 1), ∑ q : Fin (h + 1), (((j.val : ℝ) + 1) ^ s / ((q.val : ℝ) + 1) ^ s) * ‖S j.val q.val‖ ≤
      C_K * qHermiteConst lam * ((l1 : ℝ) + 1) ^ (s + 6) * ((l2 : ℝ) + 1) ^ (s + 5)) ∧
    (∀ q : Fin (h + 1), ∑ j : Fin (h + 1), (((j.val : ℝ) + 1) ^ s / ((q.val : ℝ) + 1) ^ s) * ‖S j.val q.val‖ ≤
      C_K * qHermiteConst lam * ((l1 : ℝ) + 1) ^ (s + 6) * ((l2 : ℝ) + 1) ^ (s + 5)) := by
  intro S
  have hBq : 0 < qHermiteConst lam := qHermiteConst_pos hl
  have hp_le : ∀ p ∈ Finset.range (a1 + a2 + 1), ((p : ℝ) + 1) ≤ ((l1 : ℝ) + 1) * ((l2 : ℝ) + 1) := by
    intro p hp
    have h1 : (p : ℝ) ≤ (a1 : ℝ) + (a2 : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
    nlinarith [Nat.cast_nonneg (α := ℝ) a1, Nat.cast_nonneg (α := ℝ) a2]
  have hcard_le : ((a1 + a2 + 1 : ℕ) : ℝ) ≤ ((l1 : ℝ) + 1) * ((l2 : ℝ) + 1) := by
    push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) a1, Nat.cast_nonneg (α := ℝ) a2]
  have hfinal_eq : (((l1 : ℝ) + 1) * ((l2 : ℝ) + 1)) *
        (qHermiteConst lam * ((l1 : ℝ) + 1) * (C_K * (((l1 : ℝ) + 1) * ((l2 : ℝ) + 1)) ^ (s + 4))) =
      C_K * qHermiteConst lam * ((l1 : ℝ) + 1) ^ (s + 6) * ((l2 : ℝ) + 1) ^ (s + 5) := by
    rw [mul_pow, show s + 6 = (s + 4) + 2 by omega, show s + 5 = (s + 4) + 1 by omega, pow_add, pow_succ]
    generalize ((l1 : ℝ) + 1) = L1; generalize ((l2 : ℝ) + 1) = L2; ring
  constructor
  · intro j
    have h1 : (∑ q : Fin (h + 1), (((j.val : ℝ) + 1) ^ s / ((q.val : ℝ) + 1) ^ s) * ‖S j.val q.val‖) ≤
        ∑ p ∈ Finset.range (a1 + a2 + 1), |tripleQH hl a1 a2 p| *
          ∑ q : Fin (h + 1), (((j.val : ℝ) + 1) ^ s / ((q.val : ℝ) + 1) ^ s) * ‖K p j.val q.val‖ := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]; refine Finset.sum_le_sum fun q _ => ?_
      refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans_eq ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ => by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]; ring
    have h2 : (∑ p ∈ Finset.range (a1 + a2 + 1), |tripleQH hl a1 a2 p| *
          ∑ q : Fin (h + 1), (((j.val : ℝ) + 1) ^ s / ((q.val : ℝ) + 1) ^ s) * ‖K p j.val q.val‖) ≤
        ∑ _p ∈ Finset.range (a1 + a2 + 1),
          (qHermiteConst lam * ((l1 : ℝ) + 1) * (C_K * (((l1 : ℝ) + 1) * ((l2 : ℝ) + 1)) ^ (s + 4))) := by
      refine Finset.sum_le_sum fun p hp => ?_
      have htr : |tripleQH hl a1 a2 p| ≤ qHermiteConst lam * ((l1 : ℝ) + 1) :=
        (tripleQH_abs_le hl a1 a2 p).trans (mul_le_mul_of_nonneg_left hl1 hBq.le)
      have hk := ((hK p).1 j).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (hp_le p hp) (s + 4)) hCK)
      exact mul_le_mul htr hk (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
    exact (h1.trans h2).trans (((by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] :
        (∑ _p ∈ Finset.range (a1 + a2 + 1),
          (qHermiteConst lam * ((l1 : ℝ) + 1) * (C_K * (((l1 : ℝ) + 1) * ((l2 : ℝ) + 1)) ^ (s + 4)))) =
        ((a1 + a2 + 1 : ℕ) : ℝ) * _).le).trans ((mul_le_mul_of_nonneg_right hcard_le (by positivity)).trans_eq hfinal_eq))
  · intro q
    have h1 : (∑ j : Fin (h + 1), (((j.val : ℝ) + 1) ^ s / ((q.val : ℝ) + 1) ^ s) * ‖S j.val q.val‖) ≤
        ∑ p ∈ Finset.range (a1 + a2 + 1), |tripleQH hl a1 a2 p| *
          ∑ j : Fin (h + 1), (((j.val : ℝ) + 1) ^ s / ((q.val : ℝ) + 1) ^ s) * ‖K p j.val q.val‖ := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]; refine Finset.sum_le_sum fun j _ => ?_
      refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans_eq ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ => by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]; ring
    have h2 : (∑ p ∈ Finset.range (a1 + a2 + 1), |tripleQH hl a1 a2 p| *
          ∑ j : Fin (h + 1), (((j.val : ℝ) + 1) ^ s / ((q.val : ℝ) + 1) ^ s) * ‖K p j.val q.val‖) ≤
        ∑ _p ∈ Finset.range (a1 + a2 + 1),
          (qHermiteConst lam * ((l1 : ℝ) + 1) * (C_K * (((l1 : ℝ) + 1) * ((l2 : ℝ) + 1)) ^ (s + 4))) := by
      refine Finset.sum_le_sum fun p hp => ?_
      have htr : |tripleQH hl a1 a2 p| ≤ qHermiteConst lam * ((l1 : ℝ) + 1) :=
        (tripleQH_abs_le hl a1 a2 p).trans (mul_le_mul_of_nonneg_left hl1 hBq.le)
      have hk := ((hK p).2 q).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (hp_le p hp) (s + 4)) hCK)
      exact mul_le_mul htr hk (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
    exact (h1.trans h2).trans (((by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] :
        (∑ _p ∈ Finset.range (a1 + a2 + 1),
          (qHermiteConst lam * ((l1 : ℝ) + 1) * (C_K * (((l1 : ℝ) + 1) * ((l2 : ℝ) + 1)) ^ (s + 4)))) =
        ((a1 + a2 + 1 : ℕ) : ℝ) * _).le).trans ((mul_le_mul_of_nonneg_right hcard_le (by positivity)).trans_eq hfinal_eq))

private theorem b6_hrk1_pair {lam : ℝ} (hl : 0 < lam) (s h : ℕ) {J₀ : ℕ} (hJ₀ : 0 < J₀)
    {τ b Cc1s Cc10 C2s C20 : ℝ} (hτ : 1 ≤ τ) (hb : 0 < b) (hθ1 : τ * b ≤ 1)
    (hCc1s_pos : 0 < Cc1s) (hCc10_pos : 0 < Cc10) (hC2s_pos : 0 < C2s) (hC20_pos : 0 < C20)
    (hpmCell_s : ∀ (r q : ℕ), (∑ j ∈ Finset.range (h + 1), ((j : ℝ) + 1) ^ s *
        |∑ α : Fin J₀, pmCellCoeff hl hJ₀ τ b α r j * cellProbAvg hl hJ₀ α (orthoQHermite lam q)|) ≤
      Cc1s * ((r : ℝ) + 1) ^ (s + 2) * ((q : ℝ) + 1) * (τ * b) ^ (-(s + 2 : ℤ)))
    (hpmCell_0 : ∀ (r q : ℕ), (∑ j ∈ Finset.range (h + 1), ((j : ℝ) + 1) ^ 0 *
        |∑ α : Fin J₀, pmCellCoeff hl hJ₀ τ b α r j * cellProbAvg hl hJ₀ α (orthoQHermite lam q)|) ≤
      Cc10 * ((r : ℝ) + 1) ^ (0 + 2) * ((q : ℝ) + 1) * (τ * b) ^ (-((0 : ℕ) + 2 : ℤ)))
    (hpmCellSub_s : ∀ (r q : ℕ), (∑ j ∈ Finset.range (h + 1), ((j : ℝ) + 1) ^ s *
        |(∑ α : Fin J₀, pmCellCoeff hl hJ₀ τ b α r j * cellProbAvg hl hJ₀ α (orthoQHermite lam q)) -
          native1DCoeff hl (τ * b) r j q|) ≤
      C2s * ((r : ℝ) + 1) ^ (s + 2) * ((q : ℝ) + 1) ^ 3 * (τ * b) ^ (-(s + 4 : ℤ)) * (coarseMeshDiam hl hJ₀ ^ 2 + τ⁻¹))
    (hpmCellSub_0 : ∀ (r q : ℕ), (∑ j ∈ Finset.range (h + 1), ((j : ℝ) + 1) ^ 0 *
        |(∑ α : Fin J₀, pmCellCoeff hl hJ₀ τ b α r j * cellProbAvg hl hJ₀ α (orthoQHermite lam q)) -
          native1DCoeff hl (τ * b) r j q|) ≤
      C20 * ((r : ℝ) + 1) ^ (0 + 2) * ((q : ℝ) + 1) ^ 3 * (τ * b) ^ (-((0 : ℕ) + 4 : ℤ)) * (coarseMeshDiam hl hJ₀ ^ 2 + τ⁻¹))
    (r1 r2 l1 l2 q1 q2 p1 p2 : ℕ)
    (hr1 : ((r1 : ℝ) + 1) ≤ (l1 : ℝ) + 1) (hr2 : ((r2 : ℝ) + 1) ≤ (l2 : ℝ) + 1)
    (hq1 : ((q1 : ℝ) + 1) ≤ (p1 : ℝ) + 1) (hq2 : ((q2 : ℝ) + 1) ≤ (p2 : ℝ) + 1) :
    let θ := τ * b
    let M_rk1 := (Cc1s + 2 * qHermiteConst lam) * (Cc10 + 2 * qHermiteConst lam)
    let D_rk1 := C2s * (Cc10 + 2 * qHermiteConst lam) + (Cc1s + 2 * qHermiteConst lam) * C20
    let uA (j : ℕ) : ℝ := ∑ α : Fin J₀, pmCellCoeff hl hJ₀ τ b α r1 j * cellProbAvg hl hJ₀ α (orthoQHermite lam q1)
    let vA (q : ℕ) : ℝ := ∑ α : Fin J₀, pmCellCoeff hl hJ₀ τ b α r2 q * cellProbAvg hl hJ₀ α (orthoQHermite lam q2)
    let uB (j : ℕ) : ℝ := native1DCoeff hl θ r1 j q1
    let vB (q : ℕ) : ℝ := native1DCoeff hl θ r2 q q2
    ((∀ j : Fin (h + 1), ∑ q : Fin (h + 1), (((j.val : ℝ) + 1) ^ s / ((q.val : ℝ) + 1) ^ s) * ‖((uA j.val * vA q.val : ℝ) : ℂ)‖ ≤
        M_rk1 * ((l1 : ℝ) + 1) ^ (s + 2) * ((l2 : ℝ) + 1) ^ 2 * ((p1 : ℝ) + 1) ^ (s + 1) * ((p2 : ℝ) + 1) * θ ^ (-(s + 4 : ℤ))) ∧
     (∀ q : Fin (h + 1), ∑ j : Fin (h + 1), (((j.val : ℝ) + 1) ^ s / ((q.val : ℝ) + 1) ^ s) * ‖((uA j.val * vA q.val : ℝ) : ℂ)‖ ≤
        M_rk1 * ((l1 : ℝ) + 1) ^ (s + 2) * ((l2 : ℝ) + 1) ^ 2 * ((p1 : ℝ) + 1) ^ (s + 1) * ((p2 : ℝ) + 1) * θ ^ (-(s + 4 : ℤ)))) ∧
    ((∀ j : Fin (h + 1), ∑ q : Fin (h + 1), (((j.val : ℝ) + 1) ^ s / ((q.val : ℝ) + 1) ^ s) * ‖((uB j.val * vB q.val : ℝ) : ℂ)‖ ≤
        M_rk1 * ((l1 : ℝ) + 1) ^ (s + 2) * ((l2 : ℝ) + 1) ^ 2 * ((p1 : ℝ) + 1) ^ (s + 1) * ((p2 : ℝ) + 1) * θ ^ (-(s + 4 : ℤ))) ∧
     (∀ q : Fin (h + 1), ∑ j : Fin (h + 1), (((j.val : ℝ) + 1) ^ s / ((q.val : ℝ) + 1) ^ s) * ‖((uB j.val * vB q.val : ℝ) : ℂ)‖ ≤
        M_rk1 * ((l1 : ℝ) + 1) ^ (s + 2) * ((l2 : ℝ) + 1) ^ 2 * ((p1 : ℝ) + 1) ^ (s + 1) * ((p2 : ℝ) + 1) * θ ^ (-(s + 4 : ℤ)))) ∧
    ((∀ j : Fin (h + 1), ∑ q : Fin (h + 1), (((j.val : ℝ) + 1) ^ s / ((q.val : ℝ) + 1) ^ s) * ‖((uA j.val * vA q.val : ℝ) : ℂ) - ((uB j.val * vB q.val : ℝ) : ℂ)‖ ≤
        D_rk1 * ((l1 : ℝ) + 1) ^ (s + 2) * ((l2 : ℝ) + 1) ^ 2 * ((p1 : ℝ) + 1) ^ (s + 3) * ((p2 : ℝ) + 1) ^ 3 * θ ^ (-(s + 6 : ℤ)) * (coarseMeshDiam hl hJ₀ ^ 2 + τ⁻¹)) ∧
     (∀ q : Fin (h + 1), ∑ j : Fin (h + 1), (((j.val : ℝ) + 1) ^ s / ((q.val : ℝ) + 1) ^ s) * ‖((uA j.val * vA q.val : ℝ) : ℂ) - ((uB j.val * vB q.val : ℝ) : ℂ)‖ ≤
        D_rk1 * ((l1 : ℝ) + 1) ^ (s + 2) * ((l2 : ℝ) + 1) ^ 2 * ((p1 : ℝ) + 1) ^ (s + 3) * ((p2 : ℝ) + 1) ^ 3 * θ ^ (-(s + 6 : ℤ)) * (coarseMeshDiam hl hJ₀ ^ 2 + τ⁻¹))) := by
  intro θ M_rk1 D_rk1 uA vA uB vB
  have hBq : 0 < qHermiteConst lam := qHermiteConst_pos hl
  have hθpos : 0 < θ := mul_pos (by linarith) hb
  have hθ1_s2 : (1 : ℝ) ≤ θ ^ (-(s + 2 : ℤ)) := by
    rw [_root_.zpow_neg]; exact (one_le_inv₀ (zpow_pos hθpos _)).mpr (by exact_mod_cast pow_le_one₀ hθpos.le hθ1)
  have hθ1_2 : (1 : ℝ) ≤ θ ^ (-(2 : ℤ)) := by
    rw [_root_.zpow_neg]; exact (one_le_inv₀ (zpow_pos hθpos _)).mpr (by exact_mod_cast pow_le_one₀ hθpos.le hθ1)
  have hp1_le : ((p1 : ℝ) + 1) ≤ ((p1 : ℝ) + 1) ^ (s + 1) := le_self_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) p1]) (by omega)
  have hp1_s : ((p1 : ℝ) + 1) ^ s ≤ ((p1 : ℝ) + 1) ^ (s + 1) := pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) p1]) (by omega)
  have huA : (∑ j ∈ Finset.range (h + 1), ((j : ℝ) + 1) ^ s * |uA j|) ≤
      (Cc1s + 2 * qHermiteConst lam) * ((l1 : ℝ) + 1) ^ (s + 2) * ((p1 : ℝ) + 1) ^ (s + 1) * θ ^ (-(s + 2 : ℤ)) :=
    (hpmCell_s r1 q1).trans (by
      have h1 : Cc1s ≤ Cc1s + 2 * qHermiteConst lam := by linarith
      have h2 : ((q1 : ℝ) + 1) ≤ ((p1 : ℝ) + 1) ^ (s + 1) := hq1.trans hp1_le
      have := zpow_nonneg hθpos.le (-(s + 2 : ℤ)); gcongr)
  have hvA : (∑ q ∈ Finset.range (h + 1), |vA q|) ≤
      (Cc10 + 2 * qHermiteConst lam) * ((l2 : ℝ) + 1) ^ 2 * ((p2 : ℝ) + 1) * θ ^ (-(2 : ℤ)) := by
    have h1 := hpmCell_0 r2 q2
    simp only [pow_zero, one_mul, Nat.cast_zero, zero_add] at h1
    exact h1.trans (by
      have h2 : Cc10 ≤ Cc10 + 2 * qHermiteConst lam := by linarith
      have := zpow_nonneg hθpos.le (-(2 : ℤ)); gcongr)
  have huB : (∑ j ∈ Finset.range (h + 1), ((j : ℝ) + 1) ^ s * |uB j|) ≤
      (Cc1s + 2 * qHermiteConst lam) * ((l1 : ℝ) + 1) ^ (s + 2) * ((p1 : ℝ) + 1) ^ (s + 1) * θ ^ (-(s + 2 : ℤ)) :=
    (native1DCoeff_weighted_l1_le hl s h r1 q1 hθpos.le).trans (by
      have h1 : 2 * qHermiteConst lam ≤ Cc1s + 2 * qHermiteConst lam := by linarith
      have h2 : ((q1 : ℝ) + 1) ^ s ≤ ((p1 : ℝ) + 1) ^ (s + 1) := (pow_le_pow_left₀ (by positivity) hq1 s).trans hp1_s
      calc _ ≤ (Cc1s + 2 * qHermiteConst lam) * ((l1 : ℝ) + 1) ^ (s + 2) * ((p1 : ℝ) + 1) ^ (s + 1) * 1 := by rw [mul_one]; gcongr
        _ ≤ _ := mul_le_mul_of_nonneg_left hθ1_s2 (by positivity))
  have hvB : (∑ q ∈ Finset.range (h + 1), |vB q|) ≤
      (Cc10 + 2 * qHermiteConst lam) * ((l2 : ℝ) + 1) ^ 2 * ((p2 : ℝ) + 1) * θ ^ (-(2 : ℤ)) := by
    have h1 := native1DCoeff_weighted_l1_le hl 0 h r2 q2 hθpos.le
    simp only [pow_zero, one_mul, mul_one, zero_add] at h1
    exact h1.trans (by
      have h2 : 2 * qHermiteConst lam ≤ Cc10 + 2 * qHermiteConst lam := by linarith
      have hp2 : (1 : ℝ) ≤ (p2 : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) p2]
      calc _ ≤ (Cc10 + 2 * qHermiteConst lam) * ((l2 : ℝ) + 1) ^ 2 * 1 * 1 := by rw [mul_one, mul_one]; gcongr
        _ ≤ _ := by gcongr)
  have hDu : (∑ j ∈ Finset.range (h + 1), ((j : ℝ) + 1) ^ s * |uA j - uB j|) ≤
      C2s * ((l1 : ℝ) + 1) ^ (s + 2) * ((p1 : ℝ) + 1) ^ 3 * θ ^ (-(s + 4 : ℤ)) * (coarseMeshDiam hl hJ₀ ^ 2 + τ⁻¹) :=
    (hpmCellSub_s r1 q1).trans (by
      have := zpow_nonneg hθpos.le (-(s + 4 : ℤ)); gcongr)
  have hDv : (∑ q ∈ Finset.range (h + 1), |vA q - vB q|) ≤
      C20 * ((l2 : ℝ) + 1) ^ 2 * ((p2 : ℝ) + 1) ^ 3 * θ ^ (-(4 : ℤ)) * (coarseMeshDiam hl hJ₀ ^ 2 + τ⁻¹) := by
    have h1 := hpmCellSub_0 r2 q2
    simp only [pow_zero, one_mul, Nat.cast_zero, zero_add] at h1
    exact h1.trans (by have := zpow_nonneg hθpos.le (-(4 : ℤ)); gcongr)
  have hz1 : θ ^ (-(s + 2 : ℤ)) * θ ^ (-(2 : ℤ)) = θ ^ (-(s + 4 : ℤ)) := by rw [← zpow_add₀ hθpos.ne']; congr 1
  have hz2 : θ ^ (-(s + 4 : ℤ)) * θ ^ (-(2 : ℤ)) = θ ^ (-(s + 6 : ℤ)) := by rw [← zpow_add₀ hθpos.ne']; congr 1
  have hz3 : θ ^ (-(s + 2 : ℤ)) * θ ^ (-(4 : ℤ)) = θ ^ (-(s + 6 : ℤ)) := by rw [← zpow_add₀ hθpos.ne']; congr 1
  have hA := rank1_fin_weighted_schur s h uA vA huA hvA
  have hB := rank1_fin_weighted_schur s h uB vB huB hvB
  have hD := rank1_sub_fin_weighted_schur s h uA vA uB vB hDu hDv huB hvA
  have hM_eq : ((Cc1s + 2 * qHermiteConst lam) * ((l1 : ℝ) + 1) ^ (s + 2) * ((p1 : ℝ) + 1) ^ (s + 1) * θ ^ (-(s + 2 : ℤ))) *
        ((Cc10 + 2 * qHermiteConst lam) * ((l2 : ℝ) + 1) ^ 2 * ((p2 : ℝ) + 1) * θ ^ (-(2 : ℤ))) =
      M_rk1 * ((l1 : ℝ) + 1) ^ (s + 2) * ((l2 : ℝ) + 1) ^ 2 * ((p1 : ℝ) + 1) ^ (s + 1) * ((p2 : ℝ) + 1) * θ ^ (-(s + 4 : ℤ)) := by
    dsimp only [M_rk1]; rw [← hz1]; ring
  have hD_le : (C2s * ((l1 : ℝ) + 1) ^ (s + 2) * ((p1 : ℝ) + 1) ^ 3 * θ ^ (-(s + 4 : ℤ)) * (coarseMeshDiam hl hJ₀ ^ 2 + τ⁻¹)) *
        ((Cc10 + 2 * qHermiteConst lam) * ((l2 : ℝ) + 1) ^ 2 * ((p2 : ℝ) + 1) * θ ^ (-(2 : ℤ))) +
      ((Cc1s + 2 * qHermiteConst lam) * ((l1 : ℝ) + 1) ^ (s + 2) * ((p1 : ℝ) + 1) ^ (s + 1) * θ ^ (-(s + 2 : ℤ))) *
        (C20 * ((l2 : ℝ) + 1) ^ 2 * ((p2 : ℝ) + 1) ^ 3 * θ ^ (-(4 : ℤ)) * (coarseMeshDiam hl hJ₀ ^ 2 + τ⁻¹)) ≤
      D_rk1 * ((l1 : ℝ) + 1) ^ (s + 2) * ((l2 : ℝ) + 1) ^ 2 * ((p1 : ℝ) + 1) ^ (s + 3) * ((p2 : ℝ) + 1) ^ 3 *
        θ ^ (-(s + 6 : ℤ)) * (coarseMeshDiam hl hJ₀ ^ 2 + τ⁻¹) := by
    have hp1_3 : ((p1 : ℝ) + 1) ^ 3 ≤ ((p1 : ℝ) + 1) ^ (s + 3) := pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) p1]) (by omega)
    have hp1_s1 : ((p1 : ℝ) + 1) ^ (s + 1) ≤ ((p1 : ℝ) + 1) ^ (s + 3) := pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) p1]) (by omega)
    have hp2_1 : ((p2 : ℝ) + 1) ≤ ((p2 : ℝ) + 1) ^ 3 := le_self_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) p2]) (by omega)
    have hθnn := zpow_nonneg hθpos.le (-(s + 6 : ℤ))
    have ht1 : (C2s * ((l1 : ℝ) + 1) ^ (s + 2) * ((p1 : ℝ) + 1) ^ 3 * θ ^ (-(s + 4 : ℤ)) * (coarseMeshDiam hl hJ₀ ^ 2 + τ⁻¹)) *
          ((Cc10 + 2 * qHermiteConst lam) * ((l2 : ℝ) + 1) ^ 2 * ((p2 : ℝ) + 1) * θ ^ (-(2 : ℤ))) ≤
        (C2s * (Cc10 + 2 * qHermiteConst lam)) * ((l1 : ℝ) + 1) ^ (s + 2) * ((l2 : ℝ) + 1) ^ 2 *
          ((p1 : ℝ) + 1) ^ (s + 3) * ((p2 : ℝ) + 1) ^ 3 * θ ^ (-(s + 6 : ℤ)) * (coarseMeshDiam hl hJ₀ ^ 2 + τ⁻¹) := by
      have hre : ∀ (a b c d e f g h1 h2 : ℝ), (a * c * e * g * h2) * (b * d * f * h1) =
          (a * b) * c * d * e * f * (g * h1) * h2 := by intros; ring
      rw [hre, hz2]; gcongr
    have ht2 : ((Cc1s + 2 * qHermiteConst lam) * ((l1 : ℝ) + 1) ^ (s + 2) * ((p1 : ℝ) + 1) ^ (s + 1) * θ ^ (-(s + 2 : ℤ))) *
          (C20 * ((l2 : ℝ) + 1) ^ 2 * ((p2 : ℝ) + 1) ^ 3 * θ ^ (-(4 : ℤ)) * (coarseMeshDiam hl hJ₀ ^ 2 + τ⁻¹)) ≤
        ((Cc1s + 2 * qHermiteConst lam) * C20) * ((l1 : ℝ) + 1) ^ (s + 2) * ((l2 : ℝ) + 1) ^ 2 *
          ((p1 : ℝ) + 1) ^ (s + 3) * ((p2 : ℝ) + 1) ^ 3 * θ ^ (-(s + 6 : ℤ)) * (coarseMeshDiam hl hJ₀ ^ 2 + τ⁻¹) := by
      have hre : ∀ (a b c d e f g h1 h2 : ℝ), (a * c * e * g) * (b * d * f * h1 * h2) =
          (a * b) * c * d * e * f * (g * h1) * h2 := by intros; ring
      rw [hre, hz3]; gcongr
    dsimp only [D_rk1]; linarith
  refine ⟨⟨fun j => (hA.1 j).trans_eq hM_eq, fun q => (hA.2 q).trans_eq hM_eq⟩,
    ⟨fun j => (hB.1 j).trans_eq hM_eq, fun q => (hB.2 q).trans_eq hM_eq⟩,
    ⟨fun j => by simpa only [← Complex.ofReal_sub] using (hD.1 j).trans hD_le,
     fun q => by simpa only [← Complex.ofReal_sub] using (hD.2 q).trans hD_le⟩⟩

private theorem b6_sum4_bound (s : ℕ) (l l' : Fin 4 → ℕ) (ps : Fin 6 → ℕ)
    (M_pair M_rk1 D_pair D_rk1 θ tail : ℝ)
    (hMp : 0 ≤ M_pair) (hMr : 0 ≤ M_rk1) (hDp : 0 ≤ D_pair) (hDr : 0 ≤ D_rk1)
    (hθpos : 0 < θ) (htail : 0 ≤ tail) :
    let M1d (i : Fin 4) : ℝ :=
      match i with
      | 0 => M_pair * ((l 0 : ℝ) + 1) ^ (s + 6) * ((l' 0 : ℝ) + 1) ^ (s + 5) * ((ps 0 : ℝ) + 1) ^ (s + 2) * θ ^ (-(s + 4 : ℤ))
      | 1 => M_rk1 * ((l 1 : ℝ) + 1) ^ (s + 2) * ((l' 1 : ℝ) + 1) ^ 2 * ((ps 1 : ℝ) + 1) ^ (s + 1) * ((ps 4 : ℝ) + 1) * θ ^ (-(s + 4 : ℤ))
      | 2 => M_rk1 * ((l 2 : ℝ) + 1) ^ (s + 2) * ((l' 2 : ℝ) + 1) ^ 2 * ((ps 2 : ℝ) + 1) ^ (s + 1) * ((ps 5 : ℝ) + 1) * θ ^ (-(s + 4 : ℤ))
      | 3 => M_pair * ((l 3 : ℝ) + 1) ^ (s + 6) * ((l' 3 : ℝ) + 1) ^ (s + 5) * ((ps 3 : ℝ) + 1) ^ (s + 2) * θ ^ (-(s + 4 : ℤ))
    let D1d (i : Fin 4) : ℝ :=
      match i with
      | 0 => D_pair * ((l 0 : ℝ) + 1) ^ (s + 6) * ((l' 0 : ℝ) + 1) ^ (s + 5) * ((ps 0 : ℝ) + 1) ^ 3 * θ ^ (-(s + 6 : ℤ)) * tail
      | 1 => D_rk1 * ((l 1 : ℝ) + 1) ^ (s + 2) * ((l' 1 : ℝ) + 1) ^ 2 * ((ps 1 : ℝ) + 1) ^ (s + 3) * ((ps 4 : ℝ) + 1) ^ 3 * θ ^ (-(s + 6 : ℤ)) * tail
      | 2 => D_rk1 * ((l 2 : ℝ) + 1) ^ (s + 2) * ((l' 2 : ℝ) + 1) ^ 2 * ((ps 2 : ℝ) + 1) ^ (s + 3) * ((ps 5 : ℝ) + 1) ^ 3 * θ ^ (-(s + 6 : ℤ)) * tail
      | 3 => D_pair * ((l 3 : ℝ) + 1) ^ (s + 6) * ((l' 3 : ℝ) + 1) ^ (s + 5) * ((ps 3 : ℝ) + 1) ^ 3 * θ ^ (-(s + 6 : ℤ)) * tail
    D1d 0 * M1d 1 * M1d 2 * M1d 3 + M1d 0 * D1d 1 * M1d 2 * M1d 3 +
    M1d 0 * M1d 1 * D1d 2 * M1d 3 + M1d 0 * M1d 1 * M1d 2 * D1d 3 ≤
      (2 * D_pair * M_pair * M_rk1 ^ 2 + 2 * M_pair ^ 2 * D_rk1 * M_rk1) *
        θ ^ (-(4 * s + 18 : ℤ)) * tail *
        (∏ i : Fin 4, ((l i : ℝ) + 1) ^ (s + 6)) * (∏ j : Fin 4, ((l' j : ℝ) + 1) ^ (s + 5)) *
        (∏ k : Fin 6, ((ps k : ℝ) + 1) ^ (s + 4)) := by
  intro M1d D1d
  have hz4 : θ ^ (-(s + 6 : ℤ)) * θ ^ (-(s + 4 : ℤ)) * θ ^ (-(s + 4 : ℤ)) * θ ^ (-(s + 4 : ℤ)) = θ ^ (-(4 * s + 18 : ℤ)) := by
    rw [← zpow_add₀ hθpos.ne', ← zpow_add₀ hθpos.ne', ← zpow_add₀ hθpos.ne']; congr 1; omega
  have hθnn := zpow_nonneg hθpos.le (-(4 * s + 18 : ℤ))
  have hpow_l : ∀ i : Fin 4, ((l i : ℝ) + 1) ^ (s + 2) ≤ ((l i : ℝ) + 1) ^ (s + 6) := fun i =>
    pow_le_pow_right₀ (le_add_of_nonneg_left (Nat.cast_nonneg _)) (by omega)
  have hpow_l' : ∀ j : Fin 4, ((l' j : ℝ) + 1) ^ 2 ≤ ((l' j : ℝ) + 1) ^ (s + 5) := fun j =>
    pow_le_pow_right₀ (le_add_of_nonneg_left (Nat.cast_nonneg _)) (by omega)
  have hpow_p : ∀ (k : Fin 6) (a : ℕ), a ≤ s + 4 → ((ps k : ℝ) + 1) ^ a ≤ ((ps k : ℝ) + 1) ^ (s + 4) := fun k a ha =>
    pow_le_pow_right₀ (le_add_of_nonneg_left (Nat.cast_nonneg _)) ha
  have hP1 : (∏ i : Fin 4, ((l i : ℝ) + 1) ^ (s + 6)) =
      ((l 0 : ℝ) + 1) ^ (s + 6) * ((l 1 : ℝ) + 1) ^ (s + 6) * ((l 2 : ℝ) + 1) ^ (s + 6) * ((l 3 : ℝ) + 1) ^ (s + 6) := Fin.prod_univ_four _
  have hP2 : (∏ j : Fin 4, ((l' j : ℝ) + 1) ^ (s + 5)) =
      ((l' 0 : ℝ) + 1) ^ (s + 5) * ((l' 1 : ℝ) + 1) ^ (s + 5) * ((l' 2 : ℝ) + 1) ^ (s + 5) * ((l' 3 : ℝ) + 1) ^ (s + 5) := Fin.prod_univ_four _
  have hP3 : (∏ k : Fin 6, ((ps k : ℝ) + 1) ^ (s + 4)) =
      ((ps 0 : ℝ) + 1) ^ (s + 4) * ((ps 1 : ℝ) + 1) ^ (s + 4) * ((ps 2 : ℝ) + 1) ^ (s + 4) *
      ((ps 3 : ℝ) + 1) ^ (s + 4) * ((ps 4 : ℝ) + 1) ^ (s + 4) * ((ps 5 : ℝ) + 1) ^ (s + 4) := Fin.prod_univ_six _
  have hre0 : ∀ (c0 c1 c2 c3 l0 l1 l2 l3 r0 r1 r2 r3 p0 p1 p2 p3 p4 p5 z6 z4 tl : ℝ),
      (c0 * l0 * r0 * p0 * z6 * tl) * (c1 * l1 * r1 * p1 * p4 * z4) *
      (c2 * l2 * r2 * p2 * p5 * z4) * (c3 * l3 * r3 * p3 * z4) =
      (c0 * c3 * c1 * c2) * (z6 * z4 * z4 * z4) * tl * (l0 * l1 * l2 * l3) * (r0 * r1 * r2 * r3) * (p0 * p1 * p2 * p3 * p4 * p5) := by intros; ring
  have hre1 : ∀ (c0 c1 c2 c3 l0 l1 l2 l3 r0 r1 r2 r3 p0 p1 p2 p3 p4 p5 z6 z4 tl : ℝ),
      (c0 * l0 * r0 * p0 * z4) * (c1 * l1 * r1 * p1 * p4 * z6 * tl) *
      (c2 * l2 * r2 * p2 * p5 * z4) * (c3 * l3 * r3 * p3 * z4) =
      (c0 * c3 * c1 * c2) * (z6 * z4 * z4 * z4) * tl * (l0 * l1 * l2 * l3) * (r0 * r1 * r2 * r3) * (p0 * p1 * p2 * p3 * p4 * p5) := by intros; ring
  have hre2 : ∀ (c0 c1 c2 c3 l0 l1 l2 l3 r0 r1 r2 r3 p0 p1 p2 p3 p4 p5 z6 z4 tl : ℝ),
      (c0 * l0 * r0 * p0 * z4) * (c1 * l1 * r1 * p1 * p4 * z4) *
      (c2 * l2 * r2 * p2 * p5 * z6 * tl) * (c3 * l3 * r3 * p3 * z4) =
      (c0 * c3 * c2 * c1) * (z6 * z4 * z4 * z4) * tl * (l0 * l1 * l2 * l3) * (r0 * r1 * r2 * r3) * (p0 * p1 * p2 * p3 * p4 * p5) := by intros; ring
  have hre3 : ∀ (c0 c1 c2 c3 l0 l1 l2 l3 r0 r1 r2 r3 p0 p1 p2 p3 p4 p5 z6 z4 tl : ℝ),
      (c0 * l0 * r0 * p0 * z4) * (c1 * l1 * r1 * p1 * p4 * z4) *
      (c2 * l2 * r2 * p2 * p5 * z4) * (c3 * l3 * r3 * p3 * z6 * tl) =
      (c3 * c0 * c1 * c2) * (z6 * z4 * z4 * z4) * tl * (l0 * l1 * l2 * l3) * (r0 * r1 * r2 * r3) * (p0 * p1 * p2 * p3 * p4 * p5) := by intros; ring
  have hL : ((l 0 : ℝ) + 1) ^ (s + 6) * ((l 1 : ℝ) + 1) ^ (s + 2) * ((l 2 : ℝ) + 1) ^ (s + 2) * ((l 3 : ℝ) + 1) ^ (s + 6) ≤
      ∏ i : Fin 4, ((l i : ℝ) + 1) ^ (s + 6) := by rw [hP1]; have := hpow_l 1; have := hpow_l 2; gcongr
  have hR : ((l' 0 : ℝ) + 1) ^ (s + 5) * ((l' 1 : ℝ) + 1) ^ 2 * ((l' 2 : ℝ) + 1) ^ 2 * ((l' 3 : ℝ) + 1) ^ (s + 5) ≤
      ∏ j : Fin 4, ((l' j : ℝ) + 1) ^ (s + 5) := by rw [hP2]; have := hpow_l' 1; have := hpow_l' 2; gcongr
  have hterm0 : D1d 0 * M1d 1 * M1d 2 * M1d 3 ≤
      D_pair * M_pair * M_rk1 ^ 2 * θ ^ (-(4 * s + 18 : ℤ)) * tail *
        (∏ i : Fin 4, ((l i : ℝ) + 1) ^ (s + 6)) * (∏ j : Fin 4, ((l' j : ℝ) + 1) ^ (s + 5)) *
        (∏ k : Fin 6, ((ps k : ℝ) + 1) ^ (s + 4)) := by
    dsimp only [D1d, M1d]; rw [hre0, hz4, show D_pair * M_pair * M_rk1 * M_rk1 = D_pair * M_pair * M_rk1 ^ 2 by ring]
    have hP : ((ps 0 : ℝ) + 1) ^ 3 * ((ps 1 : ℝ) + 1) ^ (s + 1) * ((ps 2 : ℝ) + 1) ^ (s + 1) *
        ((ps 3 : ℝ) + 1) ^ (s + 2) * ((ps 4 : ℝ) + 1) * ((ps 5 : ℝ) + 1) ≤ ∏ k : Fin 6, ((ps k : ℝ) + 1) ^ (s + 4) := by
      rw [hP3]; have := hpow_p 0 3 (by omega); have := hpow_p 1 (s + 1) (by omega); have := hpow_p 2 (s + 1) (by omega)
      have := hpow_p 3 (s + 2) (by omega); have h9 := hpow_p 4 1 (by omega); have h10 := hpow_p 5 1 (by omega)
      simp only [pow_one] at h9 h10; gcongr
    gcongr
  have hterm1 : M1d 0 * D1d 1 * M1d 2 * M1d 3 ≤
      M_pair ^ 2 * D_rk1 * M_rk1 * θ ^ (-(4 * s + 18 : ℤ)) * tail *
        (∏ i : Fin 4, ((l i : ℝ) + 1) ^ (s + 6)) * (∏ j : Fin 4, ((l' j : ℝ) + 1) ^ (s + 5)) *
        (∏ k : Fin 6, ((ps k : ℝ) + 1) ^ (s + 4)) := by
    dsimp only [D1d, M1d]; rw [hre1, hz4, show M_pair * M_pair * D_rk1 * M_rk1 = M_pair ^ 2 * D_rk1 * M_rk1 by ring]
    have hP : ((ps 0 : ℝ) + 1) ^ (s + 2) * ((ps 1 : ℝ) + 1) ^ (s + 3) * ((ps 2 : ℝ) + 1) ^ (s + 1) *
        ((ps 3 : ℝ) + 1) ^ (s + 2) * ((ps 4 : ℝ) + 1) ^ 3 * ((ps 5 : ℝ) + 1) ≤ ∏ k : Fin 6, ((ps k : ℝ) + 1) ^ (s + 4) := by
      rw [hP3]; have := hpow_p 0 (s + 2) (by omega); have := hpow_p 1 (s + 3) (by omega); have := hpow_p 2 (s + 1) (by omega)
      have := hpow_p 3 (s + 2) (by omega); have := hpow_p 4 3 (by omega); have h10 := hpow_p 5 1 (by omega)
      simp only [pow_one] at h10; gcongr
    gcongr
  have hterm2 : M1d 0 * M1d 1 * D1d 2 * M1d 3 ≤
      M_pair ^ 2 * D_rk1 * M_rk1 * θ ^ (-(4 * s + 18 : ℤ)) * tail *
        (∏ i : Fin 4, ((l i : ℝ) + 1) ^ (s + 6)) * (∏ j : Fin 4, ((l' j : ℝ) + 1) ^ (s + 5)) *
        (∏ k : Fin 6, ((ps k : ℝ) + 1) ^ (s + 4)) := by
    dsimp only [D1d, M1d]; rw [hre2, hz4, show M_pair * M_pair * D_rk1 * M_rk1 = M_pair ^ 2 * D_rk1 * M_rk1 by ring]
    have hP : ((ps 0 : ℝ) + 1) ^ (s + 2) * ((ps 1 : ℝ) + 1) ^ (s + 1) * ((ps 2 : ℝ) + 1) ^ (s + 3) *
        ((ps 3 : ℝ) + 1) ^ (s + 2) * ((ps 4 : ℝ) + 1) * ((ps 5 : ℝ) + 1) ^ 3 ≤ ∏ k : Fin 6, ((ps k : ℝ) + 1) ^ (s + 4) := by
      rw [hP3]; have := hpow_p 0 (s + 2) (by omega); have := hpow_p 1 (s + 1) (by omega); have := hpow_p 2 (s + 3) (by omega)
      have := hpow_p 3 (s + 2) (by omega); have h9 := hpow_p 4 1 (by omega); have := hpow_p 5 3 (by omega)
      simp only [pow_one] at h9; gcongr
    gcongr
  have hterm3 : M1d 0 * M1d 1 * M1d 2 * D1d 3 ≤
      D_pair * M_pair * M_rk1 ^ 2 * θ ^ (-(4 * s + 18 : ℤ)) * tail *
        (∏ i : Fin 4, ((l i : ℝ) + 1) ^ (s + 6)) * (∏ j : Fin 4, ((l' j : ℝ) + 1) ^ (s + 5)) *
        (∏ k : Fin 6, ((ps k : ℝ) + 1) ^ (s + 4)) := by
    dsimp only [D1d, M1d]; rw [hre3, hz4, show D_pair * M_pair * M_rk1 * M_rk1 = D_pair * M_pair * M_rk1 ^ 2 by ring]
    have hP : ((ps 0 : ℝ) + 1) ^ (s + 2) * ((ps 1 : ℝ) + 1) ^ (s + 1) * ((ps 2 : ℝ) + 1) ^ (s + 1) *
        ((ps 3 : ℝ) + 1) ^ 3 * ((ps 4 : ℝ) + 1) * ((ps 5 : ℝ) + 1) ≤ ∏ k : Fin 6, ((ps k : ℝ) + 1) ^ (s + 4) := by
      rw [hP3]; have := hpow_p 0 (s + 2) (by omega); have := hpow_p 1 (s + 1) (by omega); have := hpow_p 2 (s + 1) (by omega)
      have := hpow_p 3 3 (by omega); have h9 := hpow_p 4 1 (by omega); have h10 := hpow_p 5 1 (by omega)
      simp only [pow_one] at h9 h10; gcongr
    gcongr
  have hsum := add_le_add (add_le_add (add_le_add hterm0 hterm1) hterm2) hterm3
  have hfac : ∀ (a1 a2 a3 b1 b2 b3 W : ℝ),
      a1 * (a2 * (a3 * W)) + b1 * (b2 * (b3 * W)) + b1 * (b2 * (b3 * W)) + a1 * (a2 * (a3 * W)) =
      (2 * a1 * a2 * a3 + 2 * b1 * b2 * b3) * W := by intros; ring
  exact hsum.trans_eq (by simp only [mul_assoc]; exact (hfac _ _ _ _ _ _ _).trans (by simp only [mul_assoc]))

set_option maxHeartbeats 400000 in
/-- Hoisted per-`(r, r', qs)` `H^s → H^s` operator bound for `sixTerms_B_k6_sub_native_hs_le`. -/
private theorem b6_hbox_le {lam : ℝ} (hl : 0 < lam) (s h : ℕ)
    {J₀ : ℕ} (hJ₀ : 0 < J₀) {τ b : ℝ} (hτ : 1 ≤ τ) (hb : 0 < b) (hθ1 : τ * b ≤ 1)
    {Cd1 Cp2 Cc1s Cc10 C2s C20 : ℝ}
    (hCd1_pos : 0 < Cd1) (hCp2_pos : 0 < Cp2)
    (hCc1s_pos : 0 < Cc1s) (hCc10_pos : 0 < Cc10) (hC2s_pos : 0 < C2s) (hC20_pos : 0 < C20)
    (hpmPair : ∀ p q1 : ℕ,
      (∀ j : Fin (h + 1), ∑ q : Fin (h + 1), (((j.val : ℝ) + 1) ^ s / ((q.val : ℝ) + 1) ^ s) *
        ‖((∑ α : Fin J₀, pmPairKernel hl hJ₀ τ b α p j.val q.val * cellProbAvg hl hJ₀ α (orthoQHermite lam q1) : ℝ) : ℂ)‖ ≤
        Cd1 * ((p : ℝ) + 1) ^ (s + 4) * ((q1 : ℝ) + 1) * (τ * b) ^ (-(s + 4 : ℤ))) ∧
      (∀ q : Fin (h + 1), ∑ j : Fin (h + 1), (((j.val : ℝ) + 1) ^ s / ((q.val : ℝ) + 1) ^ s) *
        ‖((∑ α : Fin J₀, pmPairKernel hl hJ₀ τ b α p j.val q.val * cellProbAvg hl hJ₀ α (orthoQHermite lam q1) : ℝ) : ℂ)‖ ≤
        Cd1 * ((p : ℝ) + 1) ^ (s + 4) * ((q1 : ℝ) + 1) * (τ * b) ^ (-(s + 4 : ℤ))))
    (hpmPairSub : ∀ p q1 : ℕ,
      (∀ j : Fin (h + 1), ∑ q : Fin (h + 1), (((j.val : ℝ) + 1) ^ s / ((q.val : ℝ) + 1) ^ s) *
        ‖(((∑ α : Fin J₀, pmPairKernel hl hJ₀ τ b α p j.val q.val * cellProbAvg hl hJ₀ α (orthoQHermite lam q1)) -
          nativePairKernel hl (τ * b) p q1 j.val q.val : ℝ) : ℂ)‖ ≤
        Cp2 * ((p : ℝ) + 1) ^ (s + 4) * ((q1 : ℝ) + 1) ^ 3 * (τ * b) ^ (-(s + 6 : ℤ)) * (coarseMeshDiam hl hJ₀ ^ 2 + τ⁻¹)) ∧
      (∀ q : Fin (h + 1), ∑ j : Fin (h + 1), (((j.val : ℝ) + 1) ^ s / ((q.val : ℝ) + 1) ^ s) *
        ‖(((∑ α : Fin J₀, pmPairKernel hl hJ₀ τ b α p j.val q.val * cellProbAvg hl hJ₀ α (orthoQHermite lam q1)) -
          nativePairKernel hl (τ * b) p q1 j.val q.val : ℝ) : ℂ)‖ ≤
        Cp2 * ((p : ℝ) + 1) ^ (s + 4) * ((q1 : ℝ) + 1) ^ 3 * (τ * b) ^ (-(s + 6 : ℤ)) * (coarseMeshDiam hl hJ₀ ^ 2 + τ⁻¹)))
    (hpmCell_s : ∀ a1 q1 : ℕ,
      ∑ k ∈ Finset.range (h + 1), ((k : ℝ) + 1) ^ s *
        |∑ α : Fin J₀, pmCellCoeff hl hJ₀ τ b α a1 k * cellProbAvg hl hJ₀ α (orthoQHermite lam q1)| ≤
        Cc1s * ((a1 : ℝ) + 1) ^ (s + 2) * ((q1 : ℝ) + 1) * (τ * b) ^ (-(s + 2 : ℤ)))
    (hpmCell_0 : ∀ a1 q1 : ℕ,
      ∑ k ∈ Finset.range (h + 1), ((k : ℝ) + 1) ^ (0 : ℕ) *
        |∑ α : Fin J₀, pmCellCoeff hl hJ₀ τ b α a1 k * cellProbAvg hl hJ₀ α (orthoQHermite lam q1)| ≤
        Cc10 * ((a1 : ℝ) + 1) ^ (0 + 2) * ((q1 : ℝ) + 1) * (τ * b) ^ (-((0 : ℕ) + 2 : ℤ)))
    (hpmCellSub_s : ∀ a1 q1 : ℕ,
      ∑ k ∈ Finset.range (h + 1), ((k : ℝ) + 1) ^ s *
        |(∑ α : Fin J₀, pmCellCoeff hl hJ₀ τ b α a1 k * cellProbAvg hl hJ₀ α (orthoQHermite lam q1)) -
          native1DCoeff hl (τ * b) a1 k q1| ≤
        C2s * ((a1 : ℝ) + 1) ^ (s + 2) * ((q1 : ℝ) + 1) ^ 3 * (τ * b) ^ (-(s + 4 : ℤ)) *
          (coarseMeshDiam hl hJ₀ ^ 2 + τ⁻¹))
    (hpmCellSub_0 : ∀ a1 q1 : ℕ,
      ∑ k ∈ Finset.range (h + 1), ((k : ℝ) + 1) ^ (0 : ℕ) *
        |(∑ α : Fin J₀, pmCellCoeff hl hJ₀ τ b α a1 k * cellProbAvg hl hJ₀ α (orthoQHermite lam q1)) -
          native1DCoeff hl (τ * b) a1 k q1| ≤
        C20 * ((a1 : ℝ) + 1) ^ (0 + 2) * ((q1 : ℝ) + 1) ^ 3 * (τ * b) ^ (-((0 : ℕ) + 4 : ℤ)) *
          (coarseMeshDiam hl hJ₀ ^ 2 + τ⁻¹))
    (l l' r r' : Fin 4 → ℕ) (ps qs : Fin 6 → ℕ)
    (hrl : ∀ i : Fin 4, ((r i : ℝ) + 1) ≤ (l i : ℝ) + 1)
    (hr'l : ∀ j : Fin 4, ((r' j : ℝ) + 1) ≤ (l' j : ℝ) + 1)
    (hqp : ∀ k : Fin 6, ((qs k : ℝ) + 1) ≤ (ps k : ℝ) + 1)
    (ξ : HeadIdx4 h → ℂ) :
    let M_pair : ℝ := max (Cd1 * qHermiteConst lam) (4 * (qHermiteConst lam) ^ 3)
    let D_pair : ℝ := Cp2 * qHermiteConst lam
    let M_rk1 : ℝ := (Cc1s + 2 * qHermiteConst lam) * (Cc10 + 2 * qHermiteConst lam)
    let D_rk1 : ℝ := C2s * (Cc10 + 2 * qHermiteConst lam) + (Cc1s + 2 * qHermiteConst lam) * C20
    hsNorm s (fun m : HeadIdx4 h =>
      (((∏ i, chebToQHCoeff hl (l i) (r i)) * (∏ j, chebToQHCoeff hl (l' j) (r' j)) *
        (∏ k, chebToQHCoeff hl (ps k) (qs k)) : ℝ) : ℂ) *
      ∑ n : HeadIdx4 h, (((∏ i, pmB6Factor hl hJ₀ τ b r r' qs m n i : ℝ) : ℂ) -
        ((∏ i, nativeB6Factor hl (τ * b) r r' qs m n i : ℝ) : ℂ)) * ξ n) ≤
    (2 * D_pair * M_pair * M_rk1 ^ 2 + 2 * M_pair ^ 2 * D_rk1 * M_rk1) *
      (τ * b) ^ (-(4 * s + 18 : ℤ)) * (coarseMeshDiam hl hJ₀ ^ 2 + τ⁻¹) *
      (∏ i : Fin 4, ((l i : ℝ) + 1) ^ (s + 6)) * (∏ j : Fin 4, ((l' j : ℝ) + 1) ^ (s + 5)) *
      (∏ k : Fin 6, ((ps k : ℝ) + 1) ^ (s + 4)) * hsNorm s ξ := by
  intro M_pair D_pair M_rk1 D_rk1
  have hBq : 0 < qHermiteConst lam := qHermiteConst_pos hl
  have hθpos : 0 < τ * b := mul_pos (by linarith) hb
  have hMpair_pos : 0 < M_pair := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hDpair_pos : 0 < D_pair := by dsimp only [D_pair]; positivity
  have hMrk1_pos : 0 < M_rk1 := by dsimp only [M_rk1]; positivity
  have hDrk1_pos : 0 < D_rk1 := by dsimp only [D_rk1]; positivity
  rw [hsNorm_smul_complex, Complex.norm_real, Real.norm_eq_abs]
  have hc_le : |(∏ i, chebToQHCoeff hl (l i) (r i)) * (∏ j, chebToQHCoeff hl (l' j) (r' j)) *
      (∏ k, chebToQHCoeff hl (ps k) (qs k))| ≤ 1 := by
    rw [abs_mul, abs_mul, Finset.abs_prod, Finset.abs_prod, Finset.abs_prod]
    have h1 : (∏ i, |chebToQHCoeff hl (l i) (r i)|) ≤ 1 :=
      Finset.prod_le_one (fun _ _ => abs_nonneg _) fun i _ => chebToQHCoeff_abs_le_one hl (l i) (r i)
    have h2 : (∏ j, |chebToQHCoeff hl (l' j) (r' j)|) ≤ 1 :=
      Finset.prod_le_one (fun _ _ => abs_nonneg _) fun j _ => chebToQHCoeff_abs_le_one hl (l' j) (r' j)
    have h3 : (∏ k, |chebToQHCoeff hl (ps k) (qs k)|) ≤ 1 :=
      Finset.prod_le_one (fun _ _ => abs_nonneg _) fun k _ => chebToQHCoeff_abs_le_one hl (ps k) (qs k)
    exact (mul_le_mul (mul_le_mul h1 h2 (Finset.prod_nonneg fun _ _ => abs_nonneg _) zero_le_one) h3
      (Finset.prod_nonneg fun _ _ => abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
  refine (mul_le_of_le_one_left (hsNorm_nonneg s _) hc_le).trans ?_
  have hθ1' : (1 : ℝ) ≤ (τ * b) ^ (-(s + 4 : ℤ)) := by
    rw [_root_.zpow_neg]; exact (one_le_inv₀ (zpow_pos hθpos _)).mpr (by exact_mod_cast pow_le_one₀ hθpos.le hθ1)
  let θ : ℝ := τ * b
  let A1d (i : Fin 4) (j q : ℕ) : ℂ :=
    match i with
    | 0 => ((∑ p ∈ Finset.range (r 0 + r' 0 + 1), tripleQH hl (r 0) (r' 0) p *
              ∑ α : Fin J₀, pmPairKernel hl hJ₀ τ b α p j q * cellProbAvg hl hJ₀ α (orthoQHermite lam (qs 0)) : ℝ) : ℂ)
    | 1 => (((∑ α : Fin J₀, pmCellCoeff hl hJ₀ τ b α (r 1) j * cellProbAvg hl hJ₀ α (orthoQHermite lam (qs 1))) *
             (∑ α : Fin J₀, pmCellCoeff hl hJ₀ τ b α (r' 1) q * cellProbAvg hl hJ₀ α (orthoQHermite lam (qs 4))) : ℝ) : ℂ)
    | 2 => (((∑ α : Fin J₀, pmCellCoeff hl hJ₀ τ b α (r 2) j * cellProbAvg hl hJ₀ α (orthoQHermite lam (qs 2))) *
             (∑ α : Fin J₀, pmCellCoeff hl hJ₀ τ b α (r' 2) q * cellProbAvg hl hJ₀ α (orthoQHermite lam (qs 5))) : ℝ) : ℂ)
    | 3 => ((∑ p ∈ Finset.range (r 3 + r' 3 + 1), tripleQH hl (r 3) (r' 3) p *
              ∑ α : Fin J₀, pmPairKernel hl hJ₀ τ b α p j q * cellProbAvg hl hJ₀ α (orthoQHermite lam (qs 3)) : ℝ) : ℂ)
  let B1d (i : Fin 4) (j q : ℕ) : ℂ :=
    match i with
    | 0 => ((∑ p ∈ Finset.range (r 0 + r' 0 + 1), tripleQH hl (r 0) (r' 0) p * nativePairKernel hl θ p (qs 0) j q : ℝ) : ℂ)
    | 1 => ((native1DCoeff hl θ (r 1) j (qs 1) * native1DCoeff hl θ (r' 1) q (qs 4) : ℝ) : ℂ)
    | 2 => ((native1DCoeff hl θ (r 2) j (qs 2) * native1DCoeff hl θ (r' 2) q (qs 5) : ℝ) : ℂ)
    | 3 => ((∑ p ∈ Finset.range (r 3 + r' 3 + 1), tripleQH hl (r 3) (r' 3) p * nativePairKernel hl θ p (qs 3) j q : ℝ) : ℂ)
  let M1d (i : Fin 4) : ℝ :=
    match i with
    | 0 => M_pair * ((l 0 : ℝ) + 1) ^ (s + 6) * ((l' 0 : ℝ) + 1) ^ (s + 5) * ((ps 0 : ℝ) + 1) ^ (s + 2) * θ ^ (-(s + 4 : ℤ))
    | 1 => M_rk1 * ((l 1 : ℝ) + 1) ^ (s + 2) * ((l' 1 : ℝ) + 1) ^ 2 * ((ps 1 : ℝ) + 1) ^ (s + 1) * ((ps 4 : ℝ) + 1) * θ ^ (-(s + 4 : ℤ))
    | 2 => M_rk1 * ((l 2 : ℝ) + 1) ^ (s + 2) * ((l' 2 : ℝ) + 1) ^ 2 * ((ps 2 : ℝ) + 1) ^ (s + 1) * ((ps 5 : ℝ) + 1) * θ ^ (-(s + 4 : ℤ))
    | 3 => M_pair * ((l 3 : ℝ) + 1) ^ (s + 6) * ((l' 3 : ℝ) + 1) ^ (s + 5) * ((ps 3 : ℝ) + 1) ^ (s + 2) * θ ^ (-(s + 4 : ℤ))
  let D1d (i : Fin 4) : ℝ :=
    match i with
    | 0 => D_pair * ((l 0 : ℝ) + 1) ^ (s + 6) * ((l' 0 : ℝ) + 1) ^ (s + 5) * ((ps 0 : ℝ) + 1) ^ 3 * θ ^ (-(s + 6 : ℤ)) * (coarseMeshDiam hl hJ₀ ^ 2 + τ⁻¹)
    | 1 => D_rk1 * ((l 1 : ℝ) + 1) ^ (s + 2) * ((l' 1 : ℝ) + 1) ^ 2 * ((ps 1 : ℝ) + 1) ^ (s + 3) * ((ps 4 : ℝ) + 1) ^ 3 * θ ^ (-(s + 6 : ℤ)) * (coarseMeshDiam hl hJ₀ ^ 2 + τ⁻¹)
    | 2 => D_rk1 * ((l 2 : ℝ) + 1) ^ (s + 2) * ((l' 2 : ℝ) + 1) ^ 2 * ((ps 2 : ℝ) + 1) ^ (s + 3) * ((ps 5 : ℝ) + 1) ^ 3 * θ ^ (-(s + 6 : ℤ)) * (coarseMeshDiam hl hJ₀ ^ 2 + τ⁻¹)
    | 3 => D_pair * ((l 3 : ℝ) + 1) ^ (s + 6) * ((l' 3 : ℝ) + 1) ^ (s + 5) * ((ps 3 : ℝ) + 1) ^ 3 * θ ^ (-(s + 6 : ℤ)) * (coarseMeshDiam hl hJ₀ ^ 2 + τ⁻¹)
  have hslotA : ∀ (a1 a2 l1 l2 q1 p1 : ℕ), ((a1 : ℝ) + 1) ≤ (l1 : ℝ) + 1 → ((a2 : ℝ) + 1) ≤ (l2 : ℝ) + 1 →
      ((q1 : ℝ) + 1) ≤ (p1 : ℝ) + 1 →
      (∀ j : Fin (h + 1), ∑ q : Fin (h + 1), (((j.val : ℝ) + 1) ^ s / ((q.val : ℝ) + 1) ^ s) *
        ‖((∑ p ∈ Finset.range (a1 + a2 + 1), tripleQH hl a1 a2 p *
            ∑ α : Fin J₀, pmPairKernel hl hJ₀ τ b α p j.val q.val * cellProbAvg hl hJ₀ α (orthoQHermite lam q1) : ℝ) : ℂ)‖ ≤
        M_pair * ((l1 : ℝ) + 1) ^ (s + 6) * ((l2 : ℝ) + 1) ^ (s + 5) * ((p1 : ℝ) + 1) ^ (s + 2) * θ ^ (-(s + 4 : ℤ))) ∧
      (∀ q : Fin (h + 1), ∑ j : Fin (h + 1), (((j.val : ℝ) + 1) ^ s / ((q.val : ℝ) + 1) ^ s) *
        ‖((∑ p ∈ Finset.range (a1 + a2 + 1), tripleQH hl a1 a2 p *
            ∑ α : Fin J₀, pmPairKernel hl hJ₀ τ b α p j.val q.val * cellProbAvg hl hJ₀ α (orthoQHermite lam q1) : ℝ) : ℂ)‖ ≤
        M_pair * ((l1 : ℝ) + 1) ^ (s + 6) * ((l2 : ℝ) + 1) ^ (s + 5) * ((p1 : ℝ) + 1) ^ (s + 2) * θ ^ (-(s + 4 : ℤ))) := by
    intro a1 a2 l1 l2 q1 p1 ha1 ha2 hq1
    have hθz := zpow_nonneg hθpos.le (-(s + 4 : ℤ))
    have hs := b6_hpair_sum hl s h a1 a2 l1 l2
      (fun p j q => ((∑ α : Fin J₀, pmPairKernel hl hJ₀ τ b α p j q * cellProbAvg hl hJ₀ α (orthoQHermite lam q1) : ℝ) : ℂ))
      (Cd1 * ((p1 : ℝ) + 1) ^ (s + 2) * θ ^ (-(s + 4 : ℤ))) (by positivity) ha1 ha2 (fun p => by
        have h1 := hpmPair p q1
        have hq_le : ((q1 : ℝ) + 1) ≤ ((p1 : ℝ) + 1) ^ (s + 2) :=
          hq1.trans (le_self_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) p1]) (by omega))
        have hC : Cd1 * ((p : ℝ) + 1) ^ (s + 4) * ((q1 : ℝ) + 1) * θ ^ (-(s + 4 : ℤ)) ≤
            Cd1 * ((p1 : ℝ) + 1) ^ (s + 2) * θ ^ (-(s + 4 : ℤ)) * ((p : ℝ) + 1) ^ (s + 4) := by
          have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq_le (by positivity : 0 ≤ Cd1 * ((p : ℝ) + 1) ^ (s + 4))) hθz
          exact this.trans_eq (by ring)
        exact ⟨fun j => (h1.1 j).trans hC, fun q => (h1.2 q).trans hC⟩)
    have hM : Cd1 * ((p1 : ℝ) + 1) ^ (s + 2) * θ ^ (-(s + 4 : ℤ)) * qHermiteConst lam * ((l1 : ℝ) + 1) ^ (s + 6) * ((l2 : ℝ) + 1) ^ (s + 5) ≤
        M_pair * ((l1 : ℝ) + 1) ^ (s + 6) * ((l2 : ℝ) + 1) ^ (s + 5) * ((p1 : ℝ) + 1) ^ (s + 2) * θ ^ (-(s + 4 : ℤ)) := by
      have hle : Cd1 * qHermiteConst lam ≤ M_pair := le_max_left _ _
      have := mul_le_mul_of_nonneg_right hle (by positivity : 0 ≤ ((l1 : ℝ) + 1) ^ (s + 6) * ((l2 : ℝ) + 1) ^ (s + 5) * ((p1 : ℝ) + 1) ^ (s + 2) * θ ^ (-(s + 4 : ℤ)))
      exact (le_of_eq (by ring)).trans (this.trans_eq (by ring))
    exact ⟨fun j => by simpa only [Complex.ofReal_sum, Complex.ofReal_mul] using (hs.1 j).trans hM,
           fun q => by simpa only [Complex.ofReal_sum, Complex.ofReal_mul] using (hs.2 q).trans hM⟩
  have hslotB : ∀ (a1 a2 l1 l2 q1 p1 : ℕ), ((a1 : ℝ) + 1) ≤ (l1 : ℝ) + 1 → ((a2 : ℝ) + 1) ≤ (l2 : ℝ) + 1 →
      ((q1 : ℝ) + 1) ≤ (p1 : ℝ) + 1 →
      (∀ j : Fin (h + 1), ∑ q : Fin (h + 1), (((j.val : ℝ) + 1) ^ s / ((q.val : ℝ) + 1) ^ s) *
        ‖((∑ p ∈ Finset.range (a1 + a2 + 1), tripleQH hl a1 a2 p * nativePairKernel hl θ p q1 j.val q.val : ℝ) : ℂ)‖ ≤
        M_pair * ((l1 : ℝ) + 1) ^ (s + 6) * ((l2 : ℝ) + 1) ^ (s + 5) * ((p1 : ℝ) + 1) ^ (s + 2) * θ ^ (-(s + 4 : ℤ))) ∧
      (∀ q : Fin (h + 1), ∑ j : Fin (h + 1), (((j.val : ℝ) + 1) ^ s / ((q.val : ℝ) + 1) ^ s) *
        ‖((∑ p ∈ Finset.range (a1 + a2 + 1), tripleQH hl a1 a2 p * nativePairKernel hl θ p q1 j.val q.val : ℝ) : ℂ)‖ ≤
        M_pair * ((l1 : ℝ) + 1) ^ (s + 6) * ((l2 : ℝ) + 1) ^ (s + 5) * ((p1 : ℝ) + 1) ^ (s + 2) * θ ^ (-(s + 4 : ℤ))) := by
    intro a1 a2 l1 l2 q1 p1 ha1 ha2 hq1
    have hθz := zpow_nonneg hθpos.le (-(s + 4 : ℤ))
    have hs := b6_hpair_sum hl s h a1 a2 l1 l2
      (fun p j q => ((nativePairKernel hl θ p q1 j q : ℝ) : ℂ))
      (4 * (qHermiteConst lam) ^ 2 * ((p1 : ℝ) + 1) ^ (s + 2) * θ ^ (-(s + 4 : ℤ))) (by positivity) ha1 ha2 (fun p => by
        have h1 := nativePairKernel_weighted_schur hl s h p q1 hθpos.le
        have hq_le := pow_le_pow_left₀ (by positivity) hq1 (s + 2)
        have hC : 4 * (qHermiteConst lam) ^ 2 * ((p : ℝ) + 1) ^ (s + 4) * ((q1 : ℝ) + 1) ^ (s + 2) ≤
            4 * (qHermiteConst lam) ^ 2 * ((p1 : ℝ) + 1) ^ (s + 2) * θ ^ (-(s + 4 : ℤ)) * ((p : ℝ) + 1) ^ (s + 4) := by
          have := mul_le_mul (mul_le_mul_of_nonneg_left hq_le (by positivity : 0 ≤ 4 * (qHermiteConst lam) ^ 2 * ((p : ℝ) + 1) ^ (s + 4))) hθ1' zero_le_one (by positivity)
          exact (le_of_eq (by ring)).trans (this.trans_eq (by ring))
        exact ⟨fun j => (h1.1 j).trans hC, fun q => (h1.2 q).trans hC⟩)
    have hM : 4 * (qHermiteConst lam) ^ 2 * ((p1 : ℝ) + 1) ^ (s + 2) * θ ^ (-(s + 4 : ℤ)) * qHermiteConst lam *
        ((l1 : ℝ) + 1) ^ (s + 6) * ((l2 : ℝ) + 1) ^ (s + 5) ≤
        M_pair * ((l1 : ℝ) + 1) ^ (s + 6) * ((l2 : ℝ) + 1) ^ (s + 5) * ((p1 : ℝ) + 1) ^ (s + 2) * θ ^ (-(s + 4 : ℤ)) := by
      have hle : 4 * (qHermiteConst lam) ^ 3 ≤ M_pair := le_max_right _ _
      have := mul_le_mul_of_nonneg_right hle (by positivity : 0 ≤ ((l1 : ℝ) + 1) ^ (s + 6) * ((l2 : ℝ) + 1) ^ (s + 5) * ((p1 : ℝ) + 1) ^ (s + 2) * θ ^ (-(s + 4 : ℤ)))
      exact (le_of_eq (by ring)).trans (this.trans_eq (by ring))
    exact ⟨fun j => by simpa only [Complex.ofReal_sum, Complex.ofReal_mul] using (hs.1 j).trans hM,
           fun q => by simpa only [Complex.ofReal_sum, Complex.ofReal_mul] using (hs.2 q).trans hM⟩
  have hslotD : ∀ (a1 a2 l1 l2 q1 p1 : ℕ), ((a1 : ℝ) + 1) ≤ (l1 : ℝ) + 1 → ((a2 : ℝ) + 1) ≤ (l2 : ℝ) + 1 →
      ((q1 : ℝ) + 1) ≤ (p1 : ℝ) + 1 →
      (∀ j : Fin (h + 1), ∑ q : Fin (h + 1), (((j.val : ℝ) + 1) ^ s / ((q.val : ℝ) + 1) ^ s) *
        ‖((∑ p ∈ Finset.range (a1 + a2 + 1), tripleQH hl a1 a2 p *
            ∑ α : Fin J₀, pmPairKernel hl hJ₀ τ b α p j.val q.val * cellProbAvg hl hJ₀ α (orthoQHermite lam q1) : ℝ) : ℂ) -
         ((∑ p ∈ Finset.range (a1 + a2 + 1), tripleQH hl a1 a2 p * nativePairKernel hl θ p q1 j.val q.val : ℝ) : ℂ)‖ ≤
        D_pair * ((l1 : ℝ) + 1) ^ (s + 6) * ((l2 : ℝ) + 1) ^ (s + 5) * ((p1 : ℝ) + 1) ^ 3 * θ ^ (-(s + 6 : ℤ)) * (coarseMeshDiam hl hJ₀ ^ 2 + τ⁻¹)) ∧
      (∀ q : Fin (h + 1), ∑ j : Fin (h + 1), (((j.val : ℝ) + 1) ^ s / ((q.val : ℝ) + 1) ^ s) *
        ‖((∑ p ∈ Finset.range (a1 + a2 + 1), tripleQH hl a1 a2 p *
            ∑ α : Fin J₀, pmPairKernel hl hJ₀ τ b α p j.val q.val * cellProbAvg hl hJ₀ α (orthoQHermite lam q1) : ℝ) : ℂ) -
         ((∑ p ∈ Finset.range (a1 + a2 + 1), tripleQH hl a1 a2 p * nativePairKernel hl θ p q1 j.val q.val : ℝ) : ℂ)‖ ≤
        D_pair * ((l1 : ℝ) + 1) ^ (s + 6) * ((l2 : ℝ) + 1) ^ (s + 5) * ((p1 : ℝ) + 1) ^ 3 * θ ^ (-(s + 6 : ℤ)) * (coarseMeshDiam hl hJ₀ ^ 2 + τ⁻¹)) := by
    intro a1 a2 l1 l2 q1 p1 ha1 ha2 hq1
    have hθz := zpow_nonneg hθpos.le (-(s + 6 : ℤ))
    have hs := b6_hpair_sum hl s h a1 a2 l1 l2
      (fun p j q => (((∑ α : Fin J₀, pmPairKernel hl hJ₀ τ b α p j q * cellProbAvg hl hJ₀ α (orthoQHermite lam q1)) -
        nativePairKernel hl θ p q1 j q : ℝ) : ℂ))
      (Cp2 * ((p1 : ℝ) + 1) ^ 3 * θ ^ (-(s + 6 : ℤ)) * (coarseMeshDiam hl hJ₀ ^ 2 + τ⁻¹)) (by positivity) ha1 ha2 (fun p => by
        have h1 := hpmPairSub p q1
        have hq_le := pow_le_pow_left₀ (by positivity) hq1 3
        have hC : Cp2 * ((p : ℝ) + 1) ^ (s + 4) * ((q1 : ℝ) + 1) ^ 3 * θ ^ (-(s + 6 : ℤ)) * (coarseMeshDiam hl hJ₀ ^ 2 + τ⁻¹) ≤
            Cp2 * ((p1 : ℝ) + 1) ^ 3 * θ ^ (-(s + 6 : ℤ)) * (coarseMeshDiam hl hJ₀ ^ 2 + τ⁻¹) * ((p : ℝ) + 1) ^ (s + 4) := by
          have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq_le (by positivity : 0 ≤ Cp2 * ((p : ℝ) + 1) ^ (s + 4))) (by positivity : 0 ≤ θ ^ (-(s + 6 : ℤ)) * (coarseMeshDiam hl hJ₀ ^ 2 + τ⁻¹))
          exact (le_of_eq (by ring)).trans (this.trans_eq (by ring))
        exact ⟨fun j => (h1.1 j).trans hC, fun q => (h1.2 q).trans hC⟩)
    have hD_eq : Cp2 * ((p1 : ℝ) + 1) ^ 3 * θ ^ (-(s + 6 : ℤ)) * (coarseMeshDiam hl hJ₀ ^ 2 + τ⁻¹) * qHermiteConst lam *
        ((l1 : ℝ) + 1) ^ (s + 6) * ((l2 : ℝ) + 1) ^ (s + 5) =
        D_pair * ((l1 : ℝ) + 1) ^ (s + 6) * ((l2 : ℝ) + 1) ^ (s + 5) * ((p1 : ℝ) + 1) ^ 3 * θ ^ (-(s + 6 : ℤ)) * (coarseMeshDiam hl hJ₀ ^ 2 + τ⁻¹) := by
      dsimp only [D_pair]; ring
    have hsub_eq : ∀ j q : ℕ,
        ((∑ p ∈ Finset.range (a1 + a2 + 1), tripleQH hl a1 a2 p *
            ∑ α : Fin J₀, pmPairKernel hl hJ₀ τ b α p j q * cellProbAvg hl hJ₀ α (orthoQHermite lam q1) : ℝ) : ℂ) -
        ((∑ p ∈ Finset.range (a1 + a2 + 1), tripleQH hl a1 a2 p * nativePairKernel hl θ p q1 j q : ℝ) : ℂ) =
        ∑ p ∈ Finset.range (a1 + a2 + 1), (tripleQH hl a1 a2 p : ℂ) *
          (((∑ α : Fin J₀, pmPairKernel hl hJ₀ τ b α p j q * cellProbAvg hl hJ₀ α (orthoQHermite lam q1)) -
            nativePairKernel hl θ p q1 j q : ℝ) : ℂ) := fun j q => by
      simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_sub]
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun p _ => by ring
    exact ⟨fun j => by simp_rw [hsub_eq]; exact (hs.1 j).trans_eq hD_eq,
           fun q => by simp_rw [hsub_eq]; exact (hs.2 q).trans_eq hD_eq⟩
  have hrk1_pair := fun (r1 r2 l1 l2 q1 q2 p1 p2 : ℕ) =>
    b6_hrk1_pair hl s h hJ₀ hτ hb hθ1 hCc1s_pos hCc10_pos hC2s_pos hC20_pos
      hpmCell_s hpmCell_0 hpmCellSub_s hpmCellSub_0 r1 r2 l1 l2 q1 q2 p1 p2
  have hA_bd : ∀ i : Fin 4,
      (∀ j : Fin (h + 1), ∑ q : Fin (h + 1), (((j.val : ℝ) + 1) ^ s / ((q.val : ℝ) + 1) ^ s) * ‖A1d i j.val q.val‖ ≤ M1d i) ∧
      (∀ q : Fin (h + 1), ∑ j : Fin (h + 1), (((j.val : ℝ) + 1) ^ s / ((q.val : ℝ) + 1) ^ s) * ‖A1d i j.val q.val‖ ≤ M1d i) := by
    intro i; fin_cases i
    · exact hslotA (r 0) (r' 0) (l 0) (l' 0) (qs 0) (ps 0) (hrl 0) (hr'l 0) (hqp 0)
    · exact (hrk1_pair (r 1) (r' 1) (l 1) (l' 1) (qs 1) (qs 4) (ps 1) (ps 4) (hrl 1) (hr'l 1) (hqp 1) (hqp 4)).1
    · exact (hrk1_pair (r 2) (r' 2) (l 2) (l' 2) (qs 2) (qs 5) (ps 2) (ps 5) (hrl 2) (hr'l 2) (hqp 2) (hqp 5)).1
    · exact hslotA (r 3) (r' 3) (l 3) (l' 3) (qs 3) (ps 3) (hrl 3) (hr'l 3) (hqp 3)
  have hB_bd : ∀ i : Fin 4,
      (∀ j : Fin (h + 1), ∑ q : Fin (h + 1), (((j.val : ℝ) + 1) ^ s / ((q.val : ℝ) + 1) ^ s) * ‖B1d i j.val q.val‖ ≤ M1d i) ∧
      (∀ q : Fin (h + 1), ∑ j : Fin (h + 1), (((j.val : ℝ) + 1) ^ s / ((q.val : ℝ) + 1) ^ s) * ‖B1d i j.val q.val‖ ≤ M1d i) := by
    intro i; fin_cases i
    · exact hslotB (r 0) (r' 0) (l 0) (l' 0) (qs 0) (ps 0) (hrl 0) (hr'l 0) (hqp 0)
    · exact (hrk1_pair (r 1) (r' 1) (l 1) (l' 1) (qs 1) (qs 4) (ps 1) (ps 4) (hrl 1) (hr'l 1) (hqp 1) (hqp 4)).2.1
    · exact (hrk1_pair (r 2) (r' 2) (l 2) (l' 2) (qs 2) (qs 5) (ps 2) (ps 5) (hrl 2) (hr'l 2) (hqp 2) (hqp 5)).2.1
    · exact hslotB (r 3) (r' 3) (l 3) (l' 3) (qs 3) (ps 3) (hrl 3) (hr'l 3) (hqp 3)
  have hD_bd : ∀ i : Fin 4,
      (∀ j : Fin (h + 1), ∑ q : Fin (h + 1), (((j.val : ℝ) + 1) ^ s / ((q.val : ℝ) + 1) ^ s) * ‖A1d i j.val q.val - B1d i j.val q.val‖ ≤ D1d i) ∧
      (∀ q : Fin (h + 1), ∑ j : Fin (h + 1), (((j.val : ℝ) + 1) ^ s / ((q.val : ℝ) + 1) ^ s) * ‖A1d i j.val q.val - B1d i j.val q.val‖ ≤ D1d i) := by
    intro i; fin_cases i
    · exact hslotD (r 0) (r' 0) (l 0) (l' 0) (qs 0) (ps 0) (hrl 0) (hr'l 0) (hqp 0)
    · exact (hrk1_pair (r 1) (r' 1) (l 1) (l' 1) (qs 1) (qs 4) (ps 1) (ps 4) (hrl 1) (hr'l 1) (hqp 1) (hqp 4)).2.2
    · exact (hrk1_pair (r 2) (r' 2) (l 2) (l' 2) (qs 2) (qs 5) (ps 2) (ps 5) (hrl 2) (hr'l 2) (hqp 2) (hqp 5)).2.2
    · exact hslotD (r 3) (r' 3) (l 3) (l' 3) (qs 3) (ps 3) (hrl 3) (hr'l 3) (hqp 3)
  have hM1d_nn : ∀ i : Fin 4, 0 ≤ M1d i := fun i => by
    fin_cases i <;> (dsimp only [M1d]; have := zpow_nonneg hθpos.le (-(s + 4 : ℤ)); positivity)
  have hD1d_nn : ∀ i : Fin 4, 0 ≤ D1d i := fun i => by
    fin_cases i <;> (dsimp only [D1d]; have := zpow_nonneg hθpos.le (-(s + 6 : ℤ)); positivity)
  have htens := tensor4_sub_hs_op_bound s h A1d B1d M1d D1d hM1d_nn hD1d_nn hA_bd hB_bd hD_bd ξ
  have hprod_eq : ∀ m n : HeadIdx4 h,
      ((∏ i : Fin 4, pmB6Factor hl hJ₀ τ b r r' qs m n i : ℝ) : ℂ) -
      ((∏ i : Fin 4, nativeB6Factor hl (τ * b) r r' qs m n i : ℝ) : ℂ) =
      (∏ i : Fin 4, A1d i (m.val i) (n.val i)) - (∏ i : Fin 4, B1d i (m.val i) (n.val i)) := fun m n => by
    simp only [Fin.prod_univ_four, Complex.ofReal_mul, pmB6Factor, nativeB6Factor, A1d, B1d, θ]
  simp_rw [hprod_eq]
  refine htens.trans (mul_le_mul_of_nonneg_right
    (b6_sum4_bound s l l' ps M_pair M_rk1 D_pair D_rk1 θ (coarseMeshDiam hl hJ₀ ^ 2 + τ⁻¹)
      hMpair_pos.le hMrk1_pos.le hDpair_pos.le hDrk1_pos.le hθpos (by positivity))
    (hsNorm_nonneg s ξ))

set_option maxHeartbeats 400000 in
/-- Hoisted norm-summability of `tCont` for `b6_M6_cont_eq_tsum`. -/
private theorem b6_tCont_summable {lam : ℝ} (hl : 0 < lam) (h : ℕ)
    {J₀ : ℕ} (hJ₀ : 0 < J₀) {τ b : ℝ} (hτ0 : 0 ≤ τ) (hb : 0 < b) (m n : HeadIdx4 h)
    (α : Fin 6 → Fin J₀) :
    let cG4 := nativeG4_chebRep hl
    let box4 (q : Fin 4 → ℕ) : Finset (Fin 4 → ℕ) := Fintype.piFinset fun i => Finset.range (q i + 1)
    Summable (fun p : (Fin 4 → ℕ) × (Fin 4 → ℕ) =>
      ‖cG4.coeff p.1 * cG4.coeff p.2 *
        ∑ r ∈ box4 p.1, ∑ r' ∈ box4 p.2,
          (∏ i : Fin 4, chebToQHCoeff hl (p.1 i) (r i)) *
          (∏ j : Fin 4, chebToQHCoeff hl (p.2 j) (r' j)) *
          ∏ k : Fin 6, sixVarContFactor hl hJ₀ τ b α r r' m n k‖) := by
  intro cG4 box4
  have hBq : 0 < qHermiteConst lam := qHermiteConst_pos hl
  let M_fac : ℝ := 2 * (qHermiteConst lam) ^ 4 + 1
  have hMfac_pos : 0 < M_fac := by dsimp only [M_fac]; positivity
  have hBq1 : 1 ≤ qHermiteConst lam := by
    have h1 := orthoQHermite_abs_le hl 0 (show (0 : ℝ) ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) from
      ⟨by linarith [(bohr_raw_radius_lt_wall hl).1], by linarith [(bohr_raw_radius_lt_wall hl).1]⟩)
    simp only [orthoQHermite_zero, abs_one, Nat.cast_zero, zero_add, mul_one] at h1; exact h1
  have hS1 : Summable (fun l : Fin 4 → ℕ => |cG4.coeff l| * ∏ i : Fin 4, ((l i : ℝ) + 1) ^ 6) :=
    chebRep_summable_poly hl cG4 6
  have hC_prod : Summable (fun p : (Fin 4 → ℕ) × (Fin 4 → ℕ) =>
      (M_fac ^ 6 * ((h : ℝ) + 1) ^ 22 * (J₀ : ℝ)⁻¹ ^ 6) *
      ((|cG4.coeff p.1| * ∏ i : Fin 4, ((p.1 i : ℝ) + 1) ^ 6) *
       (|cG4.coeff p.2| * ∏ j : Fin 4, ((p.2 j : ℝ) + 1) ^ 6))) :=
    (hS1.mul_of_nonneg hS1 (fun _ => by positivity) (fun _ => by positivity)).mul_left _
  refine hC_prod.of_nonneg_of_le (fun _ => norm_nonneg _) fun ⟨l, l'⟩ => ?_
  rw [Real.norm_eq_abs, abs_mul]
  have hhm : ∀ (idx : HeadIdx4 h) (i : Fin 4), ((idx.val i : ℝ) + 1) ≤ (h : ℝ) + 1 := fun idx i => by
    have hi : idx.val i ≤ h :=
      (Finset.single_le_sum (f := fun k => idx.val k) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans
        (by simpa [Fin.sum_univ_four] using mem_headIdx4Finset_iff.mp idx.property)
    exact_mod_cast Nat.add_le_add_right hi 1
  have hJ₀inv : 0 ≤ (J₀ : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg J₀)
  have hbox : |∑ r ∈ box4 l, ∑ r' ∈ box4 l', (∏ i, chebToQHCoeff hl (l i) (r i)) *
        (∏ j, chebToQHCoeff hl (l' j) (r' j)) * ∏ k : Fin 6, sixVarContFactor hl hJ₀ τ b α r r' m n k| ≤
      M_fac ^ 6 * ((h : ℝ) + 1) ^ 22 * (J₀ : ℝ)⁻¹ ^ 6 *
        (∏ i : Fin 4, ((l i : ℝ) + 1) ^ 6) * (∏ j : Fin 4, ((l' j : ℝ) + 1) ^ 6) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ r ∈ box4 l, |∑ r' ∈ box4 l', _|
        ≤ ∑ r ∈ box4 l, ∑ r' ∈ box4 l', |(∏ i, chebToQHCoeff hl (l i) (r i)) *
            (∏ j, chebToQHCoeff hl (l' j) (r' j)) * ∏ k, sixVarContFactor hl hJ₀ τ b α r r' m n k| :=
          Finset.sum_le_sum fun r _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _r ∈ box4 l, ∑ _r' ∈ box4 l',
            (M_fac ^ 6 * ((h : ℝ) + 1) ^ 22 * (J₀ : ℝ)⁻¹ ^ 6 *
              (∏ i : Fin 4, ((l i : ℝ) + 1) ^ 5) * (∏ j : Fin 4, ((l' j : ℝ) + 1) ^ 5)) := by
          refine Finset.sum_le_sum fun r hr => Finset.sum_le_sum fun r' hr' => ?_
          have hrl : ∀ i : Fin 4, ((r i : ℝ) + 1) ≤ (l i : ℝ) + 1 := fun i => by
            exact_mod_cast Nat.add_le_add_right (Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp hr i))) 1
          have hr'l : ∀ j : Fin 4, ((r' j : ℝ) + 1) ≤ (l' j : ℝ) + 1 := fun j => by
            exact_mod_cast Nat.add_le_add_right (Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp hr' j))) 1
          rw [abs_mul, abs_mul, Finset.abs_prod, Finset.abs_prod, Finset.abs_prod]
          have hc1 : (∏ i, |chebToQHCoeff hl (l i) (r i)|) ≤ 1 :=
            Finset.prod_le_one (fun _ _ => abs_nonneg _) fun i _ => chebToQHCoeff_abs_le_one hl (l i) (r i)
          have hc2 : (∏ j, |chebToQHCoeff hl (l' j) (r' j)|) ≤ 1 :=
            Finset.prod_le_one (fun _ _ => abs_nonneg _) fun j _ => chebToQHCoeff_abs_le_one hl (l' j) (r' j)
          have hBq2 : 2 * (qHermiteConst lam) ^ 2 ≤ M_fac := by
            have : (qHermiteConst lam) ^ 2 ≤ (qHermiteConst lam) ^ 4 := pow_le_pow_right₀ hBq1 (by omega)
            dsimp only [M_fac]; linarith
          have hBq4 : 2 * (qHermiteConst lam) ^ 4 ≤ M_fac := by dsimp only [M_fac]; linarith
          have hs_le : ∀ (β : Fin J₀) (a1 b1 m1 : ℕ), ((a1 : ℝ) + 1) ≤ (b1 : ℝ) + 1 → ((m1 : ℝ) + 1) ≤ (h : ℝ) + 1 →
              |pmCellCoeff hl hJ₀ τ b β a1 m1| ≤ M_fac * ((b1 : ℝ) + 1) ^ 5 * ((h : ℝ) + 1) ^ 2 * (J₀ : ℝ)⁻¹ := fun β a1 b1 m1 hab hm1 =>
            (pmCellCoeff_abs_le hl hJ₀ hτ0 hb β a1 m1).trans (by
              have h3 : ((a1 : ℝ) + 1) ^ 3 ≤ ((b1 : ℝ) + 1) ^ 5 :=
                (pow_le_pow_left₀ (by positivity) hab 3).trans (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) b1]) (by omega))
              have hm2 : ((m1 : ℝ) + 1) ^ 2 ≤ ((h : ℝ) + 1) ^ 2 := pow_le_pow_left₀ (by positivity) hm1 2
              exact mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul hBq2 h3 (by positivity) hMfac_pos.le) hm2 (by positivity) (by positivity)) hJ₀inv)
          have hp_le : ∀ (β : Fin J₀) (a1 a2 b1 b2 m1 n1 : ℕ),
              ((a1 : ℝ) + 1) ≤ (b1 : ℝ) + 1 → ((a2 : ℝ) + 1) ≤ (b2 : ℝ) + 1 →
              ((m1 : ℝ) + 1) ≤ (h : ℝ) + 1 → ((n1 : ℝ) + 1) ≤ (h : ℝ) + 1 →
              |∑ p ∈ Finset.range (a1 + a2 + 1), tripleQH hl a1 a2 p * pmPairKernel hl hJ₀ τ b β p m1 n1| ≤
                M_fac * ((b1 : ℝ) + 1) ^ 5 * ((b2 : ℝ) + 1) ^ 5 * ((h : ℝ) + 1) ^ 7 * (J₀ : ℝ)⁻¹ := by
            intro β a1 a2 b1 b2 m1 n1 ha1 ha2 hm1 hn1
            have hcard_le : ((a1 + a2 + 1 : ℕ) : ℝ) ≤ ((b1 : ℝ) + 1) * ((b2 : ℝ) + 1) := by
              have hnat : a1 + a2 + 1 ≤ (a1 + 1) * (a2 + 1) := by nlinarith
              have h1 : ((a1 + a2 + 1 : ℕ) : ℝ) ≤ ((a1 : ℝ) + 1) * ((a2 : ℝ) + 1) := by exact_mod_cast hnat
              exact h1.trans (mul_le_mul ha1 ha2 (by positivity) (by positivity))
            refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
            calc ∑ p ∈ Finset.range (a1 + a2 + 1), |tripleQH hl a1 a2 p * pmPairKernel hl hJ₀ τ b β p m1 n1|
                ≤ ∑ _p ∈ Finset.range (a1 + a2 + 1),
                    ((2 * (qHermiteConst lam) ^ 4) * ((b1 : ℝ) + 1) ^ 4 * ((b2 : ℝ) + 1) ^ 3 * ((h : ℝ) + 1) ^ 7 * (J₀ : ℝ)⁻¹) := by
                  refine Finset.sum_le_sum fun p hp => ?_
                  have hpl : ((p : ℝ) + 1) ≤ ((b1 : ℝ) + 1) * ((b2 : ℝ) + 1) :=
                    (show ((p : ℝ) + 1) ≤ ((a1 + a2 + 1 : ℕ) : ℝ) by
                      exact_mod_cast Nat.add_le_add_right (Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)) 1).trans hcard_le
                  rw [abs_mul]
                  have h1 := (tripleQH_abs_le hl a1 a2 p).trans (mul_le_mul_of_nonneg_left ha1 hBq.le)
                  have h2 := pmPairKernel_abs_le hl hJ₀ hτ0 hb β p m1 n1
                  have hp3 : ((p : ℝ) + 1) ^ 3 ≤ (((b1 : ℝ) + 1) * ((b2 : ℝ) + 1)) ^ 3 := pow_le_pow_left₀ (by positivity) hpl 3
                  have hm4 : ((m1 : ℝ) + 1) ^ 4 ≤ ((h : ℝ) + 1) ^ 4 := pow_le_pow_left₀ (by positivity) hm1 4
                  have hn3 : ((n1 : ℝ) + 1) ^ 3 ≤ ((h : ℝ) + 1) ^ 3 := pow_le_pow_left₀ (by positivity) hn1 3
                  have h2' : |pmPairKernel hl hJ₀ τ b β p m1 n1| ≤
                      2 * (qHermiteConst lam) ^ 3 * (((b1 : ℝ) + 1) * ((b2 : ℝ) + 1)) ^ 3 * ((h : ℝ) + 1) ^ 4 * ((h : ℝ) + 1) ^ 3 * (J₀ : ℝ)⁻¹ :=
                    h2.trans (mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hp3 (by positivity)) hm4 (by positivity) (by positivity)) hn3 (by positivity) (by positivity)) hJ₀inv)
                  exact (mul_le_mul h1 h2' (abs_nonneg _) (by positivity)).trans_eq (by
                    rw [mul_pow]; generalize ((b1 : ℝ) + 1) = B1; generalize ((b2 : ℝ) + 1) = B2; generalize ((h : ℝ) + 1) = H1; ring)
              _ = ((a1 + a2 + 1 : ℕ) : ℝ) * ((2 * (qHermiteConst lam) ^ 4) * ((b1 : ℝ) + 1) ^ 4 * ((b2 : ℝ) + 1) ^ 3 * ((h : ℝ) + 1) ^ 7 * (J₀ : ℝ)⁻¹) := by
                  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
              _ ≤ (((b1 : ℝ) + 1) * ((b2 : ℝ) + 1)) * (M_fac * ((b1 : ℝ) + 1) ^ 4 * ((b2 : ℝ) + 1) ^ 4 * ((h : ℝ) + 1) ^ 7 * (J₀ : ℝ)⁻¹) := by
                  have hb34 : ((b2 : ℝ) + 1) ^ 3 ≤ ((b2 : ℝ) + 1) ^ 4 :=
                    pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) b2]) (by omega)
                  have hrhs : (2 * (qHermiteConst lam) ^ 4) * ((b1 : ℝ) + 1) ^ 4 * ((b2 : ℝ) + 1) ^ 3 * ((h : ℝ) + 1) ^ 7 * (J₀ : ℝ)⁻¹ ≤
                      M_fac * ((b1 : ℝ) + 1) ^ 4 * ((b2 : ℝ) + 1) ^ 4 * ((h : ℝ) + 1) ^ 7 * (J₀ : ℝ)⁻¹ :=
                    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_right hBq4 (by positivity)) hb34 (by positivity) (by positivity)) (by positivity)) hJ₀inv
                  exact mul_le_mul hcard_le hrhs (by positivity) (by positivity)
              _ = M_fac * ((b1 : ℝ) + 1) ^ 5 * ((b2 : ℝ) + 1) ^ 5 * ((h : ℝ) + 1) ^ 7 * (J₀ : ℝ)⁻¹ := by
                  generalize ((b1 : ℝ) + 1) = B1; generalize ((b2 : ℝ) + 1) = B2; generalize ((h : ℝ) + 1) = H1; ring
          have h6 : (∏ k : Fin 6, |sixVarContFactor hl hJ₀ τ b α r r' m n k|) ≤
              M_fac ^ 6 * ((h : ℝ) + 1) ^ 22 * (J₀ : ℝ)⁻¹ ^ 6 *
                (∏ i : Fin 4, ((l i : ℝ) + 1) ^ 5) * (∏ j : Fin 4, ((l' j : ℝ) + 1) ^ 5) := by
            rw [Fin.prod_univ_six, Fin.prod_univ_four, Fin.prod_univ_four]
            have h0 := hp_le (α 0) (r 0) (r' 0) (l 0) (l' 0) (m.val 0) (n.val 0) (hrl 0) (hr'l 0) (hhm m 0) (hhm n 0)
            have h1 := hs_le (α 1) (r 1) (l 1) (m.val 1) (hrl 1) (hhm m 1)
            have h2 := hs_le (α 2) (r 2) (l 2) (m.val 2) (hrl 2) (hhm m 2)
            have h3 := hp_le (α 3) (r 3) (r' 3) (l 3) (l' 3) (m.val 3) (n.val 3) (hrl 3) (hr'l 3) (hhm m 3) (hhm n 3)
            have h4 := hs_le (α 4) (r' 1) (l' 1) (n.val 1) (hr'l 1) (hhm n 1)
            have h5 := hs_le (α 5) (r' 2) (l' 2) (n.val 2) (hr'l 2) (hhm n 2)
            dsimp only [sixVarContFactor]
            have hm01 := mul_le_mul h0 h1 (abs_nonneg _) (by positivity)
            have hm02 := mul_le_mul hm01 h2 (abs_nonneg _) (by positivity)
            have hm03 := mul_le_mul hm02 h3 (abs_nonneg _) (by positivity)
            have hm04 := mul_le_mul hm03 h4 (abs_nonneg _) (by positivity)
            have hm05 := mul_le_mul hm04 h5 (abs_nonneg _) (by positivity)
            exact hm05.trans_eq (by
              generalize ((h : ℝ) + 1) = H1
              generalize ((l 0 : ℝ) + 1) = L0; generalize ((l 1 : ℝ) + 1) = L1
              generalize ((l 2 : ℝ) + 1) = L2; generalize ((l 3 : ℝ) + 1) = L3
              generalize ((l' 0 : ℝ) + 1) = R0; generalize ((l' 1 : ℝ) + 1) = R1
              generalize ((l' 2 : ℝ) + 1) = R2; generalize ((l' 3 : ℝ) + 1) = R3; ring)
          calc _ ≤ (1 * 1) * (M_fac ^ 6 * ((h : ℝ) + 1) ^ 22 * (J₀ : ℝ)⁻¹ ^ 6 *
                  (∏ i, ((l i : ℝ) + 1) ^ 5) * (∏ j, ((l' j : ℝ) + 1) ^ 5)) :=
                mul_le_mul (mul_le_mul hc1 hc2 (by positivity) zero_le_one) h6 (by positivity) (by norm_num)
            _ = _ := by rw [one_mul, one_mul]
      _ = ((box4 l).card : ℝ) * ((box4 l').card : ℝ) * (M_fac ^ 6 * ((h : ℝ) + 1) ^ 22 * (J₀ : ℝ)⁻¹ ^ 6 *
            (∏ i, ((l i : ℝ) + 1) ^ 5) * (∏ j, ((l' j : ℝ) + 1) ^ 5)) := by
          simp only [Finset.sum_const, nsmul_eq_mul]; generalize ((h : ℝ) + 1) = H1; ring
      _ = _ := by
          have hc4 : ∀ q : Fin 4 → ℕ, ((box4 q).card : ℝ) = ∏ i : Fin 4, ((q i : ℝ) + 1) := fun q => by
            dsimp only [box4]; rw [Fintype.card_piFinset]; push_cast; exact Finset.prod_congr rfl fun i _ => by simp
          rw [hc4 l, hc4 l']
          have hm1 : (∏ i : Fin 4, ((l i : ℝ) + 1)) * (∏ i : Fin 4, ((l i : ℝ) + 1) ^ 5) = ∏ i : Fin 4, ((l i : ℝ) + 1) ^ 6 := by
            rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun i _ => by ring
          have hm2 : (∏ j : Fin 4, ((l' j : ℝ) + 1)) * (∏ j : Fin 4, ((l' j : ℝ) + 1) ^ 5) = ∏ j : Fin 4, ((l' j : ℝ) + 1) ^ 6 := by
            rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun j _ => by ring
          calc _ = M_fac ^ 6 * ((h : ℝ) + 1) ^ 22 * (J₀ : ℝ)⁻¹ ^ 6 *
                    ((∏ i, ((l i : ℝ) + 1)) * (∏ i, ((l i : ℝ) + 1) ^ 5)) *
                    ((∏ j, ((l' j : ℝ) + 1)) * (∏ j, ((l' j : ℝ) + 1) ^ 5)) := by
                  generalize ((h : ℝ) + 1) = H1; ring
            _ = _ := by rw [hm1, hm2]
  calc |cG4.coeff l * cG4.coeff l'| * _ ≤ (|cG4.coeff l| * |cG4.coeff l'|) *
        (M_fac ^ 6 * ((h : ℝ) + 1) ^ 22 * (J₀ : ℝ)⁻¹ ^ 6 * (∏ i, ((l i : ℝ) + 1) ^ 6) * (∏ j, ((l' j : ℝ) + 1) ^ 6)) := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left hbox (by positivity)
    _ = _ := by generalize ((h : ℝ) + 1) = H1; ring

set_option maxHeartbeats 400000 in
/-- Hoisted continuous-entry `tsum` expansion for `M6_cont` in `sixTerms_B_k6_sub_native_hs_le`. -/
private theorem b6_M6_cont_eq_tsum {lam : ℝ} (hl : 0 < lam) (s h : ℕ)
    {J₀ : ℕ} (hJ₀ : 0 < J₀) {τ b : ℝ} (hτ0 : 0 ≤ τ) (hb : 0 < b) (m n : HeadIdx4 h) :
    let cG4 := nativeG4_chebRep hl
    let cB6 := nativeB6Fun_chebRep hl
    let box4 (q : Fin 4 → ℕ) : Finset (Fin 4 → ℕ) := Fintype.piFinset fun i => Finset.range (q i + 1)
    let box6 (q : Fin 6 → ℕ) : Finset (Fin 6 → ℕ) := Fintype.piFinset fun i => Finset.range (q i + 1)
    let tCont (α : Fin 6 → Fin J₀) (p : (Fin 4 → ℕ) × (Fin 4 → ℕ)) : ℝ :=
      cG4.coeff p.1 * cG4.coeff p.2 *
        ∑ r ∈ box4 p.1, ∑ r' ∈ box4 p.2,
          (∏ i : Fin 4, chebToQHCoeff hl (p.1 i) (r i)) *
          (∏ j : Fin 4, chebToQHCoeff hl (p.2 j) (r' j)) *
          ∏ k : Fin 6, sixVarContFactor hl hJ₀ τ b α r r' m n k
    let termPM (t : (Fin 4 → ℕ) × (Fin 4 → ℕ) × (Fin 6 → ℕ)) : ℝ :=
      (16 * cG4.coeff t.1 * cG4.coeff t.2.1 * cB6.coeff t.2.2) *
        ∑ r ∈ box4 t.1, ∑ r' ∈ box4 t.2.1, ∑ qs ∈ box6 t.2.2,
          (∏ i : Fin 4, chebToQHCoeff hl (t.1 i) (r i)) * (∏ j : Fin 4, chebToQHCoeff hl (t.2.1 j) (r' j)) *
          (∏ k : Fin 6, chebToQHCoeff hl (t.2.2 k) (qs k)) * ∏ i : Fin 4, pmB6Factor hl hJ₀ τ b r r' qs m n i
    Summable termPM ∧
      (16 * ∑ α : Fin 6 → Fin J₀, nativeCumulantCellAvg hl hJ₀ 6 (fun j => α (b6Perm j)) * ((∑' p, tCont α p : ℝ) : ℂ)) =
        ((∑' t, termPM t : ℝ) : ℂ) := by
  intro cG4 cB6 box4 box6 tCont termPM
  have hBq : 0 < qHermiteConst lam := qHermiteConst_pos hl
  have hsumK : Summable (fun ps : Fin 6 → ℕ => |cB6.coeff ps| * ∏ k : Fin 6, ((ps k : ℝ) + 1) ^ (s + 8)) :=
    chebRep_summable_poly hl cB6 (s + 8)
  let tK (α : Fin 6 → Fin J₀) (ps : Fin 6 → ℕ) : ℝ :=
    cB6.coeff ps * ∑ qs ∈ box6 ps, (∏ k : Fin 6, chebToQHCoeff hl (ps k) (qs k)) *
      ∏ k : Fin 6, cellProbAvg hl hJ₀ (α k) (orthoQHermite lam (qs k))
  have hsum_tK : ∀ α : Fin 6 → Fin J₀, Summable (fun ps => ‖tK α ps‖) := by
    intro α
    refine (hsumK.mul_left ((qHermiteConst lam) ^ 6)).of_nonneg_of_le (fun _ => norm_nonneg _) fun ps => ?_
    rw [Real.norm_eq_abs]; dsimp only [tK]; rw [abs_mul]
    have hbox : |∑ qs ∈ box6 ps, (∏ k, chebToQHCoeff hl (ps k) (qs k)) * ∏ k, cellProbAvg hl hJ₀ (α k) (orthoQHermite lam (qs k))| ≤
        (qHermiteConst lam) ^ 6 * ∏ k : Fin 6, ((ps k : ℝ) + 1) ^ 2 := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ qs ∈ box6 ps, |(∏ k, chebToQHCoeff hl (ps k) (qs k)) * ∏ k, cellProbAvg hl hJ₀ (α k) (orthoQHermite lam (qs k))|
          ≤ ∑ _qs ∈ box6 ps, ((qHermiteConst lam) ^ 6 * ∏ k : Fin 6, ((ps k : ℝ) + 1)) := by
            refine Finset.sum_le_sum fun qs hqs => ?_
            rw [abs_mul, Finset.abs_prod, Finset.abs_prod]
            have h1 : (∏ k, |chebToQHCoeff hl (ps k) (qs k)|) ≤ 1 :=
              Finset.prod_le_one (fun _ _ => abs_nonneg _) fun k _ => chebToQHCoeff_abs_le_one hl (ps k) (qs k)
            have h2 : (∏ k : Fin 6, |cellProbAvg hl hJ₀ (α k) (orthoQHermite lam (qs k))|) ≤
                (qHermiteConst lam) ^ 6 * ∏ k : Fin 6, ((ps k : ℝ) + 1) := by
              calc ∏ k, |cellProbAvg hl hJ₀ (α k) (orthoQHermite lam (qs k))|
                  ≤ ∏ k, (qHermiteConst lam * ((ps k : ℝ) + 1)) :=
                    Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun k _ =>
                      (cellProbAvg_abs_le hl hJ₀ (α k) (by positivity) (orthoQHermite_continuous lam _).aestronglyMeasurable
                        fun x hx => orthoQHermite_abs_le hl _ (coarseCellSet_subset_Icc hl hJ₀ _ hx)).trans
                        (mul_le_mul_of_nonneg_left
                          (by exact_mod_cast Nat.add_le_add_right (Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp hqs k))) 1)
                          hBq.le)
                _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
            exact (mul_le_mul h1 h2 (by positivity) zero_le_one).trans_eq (one_mul _)
        _ = ((box6 ps).card : ℝ) * ((qHermiteConst lam) ^ 6 * ∏ k, ((ps k : ℝ) + 1)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ = (qHermiteConst lam) ^ 6 * ∏ k : Fin 6, ((ps k : ℝ) + 1) ^ 2 := by
            have hc : ((box6 ps).card : ℝ) = ∏ k : Fin 6, ((ps k : ℝ) + 1) := by
              dsimp only [box6]; rw [Fintype.card_piFinset]; push_cast; exact Finset.prod_congr rfl fun k _ => by simp
            rw [hc, ← mul_assoc, mul_comm (∏ k, _), mul_assoc, ← Finset.prod_mul_distrib]
            congr 1; exact Finset.prod_congr rfl fun k _ => (sq _).symm
    calc |cB6.coeff ps| * _ ≤ |cB6.coeff ps| * ((qHermiteConst lam) ^ 6 * ∏ k, ((ps k : ℝ) + 1) ^ 2) :=
          mul_le_mul_of_nonneg_left hbox (abs_nonneg _)
      _ ≤ (qHermiteConst lam) ^ 6 * (|cB6.coeff ps| * ∏ k, ((ps k : ℝ) + 1) ^ (s + 8)) := by
          have hp : (∏ k : Fin 6, ((ps k : ℝ) + 1) ^ 2) ≤ ∏ k : Fin 6, ((ps k : ℝ) + 1) ^ (s + 8) :=
            Finset.prod_le_prod (fun _ _ => by positivity) fun k _ =>
              pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) (ps k)]) (by omega)
          have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp (abs_nonneg (cB6.coeff ps))) (pow_nonneg hBq.le 6)
          exact (le_of_eq (by ring)).trans this
  have hsum_tC_norm : ∀ α : Fin 6 → Fin J₀, Summable (fun p => ‖tCont α p‖) :=
    fun α => b6_tCont_summable hl h hJ₀ hτ0 hb m n α
  let e3 : ((Fin 4 → ℕ) × (Fin 4 → ℕ) × (Fin 6 → ℕ)) ≃ (((Fin 4 → ℕ) × (Fin 4 → ℕ)) × (Fin 6 → ℕ)) :=
    (Equiv.prodAssoc _ _ _).symm
  have hprod_sum : ∀ α : Fin 6 → Fin J₀,
      Summable (fun t : (Fin 4 → ℕ) × (Fin 4 → ℕ) × (Fin 6 → ℕ) => tCont α (t.1, t.2.1) * tK α t.2.2) := fun α => by
    have hp_norm : Summable (fun q : ((Fin 4 → ℕ) × (Fin 4 → ℕ)) × (Fin 6 → ℕ) => ‖tCont α q.1 * tK α q.2‖) :=
      ((hsum_tC_norm α).mul_of_nonneg (hsum_tK α) (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)).congr
        fun _ => (norm_mul _ _).symm
    exact ((Summable.of_norm hp_norm).comp_injective e3.injective).congr fun ⟨_, _, _⟩ => rfl
  have htermPM_eq : ∀ t : (Fin 4 → ℕ) × (Fin 4 → ℕ) × (Fin 6 → ℕ),
      16 * ∑ α : Fin 6 → Fin J₀, tCont α (t.1, t.2.1) * tK α t.2.2 = termPM t := by
    rintro ⟨l, l', ps⟩
    dsimp only [tCont, tK, termPM]
    have hpull_α : ∀ (f : (Fin 6 → Fin J₀) → (Fin 4 → ℕ) → (Fin 4 → ℕ) → (Fin 6 → ℕ) → ℝ),
        (∑ α : Fin 6 → Fin J₀, ∑ r ∈ box4 l, ∑ r' ∈ box4 l', ∑ qs ∈ box6 ps, f α r r' qs) =
        ∑ r ∈ box4 l, ∑ r' ∈ box4 l', ∑ qs ∈ box6 ps, ∑ α : Fin 6 → Fin J₀, f α r r' qs := fun f => by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r' _ => Finset.sum_comm
    have hexp_α : ∀ α : Fin 6 → Fin J₀,
        16 * ((cG4.coeff l * cG4.coeff l' *
          ∑ r ∈ box4 l, ∑ r' ∈ box4 l', (∏ i, chebToQHCoeff hl (l i) (r i)) * (∏ j, chebToQHCoeff hl (l' j) (r' j)) *
            ∏ k, sixVarContFactor hl hJ₀ τ b α r r' m n k) *
          (cB6.coeff ps * ∑ qs ∈ box6 ps, (∏ k, chebToQHCoeff hl (ps k) (qs k)) *
            ∏ k, cellProbAvg hl hJ₀ (α k) (orthoQHermite lam (qs k)))) =
        ∑ r ∈ box4 l, ∑ r' ∈ box4 l', ∑ qs ∈ box6 ps,
          ((16 * cG4.coeff l * cG4.coeff l' * cB6.coeff ps) *
            ((∏ i, chebToQHCoeff hl (l i) (r i)) * (∏ j, chebToQHCoeff hl (l' j) (r' j)) * (∏ k, chebToQHCoeff hl (ps k) (qs k)))) *
            ∏ k : Fin 6, (sixVarContFactor hl hJ₀ τ b α r r' m n k * cellProbAvg hl hJ₀ (α k) (orthoQHermite lam (qs k))) := fun α => by
      rw [show 16 * ((cG4.coeff l * cG4.coeff l' * ∑ r ∈ box4 l, ∑ r' ∈ box4 l',
            (∏ i, chebToQHCoeff hl (l i) (r i)) * (∏ j, chebToQHCoeff hl (l' j) (r' j)) *
              ∏ k, sixVarContFactor hl hJ₀ τ b α r r' m n k) *
            (cB6.coeff ps * ∑ qs ∈ box6 ps, (∏ k, chebToQHCoeff hl (ps k) (qs k)) *
              ∏ k, cellProbAvg hl hJ₀ (α k) (orthoQHermite lam (qs k)))) =
          (16 * cG4.coeff l * cG4.coeff l' * cB6.coeff ps) *
          ((∑ r ∈ box4 l, ∑ r' ∈ box4 l', (∏ i, chebToQHCoeff hl (l i) (r i)) * (∏ j, chebToQHCoeff hl (l' j) (r' j)) *
              ∏ k, sixVarContFactor hl hJ₀ τ b α r r' m n k) *
           (∑ qs ∈ box6 ps, (∏ k, chebToQHCoeff hl (ps k) (qs k)) *
              ∏ k, cellProbAvg hl hJ₀ (α k) (orthoQHermite lam (qs k)))) by ring]
      rw [Finset.sum_mul (s := box4 l), Finset.mul_sum (s := box4 l)]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_mul (s := box4 l'), Finset.mul_sum (s := box4 l')]
      refine Finset.sum_congr rfl fun r' _ => ?_
      rw [Finset.mul_sum (s := box6 ps), Finset.mul_sum (s := box6 ps)]
      refine Finset.sum_congr rfl fun qs _ => ?_
      rw [Finset.prod_mul_distrib]; ring
    rw [Finset.mul_sum]; simp_rw [hexp_α]; rw [hpull_α, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r' _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun qs _ => ?_
    rw [← Finset.mul_sum, mul_assoc]; congr 1
    let g6 (k : Fin 6) (β : Fin J₀) : ℝ :=
      match k with
      | 0 => (∑ p ∈ Finset.range (r 0 + r' 0 + 1), tripleQH hl (r 0) (r' 0) p * pmPairKernel hl hJ₀ τ b β p (m.val 0) (n.val 0)) *
               cellProbAvg hl hJ₀ β (orthoQHermite lam (qs 0))
      | 1 => pmCellCoeff hl hJ₀ τ b β (r 1) (m.val 1) * cellProbAvg hl hJ₀ β (orthoQHermite lam (qs 1))
      | 2 => pmCellCoeff hl hJ₀ τ b β (r 2) (m.val 2) * cellProbAvg hl hJ₀ β (orthoQHermite lam (qs 2))
      | 3 => (∑ p ∈ Finset.range (r 3 + r' 3 + 1), tripleQH hl (r 3) (r' 3) p * pmPairKernel hl hJ₀ τ b β p (m.val 3) (n.val 3)) *
               cellProbAvg hl hJ₀ β (orthoQHermite lam (qs 3))
      | 4 => pmCellCoeff hl hJ₀ τ b β (r' 1) (n.val 1) * cellProbAvg hl hJ₀ β (orthoQHermite lam (qs 4))
      | 5 => pmCellCoeff hl hJ₀ τ b β (r' 2) (n.val 2) * cellProbAvg hl hJ₀ β (orthoQHermite lam (qs 5))
    have hrew : (∑ α : Fin 6 → Fin J₀, ∏ k : Fin 6, (sixVarContFactor hl hJ₀ τ b α r r' m n k * cellProbAvg hl hJ₀ (α k) (orthoQHermite lam (qs k)))) =
        ∏ k : Fin 6, ∑ β : Fin J₀, g6 k β := by
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun α _ => Finset.prod_congr rfl fun k _ => by fin_cases k <;> rfl
    congr 1; rw [hrew, Fin.prod_univ_six, Fin.prod_univ_four]
    have h0 : (∑ β : Fin J₀, g6 0 β) = pmB6Factor hl hJ₀ τ b r r' qs m n 0 := by
      dsimp only [g6, pmB6Factor]; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      have hma : ∀ β : Fin J₀, tripleQH hl (r 0) (r' 0) p * pmPairKernel hl hJ₀ τ b β p (m.val 0) (n.val 0) *
          cellProbAvg hl hJ₀ β (orthoQHermite lam (qs 0)) =
          tripleQH hl (r 0) (r' 0) p * (pmPairKernel hl hJ₀ τ b β p (m.val 0) (n.val 0) *
            cellProbAvg hl hJ₀ β (orthoQHermite lam (qs 0))) := fun _ => mul_assoc _ _ _
      simp_rw [hma]; rw [← Finset.mul_sum]
    have h3 : (∑ β : Fin J₀, g6 3 β) = pmB6Factor hl hJ₀ τ b r r' qs m n 3 := by
      dsimp only [g6, pmB6Factor]; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      have hma : ∀ β : Fin J₀, tripleQH hl (r 3) (r' 3) p * pmPairKernel hl hJ₀ τ b β p (m.val 3) (n.val 3) *
          cellProbAvg hl hJ₀ β (orthoQHermite lam (qs 3)) =
          tripleQH hl (r 3) (r' 3) p * (pmPairKernel hl hJ₀ τ b β p (m.val 3) (n.val 3) *
            cellProbAvg hl hJ₀ β (orthoQHermite lam (qs 3))) := fun _ => mul_assoc _ _ _
      simp_rw [hma]; rw [← Finset.mul_sum]
    rw [h0, h3]; dsimp only [g6, pmB6Factor]; ring
  refine ⟨((summable_sum fun α _ => hprod_sum α).mul_left 16).congr htermPM_eq, ?_⟩
  have hper_α : ∀ α : Fin 6 → Fin J₀,
      nativeCumulantCellAvg hl hJ₀ 6 (fun j => α (b6Perm j)) * ((∑' p, tCont α p : ℝ) : ℂ) =
      ((∑' t : (Fin 4 → ℕ) × (Fin 4 → ℕ) × (Fin 6 → ℕ), tCont α (t.1, t.2.1) * tK α t.2.2 : ℝ) : ℂ) := by
    intro α
    have havg_eq : nativeCumulantCellAvg hl hJ₀ 6 (fun j => α (b6Perm j)) =
        ((∑' ps : Fin 6 → ℕ, tK α ps : ℝ) : ℂ) := by
      have h1 := chebRep_cellAvg_eq_tsum hl cB6 hJ₀ α
      have h2 : nativeCumulantCellAvg hl hJ₀ 6 (fun j => α (b6Perm j)) =
          (((J₀ : ℝ) ^ 6 * ∫ xs : Fin 6 → ℝ, nativeB6Fun hl xs * ∏ k : Fin 6, coarseCellInd hl hJ₀ (α k) (xs k)
            ∂(Measure.pi fun _ : Fin 6 => (qLaw hl : Measure ℝ)) : ℝ) : ℂ) := by
        unfold nativeCumulantCellAvg
        rw [if_neg (by decide : (6 : ℕ) ≠ 0), ← Complex.ofReal_pow, ← Complex.ofReal_mul]
        congr 1; congr 1
        let σ : Equiv.Perm (Fin 6) := Equiv.swap 4 5
        rw [← qLaw_pi_perm_eq hl σ (fun xs => nativeQCumulantDensity hl xs * ∏ j : Fin 6, coarseCellInd hl hJ₀ (α (b6Perm j)) (xs j))]
        refine integral_congr_ae (Eventually.of_forall fun xs => ?_)
        have hσ : σ 0 = 0 ∧ σ 1 = 1 ∧ σ 2 = 2 ∧ σ 3 = 3 ∧ σ 4 = 5 ∧ σ 5 = 4 := by decide
        have hx : xs ∘ σ = ![xs 0, xs 1, xs 2, xs 3, xs 5, xs 4] := by
          funext i; fin_cases i
          · exact congrArg xs hσ.1
          · exact congrArg xs hσ.2.1
          · exact congrArg xs hσ.2.2.1
          · exact congrArg xs hσ.2.2.2.1
          · exact congrArg xs hσ.2.2.2.2.1
          · exact congrArg xs hσ.2.2.2.2.2
        have hp : (∏ j : Fin 6, coarseCellInd hl hJ₀ (α (b6Perm j)) ((xs ∘ σ) j)) =
            ∏ k : Fin 6, coarseCellInd hl hJ₀ (α k) (xs k) := by
          rw [Fin.prod_univ_six, Fin.prod_univ_six]
          have hb : b6Perm 0 = 0 ∧ b6Perm 1 = 1 ∧ b6Perm 2 = 2 ∧ b6Perm 3 = 3 ∧ b6Perm 4 = 5 ∧ b6Perm 5 = 4 := by decide
          simp only [Function.comp_apply, hσ.1, hσ.2.1, hσ.2.2.1, hσ.2.2.2.1, hσ.2.2.2.2.1, hσ.2.2.2.2.2,
            hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2]
          ring
        dsimp only; rw [hp, hx]; rfl
      rw [h2, h1]
    rw [havg_eq, ← Complex.ofReal_mul]
    congr 1; rw [mul_comm, tsum_mul_tsum_of_summable_norm (hsum_tC_norm α) (hsum_tK α)]
    exact ((e3.tsum_eq (fun q => tCont α q.1 * tK α q.2)).symm).trans (tsum_congr fun ⟨_, _, _⟩ => rfl)
  simp_rw [hper_α, ← Complex.ofReal_sum, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul]
  congr 1
  rw [← Summable.tsum_finsetSum (fun α _ => hprod_sum α), ← tsum_mul_left]
  exact tsum_congr htermPM_eq

set_option maxHeartbeats 400000 in
/-- Hoisted summability of the native `B6` term series for `sixTerms_B_k6_sub_native_hs_le`. -/
private theorem b6_termNat_summable {lam : ℝ} (hl : 0 < lam) (s h : ℕ)
    {θ : ℝ} (hθ : 0 ≤ θ) (m n : HeadIdx4 h) :
    let cG4 := nativeG4_chebRep hl
    let cB6 := nativeB6Fun_chebRep hl
    let box4 (q : Fin 4 → ℕ) : Finset (Fin 4 → ℕ) := Fintype.piFinset fun i => Finset.range (q i + 1)
    let box6 (q : Fin 6 → ℕ) : Finset (Fin 6 → ℕ) := Fintype.piFinset fun i => Finset.range (q i + 1)
    Summable (fun t : (Fin 4 → ℕ) × (Fin 4 → ℕ) × (Fin 6 → ℕ) =>
      (16 * cG4.coeff t.1 * cG4.coeff t.2.1 * cB6.coeff t.2.2) *
        ∑ r ∈ box4 t.1, ∑ r' ∈ box4 t.2.1, ∑ qs ∈ box6 t.2.2,
          (∏ i : Fin 4, chebToQHCoeff hl (t.1 i) (r i)) * (∏ j : Fin 4, chebToQHCoeff hl (t.2.1 j) (r' j)) *
          (∏ k : Fin 6, chebToQHCoeff hl (t.2.2 k) (qs k)) * ∏ i : Fin 4, nativeB6Factor hl θ r r' qs m n i) := by
  intro cG4 cB6 box4 box6
  have hBq : 0 < qHermiteConst lam := qHermiteConst_pos hl
  let P_deg : ℕ := s + 8
  have hsumG : Summable (fun l : Fin 4 → ℕ => |cG4.coeff l| * ∏ i : Fin 4, ((l i : ℝ) + 1) ^ P_deg) :=
    chebRep_summable_poly hl cG4 P_deg
  have hsumK : Summable (fun ps : Fin 6 → ℕ => |cB6.coeff ps| * ∏ k : Fin 6, ((ps k : ℝ) + 1) ^ P_deg) :=
    chebRep_summable_poly hl cB6 P_deg
  let maj3 (t : (Fin 4 → ℕ) × (Fin 4 → ℕ) × (Fin 6 → ℕ)) : ℝ :=
    (|cG4.coeff t.1| * ∏ i : Fin 4, ((t.1 i : ℝ) + 1) ^ P_deg) *
    (|cG4.coeff t.2.1| * ∏ j : Fin 4, ((t.2.1 j : ℝ) + 1) ^ P_deg) *
    (|cB6.coeff t.2.2| * ∏ k : Fin 6, ((t.2.2 k : ℝ) + 1) ^ P_deg)
  have hsum_maj3 : Summable maj3 := by
    have h2 : Summable (fun q : (Fin 4 → ℕ) × (Fin 6 → ℕ) =>
        (|cG4.coeff q.1| * ∏ j : Fin 4, ((q.1 j : ℝ) + 1) ^ P_deg) *
        (|cB6.coeff q.2| * ∏ k : Fin 6, ((q.2 k : ℝ) + 1) ^ P_deg)) :=
      hsumG.mul_of_nonneg hsumK (fun _ => by positivity) (fun _ => by positivity)
    exact (hsumG.mul_of_nonneg h2 (fun _ => by positivity) (fun _ => by positivity)).congr fun t => by dsimp only [maj3]; ring
  have hhm : ∀ (idx : HeadIdx4 h) (i : Fin 4), ((idx.val i : ℝ) + 1) ≤ (h : ℝ) + 1 := fun idx i => by
    have hi : idx.val i ≤ h :=
      (Finset.single_le_sum (f := fun k => idx.val k) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans
        (by simpa [Fin.sum_univ_four] using mem_headIdx4Finset_iff.mp idx.property)
    exact_mod_cast Nat.add_le_add_right hi 1
  have hlt : ∀ (idx : HeadIdx4 h) (i : Fin 4), idx.val i < h + 1 := fun idx i =>
    Nat.lt_succ_iff.mpr ((Finset.single_le_sum (f := fun k => idx.val k) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans
      (by simpa [Fin.sum_univ_four] using mem_headIdx4Finset_iff.mp idx.property))
  have hle_single : ∀ (a1 m1 q1 : ℕ), ((m1 : ℝ) + 1) ≤ (h : ℝ) + 1 →
      |native1DCoeff hl θ a1 m1 q1| ≤ 2 * qHermiteConst lam * ((a1 : ℝ) + 1) ^ (s + 2) * ((q1 : ℝ) + 1) ^ s := by
    intro a1 m1 q1 hm1
    have h1 := native1DCoeff_weighted_l1_le hl s h a1 q1 hθ
    have hmem : m1 ∈ Finset.range (h + 1) := Finset.mem_range.mpr (by
      have : (m1 : ℝ) ≤ (h : ℝ) := by linarith
      exact_mod_cast Nat.lt_succ_iff.mpr (by exact_mod_cast this))
    have h2 := Finset.single_le_sum (f := fun k : ℕ => ((k : ℝ) + 1) ^ s * |native1DCoeff hl θ a1 k q1|)
      (fun _ _ => by positivity) hmem
    have hge1 : (1 : ℝ) ≤ ((m1 : ℝ) + 1) ^ s := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) m1])
    exact (le_mul_of_one_le_left (abs_nonneg _) hge1).trans (h2.trans h1)
  have hle_pair : ∀ (a1 a2 l1 l2 m1 n1 q1 p1 : ℕ),
      ((a1 : ℝ) + 1) ≤ (l1 : ℝ) + 1 → ((a2 : ℝ) + 1) ≤ (l2 : ℝ) + 1 →
      ((q1 : ℝ) + 1) ≤ (p1 : ℝ) + 1 → m1 < h + 1 → n1 < h + 1 →
      |∑ p ∈ Finset.range (a1 + a2 + 1), tripleQH hl a1 a2 p * nativePairKernel hl θ p q1 m1 n1| ≤
        4 * (qHermiteConst lam) ^ 3 * ((h : ℝ) + 1) ^ s * ((l1 : ℝ) + 1) ^ (s + 6) * ((l2 : ℝ) + 1) ^ (s + 5) * ((p1 : ℝ) + 1) ^ (s + 2) := by
    intro a1 a2 l1 l2 m1 n1 q1 p1 ha1 ha2 hq1 hm1 hn1
    have hcard_le : ((a1 + a2 + 1 : ℕ) : ℝ) ≤ ((l1 : ℝ) + 1) * ((l2 : ℝ) + 1) := by
      have hnat : a1 + a2 + 1 ≤ (a1 + 1) * (a2 + 1) := by nlinarith
      exact (by exact_mod_cast hnat : ((a1 + a2 + 1 : ℕ) : ℝ) ≤ ((a1 : ℝ) + 1) * ((a2 : ℝ) + 1)).trans
        (mul_le_mul ha1 ha2 (by positivity) (by positivity))
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ p ∈ Finset.range (a1 + a2 + 1), |tripleQH hl a1 a2 p * nativePairKernel hl θ p q1 m1 n1|
        ≤ ∑ _p ∈ Finset.range (a1 + a2 + 1),
            (qHermiteConst lam * ((l1 : ℝ) + 1) * (4 * (qHermiteConst lam) ^ 2 * ((h : ℝ) + 1) ^ s *
              (((l1 : ℝ) + 1) * ((l2 : ℝ) + 1)) ^ (s + 4) * ((p1 : ℝ) + 1) ^ (s + 2))) := by
          refine Finset.sum_le_sum fun p hp => ?_
          rw [abs_mul]
          have htr := (tripleQH_abs_le hl a1 a2 p).trans (mul_le_mul_of_nonneg_left ha1 hBq.le)
          have hsch := (nativePairKernel_weighted_schur hl s h p q1 hθ).1 ⟨m1, hm1⟩
          have h1 := Finset.single_le_sum (f := fun k : Fin (h + 1) =>
              (((m1 : ℝ) + 1) ^ s / ((k.val : ℝ) + 1) ^ s) * ‖(nativePairKernel hl θ p q1 m1 k.val : ℂ)‖)
            (fun _ _ => by positivity) (Finset.mem_univ ⟨n1, hn1⟩)
          have hker : |nativePairKernel hl θ p q1 m1 n1| ≤
              4 * (qHermiteConst lam) ^ 2 * ((h : ℝ) + 1) ^ s * ((p : ℝ) + 1) ^ (s + 4) * ((q1 : ℝ) + 1) ^ (s + 2) := by
            have h1' : (((m1 : ℝ) + 1) ^ s / ((n1 : ℝ) + 1) ^ s) * |nativePairKernel hl θ p q1 m1 n1| ≤
                4 * (qHermiteConst lam) ^ 2 * ((p : ℝ) + 1) ^ (s + 4) * ((q1 : ℝ) + 1) ^ (s + 2) := by
              simpa only [Complex.norm_real, Real.norm_eq_abs] using h1.trans hsch
            have hge1 : (1 : ℝ) ≤ ((m1 : ℝ) + 1) ^ s := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) m1])
            have hnle : ((n1 : ℝ) + 1) ^ s ≤ ((h : ℝ) + 1) ^ s :=
              pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right (Nat.lt_succ_iff.mp hn1) 1) s
            have hposn : 0 < ((n1 : ℝ) + 1) ^ s := by positivity
            calc |nativePairKernel hl θ p q1 m1 n1|
                ≤ ((m1 : ℝ) + 1) ^ s * |nativePairKernel hl θ p q1 m1 n1| := le_mul_of_one_le_left (abs_nonneg _) hge1
              _ = ((n1 : ℝ) + 1) ^ s * ((((m1 : ℝ) + 1) ^ s / ((n1 : ℝ) + 1) ^ s) * |nativePairKernel hl θ p q1 m1 n1|) := by
                  field_simp [hposn.ne']
              _ ≤ ((h : ℝ) + 1) ^ s * (4 * (qHermiteConst lam) ^ 2 * ((p : ℝ) + 1) ^ (s + 4) * ((q1 : ℝ) + 1) ^ (s + 2)) :=
                  mul_le_mul hnle h1' (by positivity) (by positivity)
              _ = _ := by ring
          have hpl : ((p : ℝ) + 1) ≤ ((l1 : ℝ) + 1) * ((l2 : ℝ) + 1) :=
            (show ((p : ℝ) + 1) ≤ ((a1 + a2 + 1 : ℕ) : ℝ) by
              exact_mod_cast Nat.add_le_add_right (Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)) 1).trans hcard_le
          have hp_pow := pow_le_pow_left₀ (by positivity) hpl (s + 4)
          have hq_pow := pow_le_pow_left₀ (by positivity) hq1 (s + 2)
          exact mul_le_mul htr (hker.trans (mul_le_mul (mul_le_mul_of_nonneg_left hp_pow (by positivity)) hq_pow (by positivity) (by positivity))) (abs_nonneg _) (by positivity)
      _ = ((a1 + a2 + 1 : ℕ) : ℝ) * (qHermiteConst lam * ((l1 : ℝ) + 1) *
            (4 * (qHermiteConst lam) ^ 2 * ((h : ℝ) + 1) ^ s * (((l1 : ℝ) + 1) * ((l2 : ℝ) + 1)) ^ (s + 4) * ((p1 : ℝ) + 1) ^ (s + 2))) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ (((l1 : ℝ) + 1) * ((l2 : ℝ) + 1)) * _ := mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ = 4 * (qHermiteConst lam) ^ 3 * ((h : ℝ) + 1) ^ s * ((l1 : ℝ) + 1) ^ (s + 6) * ((l2 : ℝ) + 1) ^ (s + 5) * ((p1 : ℝ) + 1) ^ (s + 2) := by
          rw [mul_pow, show s + 6 = (s + 4) + 2 by omega, show s + 5 = (s + 4) + 1 by omega, pow_add, pow_succ]; ring
  refine Summable.of_norm_bounded (hsum_maj3.mul_left
    (16 * (4 * (qHermiteConst lam) ^ 3) ^ 2 * (4 * (qHermiteConst lam) ^ 2) ^ 2 * ((h : ℝ) + 1) ^ (4 * s))) ?_
  rintro ⟨l, l', ps⟩
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 16)]
  have hnat_fac_le : ∀ r ∈ box4 l, ∀ r' ∈ box4 l', ∀ qs ∈ box6 ps,
      |∏ i : Fin 4, nativeB6Factor hl θ r r' qs m n i| ≤
        (4 * (qHermiteConst lam) ^ 3) ^ 2 * (4 * (qHermiteConst lam) ^ 2) ^ 2 * ((h : ℝ) + 1) ^ (4 * s) *
          (∏ i : Fin 4, ((l i : ℝ) + 1) ^ (s + 6)) * (∏ j : Fin 4, ((l' j : ℝ) + 1) ^ (s + 5)) *
          (∏ k : Fin 6, ((ps k : ℝ) + 1) ^ (s + 2)) := by
    intro r hr r' hr' qs hqs
    have hrl : ∀ i : Fin 4, ((r i : ℝ) + 1) ≤ (l i : ℝ) + 1 := fun i => by
      exact_mod_cast Nat.add_le_add_right (Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp hr i))) 1
    have hr'l : ∀ j : Fin 4, ((r' j : ℝ) + 1) ≤ (l' j : ℝ) + 1 := fun j => by
      exact_mod_cast Nat.add_le_add_right (Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp hr' j))) 1
    have hqp : ∀ k : Fin 6, ((qs k : ℝ) + 1) ≤ (ps k : ℝ) + 1 := fun k => by
      exact_mod_cast Nat.add_le_add_right (Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp hqs k))) 1
    rw [Fin.prod_univ_four, abs_mul, abs_mul, abs_mul, Fin.prod_univ_four, Fin.prod_univ_four, Fin.prod_univ_six]
    dsimp only [nativeB6Factor]
    have h0 := hle_pair (r 0) (r' 0) (l 0) (l' 0) (m.val 0) (n.val 0) (qs 0) (ps 0) (hrl 0) (hr'l 0) (hqp 0) (hlt m 0) (hlt n 0)
    have h3 := hle_pair (r 3) (r' 3) (l 3) (l' 3) (m.val 3) (n.val 3) (qs 3) (ps 3) (hrl 3) (hr'l 3) (hqp 3) (hlt m 3) (hlt n 3)
    have hsing : ∀ (a1 b1 m1 q1 p1 expB : ℕ), ((a1 : ℝ) + 1) ≤ (b1 : ℝ) + 1 → ((q1 : ℝ) + 1) ≤ (p1 : ℝ) + 1 →
        ((m1 : ℝ) + 1) ≤ (h : ℝ) + 1 → s + 2 ≤ expB →
        |native1DCoeff hl θ a1 m1 q1| ≤ 2 * qHermiteConst lam * ((b1 : ℝ) + 1) ^ expB * ((p1 : ℝ) + 1) ^ (s + 2) := by
      intro a1 b1 m1 q1 p1 expB hab hqp1 hm1 hexp
      have h1 := (pow_le_pow_left₀ (by positivity) hab (s + 2)).trans (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) b1]) hexp)
      have h2 := (pow_le_pow_left₀ (by positivity) hqp1 s).trans (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) p1]) (by omega : s ≤ s + 2))
      exact (hle_single a1 m1 q1 hm1).trans (mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) h2 (by positivity) (by positivity))
    have h1a := hsing (r 1) (l 1) (m.val 1) (qs 1) (ps 1) (s + 6) (hrl 1) (hqp 1) (hhm m 1) (by omega)
    have h1b := hsing (r' 1) (l' 1) (n.val 1) (qs 4) (ps 4) (s + 5) (hr'l 1) (hqp 4) (hhm n 1) (by omega)
    have h2a := hsing (r 2) (l 2) (m.val 2) (qs 2) (ps 2) (s + 6) (hrl 2) (hqp 2) (hhm m 2) (by omega)
    have h2b := hsing (r' 2) (l' 2) (n.val 2) (qs 5) (ps 5) (s + 5) (hr'l 2) (hqp 5) (hhm n 2) (by omega)
    have h1s : ((h : ℝ) + 1) ^ s * ((h : ℝ) + 1) ^ s ≤ ((h : ℝ) + 1) ^ (4 * s) := by
      rw [← pow_add]; exact pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) h]) (by omega)
    rw [abs_mul, abs_mul]
    have h012 := mul_le_mul (mul_le_mul (mul_le_mul h0 (mul_le_mul h1a h1b (abs_nonneg _) (by positivity))
      (by positivity) (by positivity)) (mul_le_mul h2a h2b (abs_nonneg _) (by positivity))
      (by positivity) (by positivity)) h3 (abs_nonneg _) (by positivity)
    have hfin := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1s
      (by positivity : 0 ≤ (4 * (qHermiteConst lam) ^ 3) ^ 2 * (4 * (qHermiteConst lam) ^ 2) ^ 2))
      (by positivity : 0 ≤ (((l 0 : ℝ) + 1) ^ (s + 6) * ((l 1 : ℝ) + 1) ^ (s + 6) * ((l 2 : ℝ) + 1) ^ (s + 6) * ((l 3 : ℝ) + 1) ^ (s + 6)) *
        (((l' 0 : ℝ) + 1) ^ (s + 5) * ((l' 1 : ℝ) + 1) ^ (s + 5) * ((l' 2 : ℝ) + 1) ^ (s + 5) * ((l' 3 : ℝ) + 1) ^ (s + 5)) *
        (((ps 0 : ℝ) + 1) ^ (s + 2) * ((ps 1 : ℝ) + 1) ^ (s + 2) * ((ps 2 : ℝ) + 1) ^ (s + 2) * ((ps 3 : ℝ) + 1) ^ (s + 2) *
          ((ps 4 : ℝ) + 1) ^ (s + 2) * ((ps 5 : ℝ) + 1) ^ (s + 2)))
    exact (h012.trans_eq (by
      generalize qHermiteConst lam = Bq
      generalize ((h : ℝ) + 1) ^ s = Hs
      generalize ((l 0 : ℝ) + 1) ^ (s + 6) = L0; generalize ((l 1 : ℝ) + 1) ^ (s + 6) = L1
      generalize ((l 2 : ℝ) + 1) ^ (s + 6) = L2; generalize ((l 3 : ℝ) + 1) ^ (s + 6) = L3
      generalize ((l' 0 : ℝ) + 1) ^ (s + 5) = R0; generalize ((l' 1 : ℝ) + 1) ^ (s + 5) = R1
      generalize ((l' 2 : ℝ) + 1) ^ (s + 5) = R2; generalize ((l' 3 : ℝ) + 1) ^ (s + 5) = R3
      generalize ((ps 0 : ℝ) + 1) ^ (s + 2) = P0; generalize ((ps 1 : ℝ) + 1) ^ (s + 2) = P1
      generalize ((ps 2 : ℝ) + 1) ^ (s + 2) = P2; generalize ((ps 3 : ℝ) + 1) ^ (s + 2) = P3
      generalize ((ps 4 : ℝ) + 1) ^ (s + 2) = P4; generalize ((ps 5 : ℝ) + 1) ^ (s + 2) = P5
      ring)).trans (hfin.trans_eq (by
      generalize qHermiteConst lam = Bq
      generalize ((h : ℝ) + 1) ^ (4 * s) = H4s
      generalize ((l 0 : ℝ) + 1) ^ (s + 6) = L0; generalize ((l 1 : ℝ) + 1) ^ (s + 6) = L1
      generalize ((l 2 : ℝ) + 1) ^ (s + 6) = L2; generalize ((l 3 : ℝ) + 1) ^ (s + 6) = L3
      generalize ((l' 0 : ℝ) + 1) ^ (s + 5) = R0; generalize ((l' 1 : ℝ) + 1) ^ (s + 5) = R1
      generalize ((l' 2 : ℝ) + 1) ^ (s + 5) = R2; generalize ((l' 3 : ℝ) + 1) ^ (s + 5) = R3
      generalize ((ps 0 : ℝ) + 1) ^ (s + 2) = P0; generalize ((ps 1 : ℝ) + 1) ^ (s + 2) = P1
      generalize ((ps 2 : ℝ) + 1) ^ (s + 2) = P2; generalize ((ps 3 : ℝ) + 1) ^ (s + 2) = P3
      generalize ((ps 4 : ℝ) + 1) ^ (s + 2) = P4; generalize ((ps 5 : ℝ) + 1) ^ (s + 2) = P5
      ring))
  have hbox_nat : |∑ r ∈ box4 l, ∑ r' ∈ box4 l', ∑ qs ∈ box6 ps,
        (∏ i, chebToQHCoeff hl (l i) (r i)) * (∏ j, chebToQHCoeff hl (l' j) (r' j)) *
        (∏ k, chebToQHCoeff hl (ps k) (qs k)) * ∏ i, nativeB6Factor hl θ r r' qs m n i| ≤
      (4 * (qHermiteConst lam) ^ 3) ^ 2 * (4 * (qHermiteConst lam) ^ 2) ^ 2 * ((h : ℝ) + 1) ^ (4 * s) *
        (∏ i : Fin 4, ((l i : ℝ) + 1) ^ P_deg) * (∏ j : Fin 4, ((l' j : ℝ) + 1) ^ P_deg) *
        (∏ k : Fin 6, ((ps k : ℝ) + 1) ^ P_deg) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ r ∈ box4 l, |∑ r' ∈ box4 l', ∑ qs ∈ box6 ps, _|
        ≤ ∑ r ∈ box4 l, ∑ r' ∈ box4 l', ∑ qs ∈ box6 ps,
            |(∏ i, chebToQHCoeff hl (l i) (r i)) * (∏ j, chebToQHCoeff hl (l' j) (r' j)) *
             (∏ k, chebToQHCoeff hl (ps k) (qs k)) * ∏ i, nativeB6Factor hl θ r r' qs m n i| :=
          Finset.sum_le_sum fun r _ => (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun r' _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ _r ∈ box4 l, ∑ _r' ∈ box4 l', ∑ _qs ∈ box6 ps,
            ((4 * (qHermiteConst lam) ^ 3) ^ 2 * (4 * (qHermiteConst lam) ^ 2) ^ 2 * ((h : ℝ) + 1) ^ (4 * s) *
              (∏ i : Fin 4, ((l i : ℝ) + 1) ^ (s + 6)) * (∏ j : Fin 4, ((l' j : ℝ) + 1) ^ (s + 5)) *
              (∏ k : Fin 6, ((ps k : ℝ) + 1) ^ (s + 2))) := by
          refine Finset.sum_le_sum fun r hr => Finset.sum_le_sum fun r' hr' => Finset.sum_le_sum fun qs hqs => ?_
          rw [abs_mul, abs_mul, abs_mul, Finset.abs_prod, Finset.abs_prod, Finset.abs_prod]
          have h1 : (∏ i, |chebToQHCoeff hl (l i) (r i)|) ≤ 1 := Finset.prod_le_one (fun _ _ => abs_nonneg _) fun i _ => chebToQHCoeff_abs_le_one hl (l i) (r i)
          have h2 : (∏ j, |chebToQHCoeff hl (l' j) (r' j)|) ≤ 1 := Finset.prod_le_one (fun _ _ => abs_nonneg _) fun j _ => chebToQHCoeff_abs_le_one hl (l' j) (r' j)
          have h3 : (∏ k, |chebToQHCoeff hl (ps k) (qs k)|) ≤ 1 := Finset.prod_le_one (fun _ _ => abs_nonneg _) fun k _ => chebToQHCoeff_abs_le_one hl (ps k) (qs k)
          have h123 : (∏ i, |chebToQHCoeff hl (l i) (r i)|) * (∏ j, |chebToQHCoeff hl (l' j) (r' j)|) * (∏ k, |chebToQHCoeff hl (ps k) (qs k)|) ≤ 1 :=
            mul_le_one₀ (mul_le_one₀ h1 (by positivity) h2) (by positivity) h3
          exact (mul_le_of_le_one_left (abs_nonneg _) h123).trans (hnat_fac_le r hr r' hr' qs hqs)
      _ = ((box4 l).card : ℝ) * ((box4 l').card : ℝ) * ((box6 ps).card : ℝ) *
            ((4 * (qHermiteConst lam) ^ 3) ^ 2 * (4 * (qHermiteConst lam) ^ 2) ^ 2 * ((h : ℝ) + 1) ^ (4 * s) *
              (∏ i : Fin 4, ((l i : ℝ) + 1) ^ (s + 6)) * (∏ j : Fin 4, ((l' j : ℝ) + 1) ^ (s + 5)) *
              (∏ k : Fin 6, ((ps k : ℝ) + 1) ^ (s + 2))) := by simp only [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ _ := by
          have hc4 : ∀ q : Fin 4 → ℕ, ((box4 q).card : ℝ) = ∏ i : Fin 4, ((q i : ℝ) + 1) := fun q => by
            dsimp only [box4]; rw [Fintype.card_piFinset]; push_cast; exact Finset.prod_congr rfl fun i _ => by simp
          have hc6 : ((box6 ps).card : ℝ) = ∏ k : Fin 6, ((ps k : ℝ) + 1) := by
            dsimp only [box6]; rw [Fintype.card_piFinset]; push_cast; exact Finset.prod_congr rfl fun k _ => by simp
          rw [hc4 l, hc4 l', hc6]
          have hl_le : (∏ i : Fin 4, ((l i : ℝ) + 1)) * (∏ i : Fin 4, ((l i : ℝ) + 1) ^ (s + 6)) ≤ ∏ i : Fin 4, ((l i : ℝ) + 1) ^ P_deg := by
            rw [← Finset.prod_mul_distrib]; exact Finset.prod_le_prod (fun _ _ => by positivity) fun i _ => by
              rw [← pow_succ']; exact pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) (l i)]) (by dsimp only [P_deg]; omega)
          have hl'_le : (∏ j : Fin 4, ((l' j : ℝ) + 1)) * (∏ j : Fin 4, ((l' j : ℝ) + 1) ^ (s + 5)) ≤ ∏ j : Fin 4, ((l' j : ℝ) + 1) ^ P_deg := by
            rw [← Finset.prod_mul_distrib]; exact Finset.prod_le_prod (fun _ _ => by positivity) fun j _ => by
              rw [← pow_succ']; exact pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) (l' j)]) (by dsimp only [P_deg]; omega)
          have hp_le : (∏ k : Fin 6, ((ps k : ℝ) + 1)) * (∏ k : Fin 6, ((ps k : ℝ) + 1) ^ (s + 2)) ≤ ∏ k : Fin 6, ((ps k : ℝ) + 1) ^ P_deg := by
            rw [← Finset.prod_mul_distrib]; exact Finset.prod_le_prod (fun _ _ => by positivity) fun k _ => by
              rw [← pow_succ']; exact pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) (ps k)]) (by dsimp only [P_deg]; omega)
          have hW : 0 ≤ (4 * (qHermiteConst lam) ^ 3) ^ 2 * (4 * (qHermiteConst lam) ^ 2) ^ 2 * ((h : ℝ) + 1) ^ (4 * s) := by positivity
          have hcomb := mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hl_le hW) hl'_le (by positivity) (by positivity)) hp_le (by positivity) (by positivity)
          exact (le_of_eq (by ring)).trans (hcomb.trans_eq (by ring))
  dsimp only [maj3]
  exact (mul_le_mul_of_nonneg_left hbox_nat (by positivity)).trans_eq (by ring)

set_option maxHeartbeats 600000 in
/-- **Zero-`h`-Loss, Zero-`J₀`-Loss `H^s → H^s` Comparison of `M6_k6` vs `nativeMatB6`.** -/
theorem sixTerms_B_k6_sub_native_hs_le {lam : ℝ} (hl : 0 < lam) (s : ℕ) :
    ∃ C_B6 : ℝ, 0 < C_B6 ∧ ∀ {J₀ J : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J) {τ b : ℝ},
      1 ≤ τ → 0 < b → τ * b ≤ 1 → ∀ (h : ℕ) (ξ : HeadIdx4 h → ℂ),
        let M6_k6 (m n : HeadIdx4 h) : ℂ :=
          16 * ∑ α : Fin 6 → Fin J₀, nativeCumulantCellAvg hl hJ₀ 6 (fun j => α (b6Perm j)) *
            ((∑ a : Fin 6 → Fin J,
                fullDressedBasis4 lam m.val (newCellRep hl hJ (a 0)) (newCellRep hl hJ (a 1))
                  (newCellRep hl hJ (a 2)) (newCellRep hl hJ (a 3)) *
                fullDressedBasis4 lam n.val (newCellRep hl hJ (a 0)) (newCellRep hl hJ (a 4))
                  (newCellRep hl hJ (a 5)) (newCellRep hl hJ (a 3)) *
                ∏ k : Fin 6, wtPM_pos hl hJ₀ hJ τ b (α k, a k) : ℝ) : ℂ)
        hsNorm s (fun m : HeadIdx4 h => ∑ n : HeadIdx4 h, (M6_k6 m n - (nativeMatB6 hl h (τ * b) m n : ℂ)) * ξ n) ≤
          C_B6 * ((τ * b) ^ (-(4 * s + 18 : ℤ)) * (coarseMeshDiam hl hJ₀ ^ 2 + τ⁻¹) +
                  ((h : ℝ) + 1) ^ (4 * s + 34) * coarseMeshDiam hl hJ) * hsNorm s ξ := by
  obtain ⟨K_6d, hK6d_pos, hdisc⟩ := sixVar_disc_sub_cont_entry_le hl
  obtain ⟨Cd1, hCd1_pos, hpmPair⟩ := pmPairKernel_dot1_weighted_schur hl s
  obtain ⟨Cp2, hCp2_pos, hpmPairSub⟩ := pmPairKernel_dot1_sub_native_weighted_schur hl s
  obtain ⟨Cc1s, hCc1s_pos, hpmCell_s⟩ := pmCellCoeff_dot1_weighted_l1_le hl s
  obtain ⟨Cc10, hCc10_pos, hpmCell_0⟩ := pmCellCoeff_dot1_weighted_l1_le hl 0
  obtain ⟨C2s, hC2s_pos, hpmCellSub_s⟩ := pmCellCoeff_native_dot_sub_le hl s
  obtain ⟨C20, hC20_pos, hpmCellSub_0⟩ := pmCellCoeff_native_dot_sub_le hl 0
  have hBq : 0 < qHermiteConst lam := qHermiteConst_pos hl
  have hR : 1 < chebR lam := chebR_gt_one hl
  let cG4 := nativeG4_chebRep hl
  let cB6 := nativeB6Fun_chebRep hl
  let P_deg : ℕ := s + 8
  have hsumG : Summable (fun l : Fin 4 → ℕ => |cG4.coeff l| * ∏ i : Fin 4, ((l i : ℝ) + 1) ^ P_deg) :=
    chebRep_summable_poly hl cG4 P_deg
  have hsumK : Summable (fun ps : Fin 6 → ℕ => |cB6.coeff ps| * ∏ k : Fin 6, ((ps k : ℝ) + 1) ^ P_deg) :=
    chebRep_summable_poly hl cB6 P_deg
  let S_G : ℝ := ∑' l : Fin 4 → ℕ, |cG4.coeff l| * ∏ i : Fin 4, ((l i : ℝ) + 1) ^ P_deg
  let S_K : ℝ := ∑' ps : Fin 6 → ℕ, |cB6.coeff ps| * ∏ k : Fin 6, ((ps k : ℝ) + 1) ^ P_deg
  have hSG_nn : 0 ≤ S_G := tsum_nonneg fun _ => by positivity
  have hSK_nn : 0 ≤ S_K := tsum_nonneg fun _ => by positivity
  let M_pair : ℝ := max (Cd1 * qHermiteConst lam) (4 * (qHermiteConst lam) ^ 3)
  let D_pair : ℝ := Cp2 * qHermiteConst lam
  let M_rk1 : ℝ := (Cc1s + 2 * qHermiteConst lam) * (Cc10 + 2 * qHermiteConst lam)
  let D_rk1 : ℝ := C2s * (Cc10 + 2 * qHermiteConst lam) + (Cc1s + 2 * qHermiteConst lam) * C20
  let C_env : ℝ := 16 * (2 * D_pair * M_pair * M_rk1 ^ 2 + 2 * M_pair ^ 2 * D_rk1 * M_rk1)
  have hMpair_pos : 0 < M_pair := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hDpair_pos : 0 < D_pair := by dsimp only [D_pair]; positivity
  have hMrk1_pos : 0 < M_rk1 := by dsimp only [M_rk1]; positivity
  have hDrk1_pos : 0 < D_rk1 := by dsimp only [D_rk1]; positivity
  have hCenv_pos : 0 < C_env := by dsimp only [C_env]; positivity
  have hcK6_nn : 0 ≤ (nativeQCumulant_chebRep hl 6).norm := (nativeQCumulant_chebRep hl 6).norm_nonneg (by linarith)
  let K_fast : ℝ := 16 * (nativeQCumulant_chebRep hl 6).norm * K_6d
  let K_slow : ℝ := C_env * S_G ^ 2 * S_K
  let C_B6 : ℝ := K_slow + K_fast + 1
  refine ⟨C_B6, by dsimp only [C_B6, K_slow, K_fast]; positivity, fun {J₀ J} hJ₀ hJ {τ b} hτ hb hθ1 h ξ => ?_⟩
  intro M6_k6
  let θ : ℝ := τ * b
  have hτ0 : 0 ≤ τ := by linarith
  have hθpos : 0 < θ := mul_pos (by linarith) hb
  have hJ₀pos : (0 : ℝ) < J₀ := Nat.cast_pos.mpr hJ₀
  have hJ₀ne : (J₀ : ℝ) ≠ 0 := hJ₀pos.ne'
  let box4 (q : Fin 4 → ℕ) : Finset (Fin 4 → ℕ) := Fintype.piFinset fun i => Finset.range (q i + 1)
  let box6 (q : Fin 6 → ℕ) : Finset (Fin 6 → ℕ) := Fintype.piFinset fun i => Finset.range (q i + 1)
  let tCont (α : Fin 6 → Fin J₀) (m n : HeadIdx4 h) (p : (Fin 4 → ℕ) × (Fin 4 → ℕ)) : ℝ :=
    cG4.coeff p.1 * cG4.coeff p.2 *
      ∑ r ∈ box4 p.1, ∑ r' ∈ box4 p.2,
        (∏ i : Fin 4, chebToQHCoeff hl (p.1 i) (r i)) *
        (∏ j : Fin 4, chebToQHCoeff hl (p.2 j) (r' j)) *
        ∏ k : Fin 6, sixVarContFactor hl hJ₀ τ b α r r' m n k
  let M6_cont (m n : HeadIdx4 h) : ℂ :=
    16 * ∑ α : Fin 6 → Fin J₀, nativeCumulantCellAvg hl hJ₀ 6 (fun j => α (b6Perm j)) * ((∑' p, tCont α m n p : ℝ) : ℂ)
  -- Step 1: Fine-grid discretization error `M6_k6 - M6_cont`:
  have hdisc_entry : ∀ m n : HeadIdx4 h,
      ‖M6_k6 m n - M6_cont m n‖ ≤ K_fast * ((h : ℝ) + 1) ^ 26 * coarseMeshDiam hl hJ := by
    intro m n
    dsimp only [M6_k6, M6_cont]
    rw [← mul_sub, norm_mul, show ‖(16 : ℂ)‖ = 16 by norm_num, ← Finset.sum_sub_distrib]
    have hcard6 : (Fintype.card (Fin 6 → Fin J₀) : ℝ) = (J₀ : ℝ) ^ 6 := by simp
    calc 16 * ‖∑ α : Fin 6 → Fin J₀, (nativeCumulantCellAvg hl hJ₀ 6 (fun j => α (b6Perm j)) * _ - _)‖
        ≤ 16 * ∑ α : Fin 6 → Fin J₀, ‖nativeCumulantCellAvg hl hJ₀ 6 (fun j => α (b6Perm j)) * _ - _‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by norm_num)
      _ ≤ 16 * ∑ _α : Fin 6 → Fin J₀, ((nativeQCumulant_chebRep hl 6).norm *
            (K_6d * ((h : ℝ) + 1) ^ 26 * coarseMeshDiam hl hJ * (J₀ : ℝ)⁻¹ ^ 6)) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun α _ => ?_) (by norm_num)
          rw [← mul_sub, ← Complex.ofReal_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul (nativeCumulantCellAvg_norm_le hl hJ₀ (by decide : 1 ≤ 6) _) (hdisc hJ₀ hJ hτ0 hb h α m n).2 (abs_nonneg _) hcK6_nn
      _ = 16 * ((J₀ : ℝ) ^ 6 * ((nativeQCumulant_chebRep hl 6).norm *
            (K_6d * ((h : ℝ) + 1) ^ 26 * coarseMeshDiam hl hJ * (J₀ : ℝ)⁻¹ ^ 6))) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard6]
      _ = K_fast * ((h : ℝ) + 1) ^ 26 * coarseMeshDiam hl hJ := by
          dsimp only [K_fast]; generalize ((h : ℝ) + 1) = H1; field_simp [hJ₀ne]
  have hdisc_op : hsNorm s (fun m : HeadIdx4 h => ∑ n : HeadIdx4 h, (M6_k6 m n - M6_cont m n) * ξ n) ≤
      K_fast * ((h : ℝ) + 1) ^ (4 * s + 34) * coarseMeshDiam hl hJ * hsNorm s ξ := by
    refine (op_hsNorm_le_of_entry_bound s h (fun m n => M6_k6 m n - M6_cont m n)
      (by have := coarseMeshDiam_nonneg hl hJ; dsimp only [K_fast]; positivity) hdisc_entry ξ).trans_eq ?_
    rw [show 4 * s + 34 = 26 + (4 * s + 8) by omega, pow_add]; generalize ((h : ℝ) + 1) = H1; ring
  -- Step 2: Unified 3-index majorant and per-term `H^s → H^s` operator bound via `tensor4_sub_hs_op_bound`:
  let maj3 (t : (Fin 4 → ℕ) × (Fin 4 → ℕ) × (Fin 6 → ℕ)) : ℝ :=
    (|cG4.coeff t.1| * ∏ i : Fin 4, ((t.1 i : ℝ) + 1) ^ P_deg) *
    (|cG4.coeff t.2.1| * ∏ j : Fin 4, ((t.2.1 j : ℝ) + 1) ^ P_deg) *
    (|cB6.coeff t.2.2| * ∏ k : Fin 6, ((t.2.2 k : ℝ) + 1) ^ P_deg)
  have hsum_maj3 : Summable maj3 := by
    have h2 : Summable (fun q : (Fin 4 → ℕ) × (Fin 6 → ℕ) =>
        (|cG4.coeff q.1| * ∏ j : Fin 4, ((q.1 j : ℝ) + 1) ^ P_deg) *
        (|cB6.coeff q.2| * ∏ k : Fin 6, ((q.2 k : ℝ) + 1) ^ P_deg)) :=
      hsumG.mul_of_nonneg hsumK (fun _ => by positivity) (fun _ => by positivity)
    exact (hsumG.mul_of_nonneg h2 (fun _ => by positivity) (fun _ => by positivity)).congr fun t => by dsimp only [maj3]; ring
  have htsum_maj3 : (∑' t, maj3 t) = S_G ^ 2 * S_K := by
    have hgn : Summable (fun l : Fin 4 → ℕ => ‖|cG4.coeff l| * ∏ i : Fin 4, ((l i : ℝ) + 1) ^ P_deg‖) :=
      hsumG.congr fun _ => (Real.norm_of_nonneg (by positivity)).symm
    have hkn : Summable (fun ps : Fin 6 → ℕ => ‖|cB6.coeff ps| * ∏ k : Fin 6, ((ps k : ℝ) + 1) ^ P_deg‖) :=
      hsumK.congr fun _ => (Real.norm_of_nonneg (by positivity)).symm
    have h2n : Summable (fun q : (Fin 4 → ℕ) × (Fin 6 → ℕ) =>
        ‖(|cG4.coeff q.1| * ∏ j : Fin 4, ((q.1 j : ℝ) + 1) ^ P_deg) *
         (|cB6.coeff q.2| * ∏ k : Fin 6, ((q.2 k : ℝ) + 1) ^ P_deg)‖) :=
      (hgn.mul_of_nonneg hkn (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)).congr fun _ => (norm_mul _ _).symm
    have h1 := tsum_mul_tsum_of_summable_norm hgn h2n
    have h2 := tsum_mul_tsum_of_summable_norm hgn hkn
    rw [← h2] at h1
    calc ∑' t, maj3 t = ∑' t : (Fin 4 → ℕ) × (Fin 4 → ℕ) × (Fin 6 → ℕ),
            (|cG4.coeff t.1| * ∏ i, ((t.1 i : ℝ) + 1) ^ P_deg) *
            ((|cG4.coeff t.2.1| * ∏ j, ((t.2.1 j : ℝ) + 1) ^ P_deg) * (|cB6.coeff t.2.2| * ∏ k, ((t.2.2 k : ℝ) + 1) ^ P_deg)) :=
          tsum_congr fun t => by dsimp only [maj3]; ring
      _ = S_G * (S_G * S_K) := h1.symm
      _ = S_G ^ 2 * S_K := by ring
  let coeff3 (t : (Fin 4 → ℕ) × (Fin 4 → ℕ) × (Fin 6 → ℕ)) : ℝ := 16 * cG4.coeff t.1 * cG4.coeff t.2.1 * cB6.coeff t.2.2
  let termPM (t : (Fin 4 → ℕ) × (Fin 4 → ℕ) × (Fin 6 → ℕ)) (m n : HeadIdx4 h) : ℝ :=
    coeff3 t * ∑ r ∈ box4 t.1, ∑ r' ∈ box4 t.2.1, ∑ qs ∈ box6 t.2.2,
      (∏ i : Fin 4, chebToQHCoeff hl (t.1 i) (r i)) * (∏ j : Fin 4, chebToQHCoeff hl (t.2.1 j) (r' j)) *
      (∏ k : Fin 6, chebToQHCoeff hl (t.2.2 k) (qs k)) * ∏ i : Fin 4, pmB6Factor hl hJ₀ τ b r r' qs m n i
  let termNat (t : (Fin 4 → ℕ) × (Fin 4 → ℕ) × (Fin 6 → ℕ)) (m n : HeadIdx4 h) : ℝ :=
    coeff3 t * ∑ r ∈ box4 t.1, ∑ r' ∈ box4 t.2.1, ∑ qs ∈ box6 t.2.2,
      (∏ i : Fin 4, chebToQHCoeff hl (t.1 i) (r i)) * (∏ j : Fin 4, chebToQHCoeff hl (t.2.1 j) (r' j)) *
      (∏ k : Fin 6, chebToQHCoeff hl (t.2.2 k) (qs k)) * ∏ i : Fin 4, nativeB6Factor hl θ r r' qs m n i
  let termDiff (t : (Fin 4 → ℕ) × (Fin 4 → ℕ) × (Fin 6 → ℕ)) (m n : HeadIdx4 h) : ℝ :=
    termPM t m n - termNat t m n
  let B_t (t : (Fin 4 → ℕ) × (Fin 4 → ℕ) × (Fin 6 → ℕ)) : ℝ :=
    (C_env * θ ^ (-(4 * s + 18 : ℤ)) * (coarseMeshDiam hl hJ₀ ^ 2 + τ⁻¹) * hsNorm s ξ) * maj3 t
  have hB_t_nn : ∀ t, 0 ≤ B_t t := fun t => by
    dsimp only [B_t, maj3]
    have := zpow_nonneg hθpos.le (-(4 * s + 18 : ℤ)); have := hsNorm_nonneg s ξ; positivity
  -- Helper: 1D bounds for `pmB6Factor` and `nativeB6Factor` and their difference, yielding per-`t` operator bound:
  have htermDiff_op : ∀ t : (Fin 4 → ℕ) × (Fin 4 → ℕ) × (Fin 6 → ℕ),
      hsNorm s (fun m : HeadIdx4 h => ∑ n : HeadIdx4 h, (termDiff t m n : ℂ) * ξ n) ≤ B_t t := by
    rintro ⟨l, l', ps⟩
    have hpull : (fun m : HeadIdx4 h => ∑ n : HeadIdx4 h, (termDiff (l, l', ps) m n : ℂ) * ξ n) =
        fun m => (coeff3 (l, l', ps) : ℂ) *
          ∑ r ∈ box4 l, ∑ r' ∈ box4 l', ∑ qs ∈ box6 ps,
            (((∏ i, chebToQHCoeff hl (l i) (r i)) * (∏ j, chebToQHCoeff hl (l' j) (r' j)) *
              (∏ k, chebToQHCoeff hl (ps k) (qs k)) : ℝ) : ℂ) *
            ∑ n : HeadIdx4 h,
              (((∏ i : Fin 4, pmB6Factor hl hJ₀ τ b r r' qs m n i : ℝ) : ℂ) -
               ((∏ i : Fin 4, nativeB6Factor hl θ r r' qs m n i : ℝ) : ℂ)) * ξ n := by
      funext m; dsimp only [termDiff, termPM, termNat]
      have hsub_t : ∀ n : HeadIdx4 h,
          ((coeff3 (l, l', ps) * ∑ r ∈ box4 l, ∑ r' ∈ box4 l', ∑ qs ∈ box6 ps,
              (∏ i, chebToQHCoeff hl (l i) (r i)) * (∏ j, chebToQHCoeff hl (l' j) (r' j)) *
              (∏ k, chebToQHCoeff hl (ps k) (qs k)) * ∏ i, pmB6Factor hl hJ₀ τ b r r' qs m n i) -
           (coeff3 (l, l', ps) * ∑ r ∈ box4 l, ∑ r' ∈ box4 l', ∑ qs ∈ box6 ps,
              (∏ i, chebToQHCoeff hl (l i) (r i)) * (∏ j, chebToQHCoeff hl (l' j) (r' j)) *
              (∏ k, chebToQHCoeff hl (ps k) (qs k)) * ∏ i, nativeB6Factor hl θ r r' qs m n i)) =
          coeff3 (l, l', ps) * ∑ r ∈ box4 l, ∑ r' ∈ box4 l', ∑ qs ∈ box6 ps,
            ((∏ i, chebToQHCoeff hl (l i) (r i)) * (∏ j, chebToQHCoeff hl (l' j) (r' j)) *
             (∏ k, chebToQHCoeff hl (ps k) (qs k))) *
            ((∏ i, pmB6Factor hl hJ₀ τ b r r' qs m n i) - (∏ i, nativeB6Factor hl θ r r' qs m n i)) := fun n => by
        rw [← mul_sub, ← Finset.sum_sub_distrib]; congr 1
        refine Finset.sum_congr rfl fun r _ => ?_; rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun r' _ => ?_; rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun qs _ => by ring
      simp_rw [hsub_t, Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_sub, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r' _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun qs _ => ?_
      exact Finset.sum_congr rfl fun n _ => by ring
    rw [hpull, hsNorm_smul_complex, Complex.norm_real, Real.norm_eq_abs]
    have hbox_le : ∀ r ∈ box4 l, ∀ r' ∈ box4 l', ∀ qs ∈ box6 ps,
        hsNorm s (fun m : HeadIdx4 h =>
          (((∏ i, chebToQHCoeff hl (l i) (r i)) * (∏ j, chebToQHCoeff hl (l' j) (r' j)) *
            (∏ k, chebToQHCoeff hl (ps k) (qs k)) : ℝ) : ℂ) *
          ∑ n : HeadIdx4 h, (((∏ i, pmB6Factor hl hJ₀ τ b r r' qs m n i : ℝ) : ℂ) -
            ((∏ i, nativeB6Factor hl θ r r' qs m n i : ℝ) : ℂ)) * ξ n) ≤
        (2 * D_pair * M_pair * M_rk1 ^ 2 + 2 * M_pair ^ 2 * D_rk1 * M_rk1) *
          θ ^ (-(4 * s + 18 : ℤ)) * (coarseMeshDiam hl hJ₀ ^ 2 + τ⁻¹) *
          (∏ i : Fin 4, ((l i : ℝ) + 1) ^ (s + 6)) * (∏ j : Fin 4, ((l' j : ℝ) + 1) ^ (s + 5)) *
          (∏ k : Fin 6, ((ps k : ℝ) + 1) ^ (s + 4)) * hsNorm s ξ := fun r hr r' hr' qs hqs =>
      b6_hbox_le hl s h hJ₀ hτ hb hθ1 hCd1_pos hCp2_pos hCc1s_pos hCc10_pos hC2s_pos hC20_pos
        (hpmPair hJ₀ hτ hb hθ1 h) (hpmPairSub hJ₀ hτ hb hθ1 h)
        (hpmCell_s hJ₀ hτ hb hθ1 h) (hpmCell_0 hJ₀ hτ hb hθ1 h)
        (hpmCellSub_s hJ₀ hτ hb hθ1 h) (hpmCellSub_0 hJ₀ hτ hb hθ1 h)
        l l' r r' ps qs
        (fun i => by exact_mod_cast Nat.add_le_add_right (Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp hr i))) 1)
        (fun j => by exact_mod_cast Nat.add_le_add_right (Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp hr' j))) 1)
        (fun k => by exact_mod_cast Nat.add_le_add_right (Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp hqs k))) 1)
        ξ
    have hsum_box : hsNorm s (fun m : HeadIdx4 h => ∑ r ∈ box4 l, ∑ r' ∈ box4 l', ∑ qs ∈ box6 ps,
          (((∏ i, chebToQHCoeff hl (l i) (r i)) * (∏ j, chebToQHCoeff hl (l' j) (r' j)) *
            (∏ k, chebToQHCoeff hl (ps k) (qs k)) : ℝ) : ℂ) *
          ∑ n : HeadIdx4 h, (((∏ i, pmB6Factor hl hJ₀ τ b r r' qs m n i : ℝ) : ℂ) -
            ((∏ i, nativeB6Factor hl θ r r' qs m n i : ℝ) : ℂ)) * ξ n) ≤
        ((box4 l).card : ℝ) * ((box4 l').card : ℝ) * ((box6 ps).card : ℝ) *
          ((2 * D_pair * M_pair * M_rk1 ^ 2 + 2 * M_pair ^ 2 * D_rk1 * M_rk1) *
            θ ^ (-(4 * s + 18 : ℤ)) * (coarseMeshDiam hl hJ₀ ^ 2 + τ⁻¹) *
            (∏ i : Fin 4, ((l i : ℝ) + 1) ^ (s + 6)) * (∏ j : Fin 4, ((l' j : ℝ) + 1) ^ (s + 5)) *
            (∏ k : Fin 6, ((ps k : ℝ) + 1) ^ (s + 4)) * hsNorm s ξ) := by
      refine (hsNorm_sum_le s (box4 l) _).trans ?_
      calc ∑ r ∈ box4 l, hsNorm s _
          ≤ ∑ r ∈ box4 l, ∑ r' ∈ box4 l', ∑ qs ∈ box6 ps, hsNorm s _ :=
            Finset.sum_le_sum fun r _ => (hsNorm_sum_le s (box4 l') _).trans
              (Finset.sum_le_sum fun r' _ => hsNorm_sum_le s (box6 ps) _)
        _ ≤ ∑ _r ∈ box4 l, ∑ _r' ∈ box4 l', ∑ _qs ∈ box6 ps, _ :=
            Finset.sum_le_sum fun r hr => Finset.sum_le_sum fun r' hr' => Finset.sum_le_sum fun qs hqs => hbox_le r hr r' hr' qs hqs
        _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    refine (mul_le_mul_of_nonneg_left hsum_box (abs_nonneg _)).trans ?_
    have hcard4 : ∀ q : Fin 4 → ℕ, ((box4 q).card : ℝ) = ∏ i : Fin 4, ((q i : ℝ) + 1) := fun q => by
      dsimp only [box4]; rw [Fintype.card_piFinset]; push_cast; exact Finset.prod_congr rfl fun i _ => by simp
    have hcard6 : ((box6 ps).card : ℝ) = ∏ k : Fin 6, ((ps k : ℝ) + 1) := by
      dsimp only [box6]; rw [Fintype.card_piFinset]; push_cast; exact Finset.prod_congr rfl fun k _ => by simp
    rw [hcard4 l, hcard4 l', hcard6]
    have hl_le : (∏ i : Fin 4, ((l i : ℝ) + 1)) * (∏ i : Fin 4, ((l i : ℝ) + 1) ^ (s + 6)) ≤
        ∏ i : Fin 4, ((l i : ℝ) + 1) ^ P_deg := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_le_prod (fun _ _ => by positivity) fun i _ => by
        rw [← pow_succ']; exact pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) (l i)]) (by dsimp only [P_deg]; omega)
    have hl'_le : (∏ j : Fin 4, ((l' j : ℝ) + 1)) * (∏ j : Fin 4, ((l' j : ℝ) + 1) ^ (s + 5)) ≤
        ∏ j : Fin 4, ((l' j : ℝ) + 1) ^ P_deg := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_le_prod (fun _ _ => by positivity) fun j _ => by
        rw [← pow_succ']; exact pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) (l' j)]) (by dsimp only [P_deg]; omega)
    have hps_le : (∏ k : Fin 6, ((ps k : ℝ) + 1)) * (∏ k : Fin 6, ((ps k : ℝ) + 1) ^ (s + 4)) ≤
        ∏ k : Fin 6, ((ps k : ℝ) + 1) ^ P_deg := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_le_prod (fun _ _ => by positivity) fun k _ => by
        rw [← pow_succ']; exact pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) (ps k)]) (by dsimp only [P_deg]; omega)
    dsimp only [coeff3, B_t, maj3, C_env]
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 16)]
    have hθz := zpow_nonneg hθpos.le (-(4 * s + 18 : ℤ))
    have hξnn := hsNorm_nonneg s ξ
    have hWnn : 0 ≤ 16 * (2 * D_pair * M_pair * M_rk1 ^ 2 + 2 * M_pair ^ 2 * D_rk1 * M_rk1) *
        θ ^ (-(4 * s + 18 : ℤ)) * (coarseMeshDiam hl hJ₀ ^ 2 + τ⁻¹) * hsNorm s ξ := by positivity
    have hre_op : ∀ (a b c d e f g h1 h2 : ℝ),
        a * b * c * (d * e * f * (g * h1 * h2)) =
        g * (a * (d * h1)) * (b * (e * h2)) * (c * f) := by intros; ring
    have hP1 : (∏ i : Fin 4, ((l i : ℝ) + 1)) * (∏ i : Fin 4, ((l i : ℝ) + 1) ^ (s + 6)) ≥ 0 := by positivity
    have hP2 : (∏ j : Fin 4, ((l' j : ℝ) + 1)) * (∏ j : Fin 4, ((l' j : ℝ) + 1) ^ (s + 5)) ≥ 0 := by positivity
    have hP3 : (∏ k : Fin 6, ((ps k : ℝ) + 1)) * (∏ k : Fin 6, ((ps k : ℝ) + 1) ^ (s + 4)) ≥ 0 := by positivity
    have hstep1 : |cG4.coeff l| * ((∏ i : Fin 4, ((l i : ℝ) + 1)) * (∏ i : Fin 4, ((l i : ℝ) + 1) ^ (s + 6))) ≤
        |cG4.coeff l| * (∏ i : Fin 4, ((l i : ℝ) + 1) ^ P_deg) :=
      mul_le_mul_of_nonneg_left hl_le (abs_nonneg _)
    have hstep2 : |cG4.coeff l'| * ((∏ j : Fin 4, ((l' j : ℝ) + 1)) * (∏ j : Fin 4, ((l' j : ℝ) + 1) ^ (s + 5))) ≤
        |cG4.coeff l'| * (∏ j : Fin 4, ((l' j : ℝ) + 1) ^ P_deg) :=
      mul_le_mul_of_nonneg_left hl'_le (abs_nonneg _)
    have hstep3 : |cB6.coeff ps| * ((∏ k : Fin 6, ((ps k : ℝ) + 1)) * (∏ k : Fin 6, ((ps k : ℝ) + 1) ^ (s + 4))) ≤
        |cB6.coeff ps| * (∏ k : Fin 6, ((ps k : ℝ) + 1) ^ P_deg) :=
      mul_le_mul_of_nonneg_left hps_le (abs_nonneg _)
    have hcomb := mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hstep1 hWnn) hstep2
        (mul_nonneg (abs_nonneg _) hP2) (by positivity)) hstep3
        (mul_nonneg (abs_nonneg _) hP3) (by positivity)
    refine (le_of_eq ?_).trans (hcomb.trans (le_of_eq ?_))
    · ring
    · ring
  -- Entrywise identity AND summability of `termDiff`:
  have hentry_and_sum : ∀ m n : HeadIdx4 h,
      Summable (fun t => termDiff t m n) ∧ M6_cont m n - (nativeMatB6 hl h θ m n : ℂ) = ∑' t, (termDiff t m n : ℂ) := by
    intro m n
    have hM6_cont_pair : Summable (fun t => termPM t m n) ∧ M6_cont m n = ((∑' t, termPM t m n : ℝ) : ℂ) :=
      b6_M6_cont_eq_tsum hl s h hJ₀ hτ0 hb m n
    have hnat_eq := nativeMatB6_eq_tsum hl h hθpos.le m n
    have hsum_nat : Summable (fun t => termNat t m n) :=
      b6_termNat_summable hl s h hθpos.le m n
    refine ⟨hM6_cont_pair.1.sub hsum_nat, ?_⟩
    rw [hM6_cont_pair.2, hnat_eq, ← Complex.ofReal_sub, ← hM6_cont_pair.1.tsum_sub hsum_nat, Complex.ofReal_tsum]
  -- Step 3: Sum `htermDiff_op` over `t` via `hsNorm_tsum_le`:
  have hcont_op : hsNorm s (fun m : HeadIdx4 h => ∑ n : HeadIdx4 h, (M6_cont m n - (nativeMatB6 hl h θ m n : ℂ)) * ξ n) ≤
      K_slow * θ ^ (-(4 * s + 18 : ℤ)) * (coarseMeshDiam hl hJ₀ ^ 2 + τ⁻¹) * hsNorm s ξ := by
    have hrew : (fun m : HeadIdx4 h => ∑ n : HeadIdx4 h, (M6_cont m n - (nativeMatB6 hl h θ m n : ℂ)) * ξ n) =
        fun m => ∑' t : (Fin 4 → ℕ) × (Fin 4 → ℕ) × (Fin 6 → ℕ), ∑ n : HeadIdx4 h, (termDiff t m n : ℂ) * ξ n := by
      funext m
      have hsc : ∀ n : HeadIdx4 h, Summable (fun t => (termDiff t m n : ℂ) * ξ n) :=
        fun n => (Complex.ofRealCLM.summable (hentry_and_sum m n).1).mul_right (ξ n)
      simp_rw [(hentry_and_sum m _).2]
      rw [Summable.tsum_finsetSum (fun n _ => hsc n)]
      exact Finset.sum_congr rfl fun n _ => (tsum_mul_right).symm
    rw [hrew]
    have hf_sum : ∀ m : HeadIdx4 h, Summable (fun t => ∑ n : HeadIdx4 h, (termDiff t m n : ℂ) * ξ n) :=
      fun m => summable_sum fun n _ => (Complex.ofRealCLM.summable (hentry_and_sum m n).1).mul_right (ξ n)
    calc hsNorm s _ ≤ ∑' t, B_t t := hsNorm_tsum_le s _ B_t hf_sum (hsum_maj3.mul_left _) hB_t_nn htermDiff_op
      _ = K_slow * θ ^ (-(4 * s + 18 : ℤ)) * (coarseMeshDiam hl hJ₀ ^ 2 + τ⁻¹) * hsNorm s ξ := by
          dsimp only [B_t, K_slow]; rw [tsum_mul_left, htsum_maj3]; ring
  have hsplit : (fun m : HeadIdx4 h => ∑ n : HeadIdx4 h, (M6_k6 m n - (nativeMatB6 hl h θ m n : ℂ)) * ξ n) =
      fun m => (∑ n : HeadIdx4 h, (M6_cont m n - (nativeMatB6 hl h θ m n : ℂ)) * ξ n) +
               (∑ n : HeadIdx4 h, (M6_k6 m n - M6_cont m n) * ξ n) := by
    funext m; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun n _ => by ring
  rw [hsplit]
  have h1 := (hsNorm_add_le s _ _).trans (add_le_add hcont_op hdisc_op)
  have hθnn := zpow_nonneg hθpos.le (-(4 * s + 18 : ℤ))
  have hd_nn := coarseMeshDiam_nonneg hl hJ; have hξnn := hsNorm_nonneg s ξ
  have htail_nn : 0 ≤ coarseMeshDiam hl hJ₀ ^ 2 + τ⁻¹ := by positivity
  have hH_nn : (0 : ℝ) ≤ ((h : ℝ) + 1) ^ (4 * s + 34) := by positivity
  refine h1.trans ?_
  have hKs_nn : 0 ≤ K_slow := by dsimp only [K_slow]; positivity
  have hKf_nn : 0 ≤ K_fast := by dsimp only [K_fast]; positivity
  have hK1_le : K_slow ≤ C_B6 := by dsimp only [C_B6]; linarith
  have hK2_le : K_fast ≤ C_B6 := by dsimp only [C_B6]; linarith
  have ha : K_slow * θ ^ (-(4 * s + 18 : ℤ)) * (coarseMeshDiam hl hJ₀ ^ 2 + τ⁻¹) * hsNorm s ξ ≤
      C_B6 * (θ ^ (-(4 * s + 18 : ℤ)) * (coarseMeshDiam hl hJ₀ ^ 2 + τ⁻¹)) * hsNorm s ξ := by
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK1_le hθnn) htail_nn) hξnn
    linarith
  have hb : K_fast * ((h : ℝ) + 1) ^ (4 * s + 34) * coarseMeshDiam hl hJ * hsNorm s ξ ≤
      C_B6 * (((h : ℝ) + 1) ^ (4 * s + 34) * coarseMeshDiam hl hJ) * hsNorm s ξ := by
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK2_le hH_nn) hd_nn) hξnn
    linarith
  linarith


end BZeroHLoss

end SixBirdsBH.Replica.Gravitational.WallChart
