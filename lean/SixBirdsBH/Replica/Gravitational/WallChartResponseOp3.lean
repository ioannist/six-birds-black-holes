import SixBirdsBH.Replica.Gravitational.WallChartResponseOp2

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

/-! ### Section 3: Unified `A1` / `A2` Zero-`h`-Loss, Zero-`J₀`-Loss Comparison -/

section UnifiedA1A2

/-- Exact Chebyshev-`q`-Hermite `tsum` expansion of the real coarse cell average of any `ChebRep` function `f`
(used for both `k = 4` in `A1`/`A2`/`B` and `k = 6` in `B`). -/
theorem chebRep_cellAvg_eq_tsum {lam : ℝ} (hl : 0 < lam) {k : ℕ} {f : (Fin k → ℝ) → ℝ}
    (c : ChebRep lam k (chebR lam) f) {J₀ : ℕ} (hJ₀ : 0 < J₀) (αs : Fin k → Fin J₀) :
    let box (ps : Fin k → ℕ) : Finset (Fin k → ℕ) := Fintype.piFinset fun i => Finset.range (ps i + 1)
    ((J₀ : ℝ) ^ k * ∫ xs : Fin k → ℝ, f xs * ∏ i : Fin k, coarseCellInd hl hJ₀ (αs i) (xs i)
        ∂(Measure.pi fun _ : Fin k => (qLaw hl : Measure ℝ))) =
    ∑' ps : Fin k → ℕ, c.coeff ps *
      ∑ qs ∈ box ps, (∏ i : Fin k, chebToQHCoeff hl (ps i) (qs i)) *
        ∏ i : Fin k, cellProbAvg hl hJ₀ (αs i) (orthoQHermite lam (qs i)) := by
  intro box
  let μ : Measure ℝ := qLaw hl
  let μk : Measure (Fin k → ℝ) := Measure.pi fun _ : Fin k => μ
  haveI : IsProbabilityMeasure μ := inferInstance
  haveI : IsProbabilityMeasure μk := inferInstance
  have hR : 1 < chebR lam := chebR_gt_one hl
  have ha : 0 < bohrRawRadius lam := (bohr_raw_radius_lt_wall hl).1
  let g (ps : Fin k → ℕ) (xs : Fin k → ℝ) : ℝ :=
    (c.coeff ps * ∏ i : Fin k, (T ℝ (ps i : ℤ)).eval (xs i / bohrRawRadius lam)) *
      ∏ i : Fin k, coarseCellInd hl hJ₀ (αs i) (xs i)
  have hI_ae : ∀ᵐ xs : Fin k → ℝ ∂μk, ∀ i : Fin k, xs i ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) :=
    ae_all_iff.mpr fun i =>
      (MeasureTheory.measurePreserving_eval (fun _ : Fin k => μ) i).quasiMeasurePreserving.ae (qLaw_ae_mem_Icc hl)
  have hind_meas : ∀ i : Fin k, Measurable (fun xs : Fin k → ℝ => coarseCellInd hl hJ₀ (αs i) (xs i)) := fun i =>
    (coarseCellInd_measurable hl hJ₀ (αs i)).comp (measurable_pi_apply i)
  have hg_meas : ∀ ps : Fin k → ℕ, AEStronglyMeasurable (g ps) μk := fun ps => by
    have h1 : Measurable (fun xs : Fin k → ℝ =>
        c.coeff ps * ∏ i : Fin k, (T ℝ (ps i : ℤ)).eval (xs i / bohrRawRadius lam)) :=
      (continuous_const.mul (continuous_finset_prod _ fun i _ =>
        ((T ℝ (ps i : ℤ)).continuous).comp ((continuous_apply i).div_const _))).measurable
    exact (h1.mul (Finset.measurable_prod _ fun i _ => hind_meas i)).aestronglyMeasurable
  have hg_bd : ∀ ps : Fin k → ℕ, ∀ᵐ xs : Fin k → ℝ ∂μk, ‖g ps xs‖ ≤ |c.coeff ps| := fun ps =>
    hI_ae.mono fun xs hxs => by
      dsimp only [g]; rw [Real.norm_eq_abs, abs_mul, abs_mul, Finset.abs_prod, Finset.abs_prod]
      have hT : (∏ i : Fin k, |(T ℝ (ps i : ℤ)).eval (xs i / bohrRawRadius lam)|) ≤ 1 :=
        Finset.prod_le_one (fun _ _ => abs_nonneg _) fun i _ =>
          abs_eval_T_real_le_one _ (by rw [abs_div, abs_of_pos ha, div_le_one ha, abs_le]; exact hxs i)
      have hInd : (∏ i : Fin k, |coarseCellInd hl hJ₀ (αs i) (xs i)|) ≤ 1 :=
        Finset.prod_le_one (fun _ _ => abs_nonneg _) fun i _ =>
          (abs_of_nonneg (coarseCellInd_bounds hl hJ₀ (αs i) (xs i)).1).trans_le (coarseCellInd_bounds hl hJ₀ (αs i) (xs i)).2
      calc |c.coeff ps| * _ * _ ≤ (|c.coeff ps| * 1) * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hT (abs_nonneg _)) hInd (by positivity) (by positivity)
        _ = |c.coeff ps| := by ring
  have hg_int : ∀ ps : Fin k → ℕ, Integrable (g ps) μk := fun ps =>
    Integrable.of_bound (hg_meas ps) |c.coeff ps| (hg_bd ps)
  have hsum_c : Summable (fun ps : Fin k → ℕ => |c.coeff ps|) :=
    c.summable_weighted.of_nonneg_of_le (fun _ => abs_nonneg _) fun ps =>
      le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ hR.le)
  have hae_eq : (fun xs : Fin k → ℝ => f xs * ∏ i : Fin k, coarseCellInd hl hJ₀ (αs i) (xs i)) =ᵐ[μk]
      fun xs => ∑' ps : Fin k → ℕ, g ps xs :=
    hI_ae.mono fun xs hxs => by dsimp only [g]; rw [tsum_mul_right, ← c.eq_eval xs hxs]
  rw [integral_congr_ae hae_eq, MeasureTheory.integral_tsum hg_meas (by
    refine ne_of_lt (lt_of_le_of_lt (ENNReal.tsum_le_tsum (g := fun ps => ENNReal.ofReal |c.coeff ps|) fun ps => ?_) ?_)
    · rw [← ofReal_integral_norm_eq_lintegral_enorm (hg_int ps)]
      exact ENNReal.ofReal_le_ofReal (by
        calc ∫ xs, ‖g ps xs‖ ∂μk ≤ ∫ _xs, |c.coeff ps| ∂μk :=
              integral_mono_ae (hg_int ps).norm (integrable_const _) (hg_bd ps)
          _ = |c.coeff ps| := by simp [MeasureTheory.integral_const, probReal_univ])
    · rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => abs_nonneg _) hsum_c]
      exact ENNReal.ofReal_lt_top), ← tsum_mul_left]
  refine tsum_congr fun ps => ?_
  have hrew : g ps = fun xs => c.coeff ps * ∏ i : Fin k,
      ((T ℝ (ps i : ℤ)).eval (xs i / bohrRawRadius lam) * coarseCellInd hl hJ₀ (αs i) (xs i)) := by
    funext xs; dsimp only [g]; rw [mul_assoc, ← Finset.prod_mul_distrib]
  rw [hrew, integral_const_mul,
    MeasureTheory.integral_fintype_prod_eq_prod (f := fun (i : Fin k) (x : ℝ) =>
      (T ℝ (ps i : ℤ)).eval (x / bohrRawRadius lam) * coarseCellInd hl hJ₀ (αs i) x)]
  have h1d : ∀ i : Fin k, (J₀ : ℝ) * ∫ x, (T ℝ (ps i : ℤ)).eval (x / bohrRawRadius lam) * coarseCellInd hl hJ₀ (αs i) x ∂μ =
      ∑ q ∈ Finset.range (ps i + 1), chebToQHCoeff hl (ps i) q * cellProbAvg hl hJ₀ (αs i) (orthoQHermite lam q) := by
    intro i
    have hae : (fun x => (T ℝ (ps i : ℤ)).eval (x / bohrRawRadius lam) * coarseCellInd hl hJ₀ (αs i) x) =ᵐ[μ]
        fun x => ∑ q ∈ Finset.range (ps i + 1), chebToQHCoeff hl (ps i) q *
          (coarseCellInd hl hJ₀ (αs i) x * orthoQHermite lam q x) :=
      (qLaw_ae_mem_Icc hl).mono fun x hx => by
        dsimp only
        rw [chebT_eq_sum_orthoQHermite hl (ps i) hx, Finset.sum_mul]
        exact Finset.sum_congr rfl fun q _ => by rw [mul_assoc, mul_comm (orthoQHermite lam q x)]; rfl
    rw [integral_congr_ae hae, integral_finset_sum _ fun q _ => by
      have hint : Integrable (fun x => coarseCellInd hl hJ₀ (αs i) x * orthoQHermite lam q x) μ := by
        refine Integrable.of_bound
          ((coarseCellInd_measurable hl hJ₀ (αs i)).mul (orthoQHermite_continuous lam q).measurable).aestronglyMeasurable
          (qHermiteConst lam * ((q : ℝ) + 1)) ((qLaw_ae_mem_Icc hl).mono fun x hx => ?_)
        rw [Real.norm_eq_abs, abs_mul]
        have h1 : |coarseCellInd hl hJ₀ (αs i) x| ≤ 1 :=
          (abs_of_nonneg (coarseCellInd_bounds hl hJ₀ (αs i) x).1).trans_le (coarseCellInd_bounds hl hJ₀ (αs i) x).2
        exact (mul_le_mul h1 (orthoQHermite_abs_le hl q hx) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
      exact hint.const_mul _, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [integral_const_mul]; unfold cellProbAvg; ring
  have hprod_J₀ : (J₀ : ℝ) ^ k * (c.coeff ps * ∏ i : Fin k, ∫ x, (T ℝ (ps i : ℤ)).eval (x / bohrRawRadius lam) * coarseCellInd hl hJ₀ (αs i) x ∂μ) =
      c.coeff ps * ∏ i : Fin k, ((J₀ : ℝ) * ∫ x, (T ℝ (ps i : ℤ)).eval (x / bohrRawRadius lam) * coarseCellInd hl hJ₀ (αs i) x ∂μ) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]; ring
  rw [hprod_J₀]; congr 1
  simp_rw [h1d, Finset.prod_univ_sum]
  dsimp only [box]; exact Finset.sum_congr rfl fun qs _ => Finset.prod_mul_distrib

/-- Coordinatewise `q`-Hermite degree assignment for unified `A1` (`isA2 = false`) and `A2` (`isA2 = true`):
the uncoupled coordinate gets `q = 0` (`e_0 = 1`), the three coupled coordinates get `qs 0, qs 1, qs 2`. -/
def aQMode (isA2 : Bool) (qs : Fin 4 → ℕ) (i : Fin 4) : ℕ :=
  if isA2 then (![0, qs 0, qs 1, qs 2] : Fin 4 → ℕ) i else (![qs 0, qs 1, qs 2, 0] : Fin 4 → ℕ) i

/-- Unpaired output slot for unified `A1` (`1`) and `A2` (`2`). -/
def aOutSlot (isA2 : Bool) : Fin 4 := if isA2 then 2 else 1

/-- Slot map `slotN` for unified `A1` (`![0, 4, 2, 3]`) and `A2` (`![0, 1, 4, 3]`). -/
def aSlotN (isA2 : Bool) (j : Fin 4) : Fin 5 :=
  if j = aOutSlot isA2 then 4 else j.castSucc

/-- Cumulant index map `κ_slot : Fin 4 → Fin 5` for unified `A1` (`![0, 1, 2, 4]`) and `A2` (`![1, 2, 3, 4]`). -/
def aKapSlot (isA2 : Bool) (j : Fin 4) : Fin 5 :=
  if isA2 then (![1, 2, 3, 4] : Fin 4 → Fin 5) j else (![0, 1, 2, 4] : Fin 4 → Fin 5) j

/-- 5-variable identity-permutation continuous factor (for `A1`/`A2`). -/
def fiveVarIdContFactor {lam : ℝ} (hl : 0 < lam) {J₀ : ℕ} (hJ₀ : 0 < J₀) (τ b : ℝ)
    (isA2 : Bool) (α : Fin 5 → Fin J₀) (r r' : Fin 4 → ℕ) (m n : HeadIdx4 h) (k : Fin 5) : ℝ :=
  if hk : k.val < 4 then
    let i : Fin 4 := ⟨k.val, hk⟩
    if i = aOutSlot isA2 then
      pmCellCoeff hl hJ₀ τ b (α k) (r i) (m.val i)
    else
      ∑ p ∈ Finset.range (r i + r' i + 1), tripleQH hl (r i) (r' i) p *
        pmPairKernel hl hJ₀ τ b (α k) p (m.val i) (n.val i)
  else
    pmCellCoeff hl hJ₀ τ b (α 4) (r' (aOutSlot isA2)) (n.val (aOutSlot isA2))

/-- 5-variable identity-permutation discrete fine-grid factor (for `A1`/`A2`). -/
def fiveVarIdDiscFactor {lam : ℝ} (hl : 0 < lam) {J₀ J : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J) (τ b : ℝ)
    (isA2 : Bool) (α : Fin 5 → Fin J₀) (r r' : Fin 4 → ℕ) (m n : HeadIdx4 h) (k : Fin 5) : ℝ :=
  let wt := wtPM_pos hl hJ₀ hJ τ b
  if hk : k.val < 4 then
    let i : Fin 4 := ⟨k.val, hk⟩
    if i = aOutSlot isA2 then
      ∑ a : Fin J, wt (α k, a) * orthoQHermite lam (r i) (newCellRep hl hJ a) *
        orthoQHermite lam (m.val i) (newCellRep hl hJ a)
    else
      ∑ a : Fin J, wt (α k, a) * orthoQHermite lam (r i) (newCellRep hl hJ a) *
        orthoQHermite lam (r' i) (newCellRep hl hJ a) *
        orthoQHermite lam (m.val i) (newCellRep hl hJ a) *
        orthoQHermite lam (n.val i) (newCellRep hl hJ a)
  else
    ∑ a : Fin J, wt (α 4, a) * orthoQHermite lam (r' (aOutSlot isA2)) (newCellRep hl hJ a) *
      orthoQHermite lam (n.val (aOutSlot isA2)) (newCellRep hl hJ a)

/-- Exact fine-grid `tsum` expansion for the 5-variable identity-permutation kernel (`A1`/`A2`). -/
theorem fiveVarId_fineSum_eq_tsum {lam : ℝ} (hl : 0 < lam) {J₀ J : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J)
    {τ b : ℝ} (isA2 : Bool) (h : ℕ) (α : Fin 5 → Fin J₀) (m n : HeadIdx4 h) :
    let cG4 := nativeG4_chebRep hl
    let box (q : Fin 4 → ℕ) : Finset (Fin 4 → ℕ) := Fintype.piFinset fun i => Finset.range (q i + 1)
    (∑ a : Fin 5 → Fin J,
      fullDressedBasis4 lam m.val (newCellRep hl hJ (a 0)) (newCellRep hl hJ (a 1))
        (newCellRep hl hJ (a 2)) (newCellRep hl hJ (a 3)) *
      fullDressedBasis4 lam n.val (newCellRep hl hJ (a (aSlotN isA2 0))) (newCellRep hl hJ (a (aSlotN isA2 1)))
        (newCellRep hl hJ (a (aSlotN isA2 2))) (newCellRep hl hJ (a (aSlotN isA2 3))) *
      ∏ k : Fin 5, wtPM_pos hl hJ₀ hJ τ b (α k, a k)) =
    ∑' p : (Fin 4 → ℕ) × (Fin 4 → ℕ),
      cG4.coeff p.1 * cG4.coeff p.2 *
        ∑ r ∈ box p.1, ∑ r' ∈ box p.2,
          (∏ i : Fin 4, chebToQHCoeff hl (p.1 i) (r i)) *
          (∏ j : Fin 4, chebToQHCoeff hl (p.2 j) (r' j)) *
          ∏ k : Fin 5, fiveVarIdDiscFactor hl hJ₀ hJ τ b isA2 α r r' m n k := by
  intro cG4 box
  have hR : 1 < chebR lam := chebR_gt_one hl
  have ha : 0 < bohrRawRadius lam := (bohr_raw_radius_lt_wall hl).1
  let wt := wtPM_pos hl hJ₀ hJ τ b
  let slotM : Fin 4 → Fin 5 := fun i => i.castSucc
  let slotN : Fin 4 → Fin 5 := aSlotN isA2
  let termA (a : Fin 5 → Fin J) (p : (Fin 4 → ℕ) × (Fin 4 → ℕ)) : ℝ :=
    (cG4.coeff p.1 * ∏ i : Fin 4, (T ℝ (p.1 i : ℤ)).eval (newCellRep hl hJ (a (slotM i)) / bohrRawRadius lam)) *
    (cG4.coeff p.2 * ∏ j : Fin 4, (T ℝ (p.2 j : ℤ)).eval (newCellRep hl hJ (a (slotN j)) / bohrRawRadius lam)) *
    (orthoBasis4 lam m.val (fun i => newCellRep hl hJ (a (slotM i))) *
     orthoBasis4 lam n.val (fun j => newCellRep hl hJ (a (slotN j))) *
     ∏ k : Fin 5, wt (α k, a k))
  have h1n : ∀ (a : Fin 5 → Fin J) (sl : Fin 4 → Fin 5),
      Summable (fun l : Fin 4 → ℕ => ‖cG4.coeff l * ∏ i : Fin 4, (T ℝ (l i : ℤ)).eval (newCellRep hl hJ (a (sl i)) / bohrRawRadius lam)‖) :=
    fun a sl => Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun l => by
      rw [Real.norm_eq_abs, abs_mul, Finset.abs_prod]
      have hT : (∏ i : Fin 4, |(T ℝ (l i : ℤ)).eval (newCellRep hl hJ (a (sl i)) / bohrRawRadius lam)|) ≤ 1 :=
        Finset.prod_le_one (fun _ _ => abs_nonneg _) fun i _ =>
          abs_eval_T_real_le_one _ (by rw [abs_div, abs_of_pos ha, div_le_one ha, abs_le]; exact newCellRep_mem hl hJ _)
      exact (mul_le_of_le_one_right (abs_nonneg _) hT).trans (le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ hR.le)))
      cG4.summable_weighted
  have htermA_sum : ∀ a : Fin 5 → Fin J, Summable (termA a) := fun a => by
    have hp_norm : Summable (fun p : (Fin 4 → ℕ) × (Fin 4 → ℕ) =>
        ‖(cG4.coeff p.1 * ∏ i : Fin 4, (T ℝ (p.1 i : ℤ)).eval (newCellRep hl hJ (a (slotM i)) / bohrRawRadius lam)) *
         (cG4.coeff p.2 * ∏ j : Fin 4, (T ℝ (p.2 j : ℤ)).eval (newCellRep hl hJ (a (slotN j)) / bohrRawRadius lam))‖) :=
      ((h1n a slotM).mul_of_nonneg (h1n a slotN) (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)).congr
        fun _ => (norm_mul _ _).symm
    exact (Summable.of_norm hp_norm).mul_right _
  have hpt_a : ∀ a : Fin 5 → Fin J,
      fullDressedBasis4 lam m.val (newCellRep hl hJ (a 0)) (newCellRep hl hJ (a 1))
        (newCellRep hl hJ (a 2)) (newCellRep hl hJ (a 3)) *
      fullDressedBasis4 lam n.val (newCellRep hl hJ (a (slotN 0))) (newCellRep hl hJ (a (slotN 1)))
        (newCellRep hl hJ (a (slotN 2))) (newCellRep hl hJ (a (slotN 3))) *
      ∏ k : Fin 5, wt (α k, a k) = ∑' p : (Fin 4 → ℕ) × (Fin 4 → ℕ), termA a p := by
    intro a
    unfold fullDressedBasis4
    have hvecM : ![newCellRep hl hJ (a 0), newCellRep hl hJ (a 1), newCellRep hl hJ (a 2), newCellRep hl hJ (a 3)] =
        fun i => newCellRep hl hJ (a (slotM i)) := by funext i; fin_cases i <;> rfl
    have hvecN : ![newCellRep hl hJ (a (slotN 0)), newCellRep hl hJ (a (slotN 1)), newCellRep hl hJ (a (slotN 2)),
        newCellRep hl hJ (a (slotN 3))] = fun j => newCellRep hl hJ (a (slotN j)) := by funext j; fin_cases j <;> rfl
    rw [hvecM, hvecN]
    have hG1 := cG4.eq_eval (fun i => newCellRep hl hJ (a (slotM i))) (fun i => newCellRep_mem hl hJ _)
    have hG2 := cG4.eq_eval (fun j => newCellRep hl hJ (a (slotN j))) (fun j => newCellRep_mem hl hJ _)
    have hmul_tsum := (tsum_mul_tsum_of_summable_norm (h1n a slotM) (h1n a slotN)).symm
    dsimp only [termA]
    rw [tsum_mul_right, hmul_tsum, ← hG1, ← hG2]
    simp only [slotM, Fin.castSucc_zero, Fin.castSucc_one,
      show (2 : Fin 4).castSucc = (2 : Fin 5) from rfl,
      show (3 : Fin 4).castSucc = (3 : Fin 5) from rfl]
    ring
  refine (Finset.sum_congr rfl fun a _ => hpt_a a).trans ?_
  rw [← Summable.tsum_finsetSum (fun a _ => htermA_sum a)]
  refine tsum_congr fun ⟨l, l'⟩ => ?_
  let f5 (r r' : Fin 4 → ℕ) (k : Fin 5) (ak : Fin J) : ℝ :=
    if hk : k.val < 4 then
      let i : Fin 4 := ⟨k.val, hk⟩
      if i = aOutSlot isA2 then
        wt (α k, ak) * orthoQHermite lam (r i) (newCellRep hl hJ ak) * orthoQHermite lam (m.val i) (newCellRep hl hJ ak)
      else
        wt (α k, ak) * orthoQHermite lam (r i) (newCellRep hl hJ ak) *
          orthoQHermite lam (r' i) (newCellRep hl hJ ak) *
          orthoQHermite lam (m.val i) (newCellRep hl hJ ak) *
          orthoQHermite lam (n.val i) (newCellRep hl hJ ak)
    else
      wt (α 4, ak) * orthoQHermite lam (r' (aOutSlot isA2)) (newCellRep hl hJ ak) *
        orthoQHermite lam (n.val (aOutSlot isA2)) (newCellRep hl hJ ak)
  have hexp_a : ∀ a : Fin 5 → Fin J, termA a (l, l') =
      cG4.coeff l * cG4.coeff l' *
        ∑ r ∈ box l, ∑ r' ∈ box l',
          (∏ i : Fin 4, chebToQHCoeff hl (l i) (r i)) * (∏ j : Fin 4, chebToQHCoeff hl (l' j) (r' j)) *
          ∏ k : Fin 5, f5 r r' k (a k) := by
    intro a; dsimp only [termA]
    have hTM : (∏ i : Fin 4, (T ℝ (l i : ℤ)).eval (newCellRep hl hJ (a (slotM i)) / bohrRawRadius lam)) =
        ∑ r ∈ box l, (∏ i : Fin 4, chebToQHCoeff hl (l i) (r i)) *
          ∏ i : Fin 4, orthoQHermite lam (r i) (newCellRep hl hJ (a (slotM i))) := by
      have h1 : ∀ i : Fin 4, (T ℝ (l i : ℤ)).eval (newCellRep hl hJ (a (slotM i)) / bohrRawRadius lam) =
          ∑ ri ∈ Finset.range (l i + 1), chebToQHCoeff hl (l i) ri * orthoQHermite lam ri (newCellRep hl hJ (a (slotM i))) :=
        fun i => chebT_eq_sum_orthoQHermite hl (l i) (newCellRep_mem hl hJ _)
      simp_rw [h1, Finset.prod_univ_sum]; dsimp only [box]
      exact Finset.sum_congr rfl fun r _ => Finset.prod_mul_distrib
    have hTN : (∏ j : Fin 4, (T ℝ (l' j : ℤ)).eval (newCellRep hl hJ (a (slotN j)) / bohrRawRadius lam)) =
        ∑ r' ∈ box l', (∏ j : Fin 4, chebToQHCoeff hl (l' j) (r' j)) *
          ∏ j : Fin 4, orthoQHermite lam (r' j) (newCellRep hl hJ (a (slotN j))) := by
      have h1 : ∀ j : Fin 4, (T ℝ (l' j : ℤ)).eval (newCellRep hl hJ (a (slotN j)) / bohrRawRadius lam) =
          ∑ rj ∈ Finset.range (l' j + 1), chebToQHCoeff hl (l' j) rj * orthoQHermite lam rj (newCellRep hl hJ (a (slotN j))) :=
        fun j => chebT_eq_sum_orthoQHermite hl (l' j) (newCellRep_mem hl hJ _)
      simp_rw [h1, Finset.prod_univ_sum]; dsimp only [box]
      exact Finset.sum_congr rfl fun r' _ => Finset.prod_mul_distrib
    rw [hTM, hTN]
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun r' _ => ?_
    unfold orthoBasis4
    have hmk0 : (⟨0, by decide⟩ : Fin 4) = 0 := rfl
    have hmk1 : (⟨1, by decide⟩ : Fin 4) = 1 := rfl
    have hmk2 : (⟨2, by decide⟩ : Fin 4) = 2 := rfl
    have hmk3 : (⟨3, by decide⟩ : Fin 4) = 3 := rfl
    cases isA2 <;>
      · simp only [Fin.prod_univ_four, Fin.prod_univ_five, f5, slotM, slotN, aSlotN, aOutSlot,
          Fin.castSucc_zero, Fin.castSucc_one, Fin.val_zero, Fin.val_one, Fin.val_two,
          show (3 : Fin 5).val = 3 from rfl, show (4 : Fin 5).val = 4 from rfl,
          show (2 : Fin 4).castSucc = (2 : Fin 5) from rfl, show (3 : Fin 4).castSucc = (3 : Fin 5) from rfl,
          Bool.false_eq_true, ↓reduceIte, Fin.reduceEq, show (0 : ℕ) < 4 by decide, show (1 : ℕ) < 4 by decide,
          show (2 : ℕ) < 4 by decide, show (3 : ℕ) < 4 by decide, show ¬((4 : ℕ) < 4) by decide, ↓reduceDIte,
          hmk0, hmk1, hmk2, hmk3]
        ring
  simp_rw [hexp_a]
  rw [← Finset.mul_sum, Finset.sum_comm]
  congr 1; refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r' _ => ?_
  rw [← Finset.mul_sum]; congr 1
  have hprod_eq : (∏ k : Fin 5, fiveVarIdDiscFactor hl hJ₀ hJ τ b isA2 α r r' m n k) =
      ∏ k : Fin 5, ∑ ak : Fin J, f5 r r' k ak := Finset.prod_congr rfl fun k _ => by
    unfold fiveVarIdDiscFactor; dsimp only [f5]
    split_ifs <;> rfl
  rw [hprod_eq, Fintype.prod_sum]

/-- Elementary 5-factor product telescoping bound. -/
private theorem abs_prod5_sub_prod5_le (A B M : Fin 5 → ℝ)
    (hA : ∀ k, |A k| ≤ M k) (hB : ∀ k, |B k| ≤ M k) :
    |(∏ k : Fin 5, A k) - (∏ k : Fin 5, B k)| ≤
      ∑ k : Fin 5, |A k - B k| * ∏ j ∈ Finset.univ.erase k, M j := by
  simp only [Fin.prod_univ_five, Fin.sum_univ_five]
  have htel : A 0 * A 1 * A 2 * A 3 * A 4 - B 0 * B 1 * B 2 * B 3 * B 4 =
      (A 0 - B 0) * A 1 * A 2 * A 3 * A 4 +
      B 0 * (A 1 - B 1) * A 2 * A 3 * A 4 +
      B 0 * B 1 * (A 2 - B 2) * A 3 * A 4 +
      B 0 * B 1 * B 2 * (A 3 - B 3) * A 4 +
      B 0 * B 1 * B 2 * B 3 * (A 4 - B 4) := by ring
  rw [htel]
  have htri5 : ∀ u₁ u₂ u₃ u₄ u₅ : ℝ, |u₁ + u₂ + u₃ + u₄ + u₅| ≤ |u₁| + |u₂| + |u₃| + |u₄| + |u₅| :=
    fun u₁ u₂ u₃ u₄ u₅ => (abs_add_le _ _).trans
      (by linarith [abs_add_le (u₁ + u₂ + u₃) u₄, abs_add_le (u₁ + u₂) u₃, abs_add_le u₁ u₂])
  refine (htri5 _ _ _ _ _).trans ?_
  have he0 : ∏ j ∈ Finset.univ.erase (0 : Fin 5), M j = M 1 * M 2 * M 3 * M 4 := by
    have : (Finset.univ.erase (0 : Fin 5)) = {1, 2, 3, 4} := by decide
    rw [this]; simp [mul_assoc]
  have he1 : ∏ j ∈ Finset.univ.erase (1 : Fin 5), M j = M 0 * M 2 * M 3 * M 4 := by
    have : (Finset.univ.erase (1 : Fin 5)) = {0, 2, 3, 4} := by decide
    rw [this]; simp [mul_assoc]
  have he2 : ∏ j ∈ Finset.univ.erase (2 : Fin 5), M j = M 0 * M 1 * M 3 * M 4 := by
    have : (Finset.univ.erase (2 : Fin 5)) = {0, 1, 3, 4} := by decide
    rw [this]; simp [mul_assoc]
  have he3 : ∏ j ∈ Finset.univ.erase (3 : Fin 5), M j = M 0 * M 1 * M 2 * M 4 := by
    have : (Finset.univ.erase (3 : Fin 5)) = {0, 1, 2, 4} := by decide
    rw [this]; simp [mul_assoc]
  have he4 : ∏ j ∈ Finset.univ.erase (4 : Fin 5), M j = M 0 * M 1 * M 2 * M 3 := by
    have : (Finset.univ.erase (4 : Fin 5)) = {0, 1, 2, 3} := by decide
    rw [this]; simp [mul_assoc]
  rw [he0, he1, he2, he3, he4]
  have hmul5 : ∀ a b c d e a' b' c' d' e' : ℝ,
      |a| ≤ a' → |b| ≤ b' → |c| ≤ c' → |d| ≤ d' → |e| ≤ e' →
      |a * b * c * d * e| ≤ a' * b' * c' * d' * e' := fun a b c d e a' b' c' d' e' ha hb hc hd he => by
    have ha' : 0 ≤ a' := (abs_nonneg a).trans ha
    have hb' : 0 ≤ b' := (abs_nonneg b).trans hb
    have hc' : 0 ≤ c' := (abs_nonneg c).trans hc
    have hd' : 0 ≤ d' := (abs_nonneg d).trans hd
    simp only [abs_mul]
    exact mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul ha hb (abs_nonneg _) ha') hc (abs_nonneg _)
      (mul_nonneg ha' hb')) hd (abs_nonneg _) (mul_nonneg (mul_nonneg ha' hb') hc')) he (abs_nonneg _)
      (mul_nonneg (mul_nonneg (mul_nonneg ha' hb') hc') hd')
  have h0 : |(A 0 - B 0) * A 1 * A 2 * A 3 * A 4| ≤ |A 0 - B 0| * (M 1 * M 2 * M 3 * M 4) :=
    (hmul5 _ _ _ _ _ _ _ _ _ _ le_rfl (hA 1) (hA 2) (hA 3) (hA 4)).trans_eq (by ring)
  have h1 : |B 0 * (A 1 - B 1) * A 2 * A 3 * A 4| ≤ |A 1 - B 1| * (M 0 * M 2 * M 3 * M 4) :=
    (hmul5 _ _ _ _ _ _ _ _ _ _ (hB 0) le_rfl (hA 2) (hA 3) (hA 4)).trans_eq (by ring)
  have h2 : |B 0 * B 1 * (A 2 - B 2) * A 3 * A 4| ≤ |A 2 - B 2| * (M 0 * M 1 * M 3 * M 4) :=
    (hmul5 _ _ _ _ _ _ _ _ _ _ (hB 0) (hB 1) le_rfl (hA 3) (hA 4)).trans_eq (by ring)
  have h3 : |B 0 * B 1 * B 2 * (A 3 - B 3) * A 4| ≤ |A 3 - B 3| * (M 0 * M 1 * M 2 * M 4) :=
    (hmul5 _ _ _ _ _ _ _ _ _ _ (hB 0) (hB 1) (hB 2) le_rfl (hA 4)).trans_eq (by ring)
  have h4 : |B 0 * B 1 * B 2 * B 3 * (A 4 - B 4)| ≤ |A 4 - B 4| * (M 0 * M 1 * M 2 * M 3) :=
    (hmul5 _ _ _ _ _ _ _ _ _ _ (hB 0) (hB 1) (hB 2) (hB 3) le_rfl).trans_eq (by ring)
  linarith

private theorem fiveVarId_rat_eq1 (D M L R H1 d Jinv : ℝ) (hM : M ≠ 0) :
    D * L ^ 5 * H1 ^ 6 * d * Jinv * (L ^ 2 * R ^ 2) =
    (D / M) * H1 ^ 4 * d * ((L ^ 2 * R ^ 2) * (M * L ^ 5 * H1 ^ 2 * Jinv)) := by
  field_simp [hM]

private theorem fiveVarId_rat_eq2 (D M L R H1 d Jinv : ℝ) (hM : M ≠ 0) :
    D * L ^ 7 * R ^ 6 * H1 ^ 11 * d * Jinv =
    (D / M) * H1 ^ 4 * d * ((L ^ 2 * R ^ 2) * (M * L ^ 5 * R ^ 4 * H1 ^ 7 * Jinv)) := by
  field_simp [hM]

private theorem fiveVarId_rat_eq3 (D M R H1 d Jinv : ℝ) (hM : M ≠ 0) :
    D * R ^ 6 * H1 ^ 6 * d * Jinv =
    (D / M) * H1 ^ 4 * d * (R ^ 2 * (M * R ^ 4 * H1 ^ 2 * Jinv)) := by
  field_simp [hM]

private theorem fiveVarId_scale_eq (D M H1 d Jinv P1 P2 : ℝ) (hM : M ≠ 0) :
    (D / M) * H1 ^ 4 * d * (M ^ 5 * H1 ^ 25 * Jinv ^ 5) * (P1 * P2) =
    D * M ^ 4 * H1 ^ 29 * d * Jinv ^ 5 * P1 * P2 := by
  field_simp [hM]

private theorem fiveVarId_bump_le (isA2 : Bool) (l l' : Fin 4 → ℕ) (k : Fin 5) :
    (if hk : k.val < 4 then
        let i : Fin 4 := ⟨k.val, hk⟩
        ((l i : ℝ) + 1) ^ 2 * ((l' i : ℝ) + 1) ^ 2
      else ((l' (aOutSlot isA2) : ℝ) + 1) ^ 2) *
      ((∏ i : Fin 4, ((l i : ℝ) + 1) ^ 5) * (∏ j : Fin 4, ((l' j : ℝ) + 1) ^ 4)) ≤
      (∏ i : Fin 4, ((l i : ℝ) + 1) ^ 7) * (∏ j : Fin 4, ((l' j : ℝ) + 1) ^ 7) := by
  have hl1 : ∀ i : Fin 4, (1 : ℝ) ≤ (l i : ℝ) + 1 := fun i => le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hl'1 : ∀ j : Fin 4, (1 : ℝ) ≤ (l' j : ℝ) + 1 := fun j => le_add_of_nonneg_left (Nat.cast_nonneg _)
  have h5_nn : ∀ i : Fin 4, (0 : ℝ) ≤ ((l i : ℝ) + 1) ^ 5 := fun i => pow_nonneg (zero_le_one.trans (hl1 i)) 5
  have h4_nn : ∀ j : Fin 4, (0 : ℝ) ≤ ((l' j : ℝ) + 1) ^ 4 := fun j => pow_nonneg (zero_le_one.trans (hl'1 j)) 4
  have h7_nn : ∀ i : Fin 4, (0 : ℝ) ≤ ((l i : ℝ) + 1) ^ 7 := fun i => pow_nonneg (zero_le_one.trans (hl1 i)) 7
  have h7'_nn : ∀ j : Fin 4, (0 : ℝ) ≤ ((l' j : ℝ) + 1) ^ 7 := fun j => pow_nonneg (zero_le_one.trans (hl'1 j)) 7
  split_ifs with hk
  · let i0 : Fin 4 := ⟨k.val, hk⟩
    have h1 : ((l i0 : ℝ) + 1) ^ 2 * ∏ i : Fin 4, ((l i : ℝ) + 1) ^ 5 ≤ ∏ i : Fin 4, ((l i : ℝ) + 1) ^ 7 := by
      rw [← Finset.mul_prod_erase Finset.univ (fun i => ((l i : ℝ) + 1) ^ 5) (Finset.mem_univ i0),
        ← Finset.mul_prod_erase Finset.univ (fun i => ((l i : ℝ) + 1) ^ 7) (Finset.mem_univ i0), ← mul_assoc,
        show ((l i0 : ℝ) + 1) ^ 2 * ((l i0 : ℝ) + 1) ^ 5 = ((l i0 : ℝ) + 1) ^ 7 by
          generalize ((l i0 : ℝ) + 1) = X; ring]
      exact mul_le_mul_of_nonneg_left
        (Finset.prod_le_prod (fun i _ => h5_nn i) fun i _ => pow_le_pow_right₀ (hl1 i) (by decide)) (h7_nn i0)
    have h2 : ((l' i0 : ℝ) + 1) ^ 2 * ∏ j : Fin 4, ((l' j : ℝ) + 1) ^ 4 ≤ ∏ j : Fin 4, ((l' j : ℝ) + 1) ^ 7 := by
      rw [← Finset.mul_prod_erase Finset.univ (fun j => ((l' j : ℝ) + 1) ^ 4) (Finset.mem_univ i0),
        ← Finset.mul_prod_erase Finset.univ (fun j => ((l' j : ℝ) + 1) ^ 7) (Finset.mem_univ i0), ← mul_assoc]
      have hle : ((l' i0 : ℝ) + 1) ^ 2 * ((l' i0 : ℝ) + 1) ^ 4 ≤ ((l' i0 : ℝ) + 1) ^ 7 := by
        rw [show ((l' i0 : ℝ) + 1) ^ 2 * ((l' i0 : ℝ) + 1) ^ 4 = ((l' i0 : ℝ) + 1) ^ 6 by
          generalize ((l' i0 : ℝ) + 1) = X; ring]
        exact pow_le_pow_right₀ (hl'1 i0) (by decide)
      exact mul_le_mul hle
        (Finset.prod_le_prod (fun j _ => h4_nn j) fun j _ => pow_le_pow_right₀ (hl'1 j) (by decide))
        (Finset.prod_nonneg (s := Finset.univ.erase i0) fun j _ => h4_nn j) (h7'_nn i0)
    have hre : ∀ a b c d : ℝ, a * b * (c * d) = (a * c) * (b * d) := fun _ _ _ _ => by ring
    rw [hre]
    exact mul_le_mul h1 h2
      (mul_nonneg (pow_nonneg (zero_le_one.trans (hl'1 i0)) 2) (Finset.prod_nonneg fun j _ => h4_nn j))
      (Finset.prod_nonneg fun i _ => h7_nn i)
  · have h1 : (∏ i : Fin 4, ((l i : ℝ) + 1) ^ 5) ≤ ∏ i : Fin 4, ((l i : ℝ) + 1) ^ 7 :=
      Finset.prod_le_prod (fun i _ => h5_nn i) fun i _ => pow_le_pow_right₀ (hl1 i) (by decide)
    have h2 : ((l' (aOutSlot isA2) : ℝ) + 1) ^ 2 * ∏ j : Fin 4, ((l' j : ℝ) + 1) ^ 4 ≤
        ∏ j : Fin 4, ((l' j : ℝ) + 1) ^ 7 := by
      rw [← Finset.mul_prod_erase Finset.univ (fun j => ((l' j : ℝ) + 1) ^ 4) (Finset.mem_univ (aOutSlot isA2)),
        ← Finset.mul_prod_erase Finset.univ (fun j => ((l' j : ℝ) + 1) ^ 7) (Finset.mem_univ (aOutSlot isA2)), ← mul_assoc]
      have hle : ((l' (aOutSlot isA2) : ℝ) + 1) ^ 2 * ((l' (aOutSlot isA2) : ℝ) + 1) ^ 4 ≤
          ((l' (aOutSlot isA2) : ℝ) + 1) ^ 7 := by
        rw [show ((l' (aOutSlot isA2) : ℝ) + 1) ^ 2 * ((l' (aOutSlot isA2) : ℝ) + 1) ^ 4 =
            ((l' (aOutSlot isA2) : ℝ) + 1) ^ 6 by generalize ((l' (aOutSlot isA2) : ℝ) + 1) = X; ring]
        exact pow_le_pow_right₀ (hl'1 _) (by decide)
      exact mul_le_mul hle
        (Finset.prod_le_prod (fun j _ => h4_nn j) fun j _ => pow_le_pow_right₀ (hl'1 j) (by decide))
        (Finset.prod_nonneg (s := Finset.univ.erase (aOutSlot isA2)) fun j _ => h4_nn j) (h7'_nn _)
    have hre : ∀ a c d : ℝ, a * (c * d) = c * (a * d) := fun _ _ _ => by ring
    rw [hre]
    exact mul_le_mul h1 h2
      (mul_nonneg (pow_nonneg (zero_le_one.trans (hl'1 _)) 2) (Finset.prod_nonneg fun j _ => h4_nn j))
      (Finset.prod_nonneg fun i _ => h7_nn i)

set_option maxHeartbeats 800000 in
/-- Entrywise fine-grid discretization bound for the 5-variable identity-permutation kernel (`A1`/`A2`). -/
theorem fiveVarId_disc_sub_cont_entry_le {lam : ℝ} (hl : 0 < lam) (isA2 : Bool) :
    ∃ K_5d : ℝ, 0 < K_5d ∧ ∀ {J₀ J : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J) {τ b : ℝ},
      0 ≤ τ → 0 < b → ∀ (h : ℕ) (α : Fin 5 → Fin J₀) (m n : HeadIdx4 h),
        let cG4 := nativeG4_chebRep hl
        let box (q : Fin 4 → ℕ) : Finset (Fin 4 → ℕ) := Fintype.piFinset fun i => Finset.range (q i + 1)
        let tCont (p : (Fin 4 → ℕ) × (Fin 4 → ℕ)) : ℝ :=
          cG4.coeff p.1 * cG4.coeff p.2 *
            ∑ r ∈ box p.1, ∑ r' ∈ box p.2,
              (∏ i : Fin 4, chebToQHCoeff hl (p.1 i) (r i)) *
              (∏ j : Fin 4, chebToQHCoeff hl (p.2 j) (r' j)) *
              ∏ k : Fin 5, fiveVarIdContFactor hl hJ₀ τ b isA2 α r r' m n k
        Summable tCont ∧
        |(∑ a : Fin 5 → Fin J,
            fullDressedBasis4 lam m.val (newCellRep hl hJ (a 0)) (newCellRep hl hJ (a 1))
              (newCellRep hl hJ (a 2)) (newCellRep hl hJ (a 3)) *
            fullDressedBasis4 lam n.val (newCellRep hl hJ (a (aSlotN isA2 0))) (newCellRep hl hJ (a (aSlotN isA2 1)))
              (newCellRep hl hJ (a (aSlotN isA2 2))) (newCellRep hl hJ (a (aSlotN isA2 3))) *
            ∏ k : Fin 5, wtPM_pos hl hJ₀ hJ τ b (α k, a k)) -
          ∑' p, tCont p| ≤
          K_5d * ((h : ℝ) + 1) ^ 29 * coarseMeshDiam hl hJ * (J₀ : ℝ)⁻¹ ^ 5 := by
  have ha : 0 < bohrRawRadius lam := (bohr_raw_radius_lt_wall hl).1
  have hB : 0 < canonicalHeatPochhammer lam := (canonical_heat_pochhammer_range lam hl).1
  have hBq : 0 < qHermiteConst lam := qHermiteConst_pos hl
  have hBq1 : 1 ≤ qHermiteConst lam := by
    have h1 := orthoQHermite_abs_le hl 0 (show (0 : ℝ) ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) from ⟨by linarith, by linarith⟩)
    simp only [orthoQHermite_zero, abs_one, Nat.cast_zero, zero_add, mul_one] at h1; exact h1
  let cG4 := nativeG4_chebRep hl
  have hsumG : Summable (fun l : Fin 4 → ℕ => |cG4.coeff l| * ∏ i : Fin 4, ((l i : ℝ) + 1) ^ 8) :=
    chebRep_summable_poly hl cG4 8
  let S_G : ℝ := ∑' l : Fin 4 → ℕ, |cG4.coeff l| * ∏ i : Fin 4, ((l i : ℝ) + 1) ^ 8
  have hSG_nn : 0 ≤ S_G := tsum_nonneg fun _ => by positivity
  let C_lip : ℝ := (bohrRawRadius lam * (canonicalHeatPochhammer lam) ^ 3)⁻¹
  have hClip_pos : 0 < C_lip := by dsimp only [C_lip]; positivity
  let M_fac : ℝ := 2 * (qHermiteConst lam) ^ 4 + 1
  have hMfac_pos : 0 < M_fac := by dsimp only [M_fac]; positivity
  let D_fac : ℝ := (qHermiteConst lam) ^ 3 * C_lip + 1
  have hDfac_pos : 0 < D_fac := by dsimp only [D_fac]; positivity
  let K_5d : ℝ := 5 * D_fac * M_fac ^ 4 * S_G ^ 2 + 1
  refine ⟨K_5d, by dsimp only [K_5d]; positivity, fun {J₀ J} hJ₀ hJ {τ b} hτ hb h α m n => ?_⟩
  intro cG4' box tCont
  have hJ₀pos : (0 : ℝ) < J₀ := Nat.cast_pos.mpr hJ₀
  have hd_nn : 0 ≤ coarseMeshDiam hl hJ := coarseMeshDiam_nonneg hl hJ
  have hhi_m : ∀ (idx : HeadIdx4 h) (i : Fin 4), ((idx.val i : ℝ) + 1) ≤ (h : ℝ) + 1 := fun idx i => by
    have hi : idx.val i ≤ h :=
      (Finset.single_le_sum (f := fun t => idx.val t) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans
        (by simpa [Fin.sum_univ_four] using mem_headIdx4Finset_iff.mp idx.property)
    exact_mod_cast Nat.add_le_add_right hi 1
  have hwt_sum_old : ∀ β : Fin J₀, (∑ a : Fin J, wtPM_pos hl hJ₀ hJ τ b (β, a)) ≤ (J₀ : ℝ)⁻¹ := fun β =>
    (wtPM_pos_sum_fine_eq hl hJ₀ hJ hτ hb β).le.trans (mul_le_of_le_one_left (by positivity) (by linarith [Real.exp_pos (-τ)]))
  have hsingle_bd : ∀ (β : Fin J₀) (r_i m_i : ℕ), ((m_i : ℝ) + 1) ≤ (h : ℝ) + 1 →
      |∑ a : Fin J, wtPM_pos hl hJ₀ hJ τ b (β, a) * orthoQHermite lam r_i (newCellRep hl hJ a) *
          orthoQHermite lam m_i (newCellRep hl hJ a)| ≤ M_fac * ((r_i : ℝ) + 1) ^ 3 * ((h : ℝ) + 1) ^ 2 * (J₀ : ℝ)⁻¹ ∧
      |pmCellCoeff hl hJ₀ τ b β r_i m_i| ≤ M_fac * ((r_i : ℝ) + 1) ^ 3 * ((h : ℝ) + 1) ^ 2 * (J₀ : ℝ)⁻¹ ∧
      |(∑ a : Fin J, wtPM_pos hl hJ₀ hJ τ b (β, a) * orthoQHermite lam r_i (newCellRep hl hJ a) *
          orthoQHermite lam m_i (newCellRep hl hJ a)) - pmCellCoeff hl hJ₀ τ b β r_i m_i| ≤
        D_fac * ((r_i : ℝ) + 1) ^ 5 * ((h : ℝ) + 1) ^ 4 * coarseMeshDiam hl hJ * (J₀ : ℝ)⁻¹ := by
    intro β r_i m_i hmi
    have hBq2 : (qHermiteConst lam) ^ 2 ≤ M_fac := by
      have : (qHermiteConst lam) ^ 2 ≤ (qHermiteConst lam) ^ 4 := pow_le_pow_right₀ hBq1 (by omega)
      dsimp only [M_fac]; linarith
    have hBq2_2 : 2 * (qHermiteConst lam) ^ 2 ≤ M_fac := by
      have : (qHermiteConst lam) ^ 2 ≤ (qHermiteConst lam) ^ 4 := pow_le_pow_right₀ hBq1 (by omega)
      dsimp only [M_fac]; linarith
    have hD1 : qHermiteConst lam * C_lip ≤ D_fac := by
      have : qHermiteConst lam ≤ (qHermiteConst lam) ^ 3 := le_self_pow₀ hBq1 (by omega)
      dsimp only [D_fac]; nlinarith
    refine ⟨?_, ?_, ?_⟩
    · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ a : Fin J, |wtPM_pos hl hJ₀ hJ τ b (β, a) * orthoQHermite lam r_i (newCellRep hl hJ a) *
              orthoQHermite lam m_i (newCellRep hl hJ a)|
          ≤ ∑ a : Fin J, wtPM_pos hl hJ₀ hJ τ b (β, a) *
              ((qHermiteConst lam) ^ 2 * ((r_i : ℝ) + 1) * ((h : ℝ) + 1)) := by
            refine Finset.sum_le_sum fun a _ => ?_
            have hwt_nn := wtPM_pos_nonneg hl hJ₀ hJ hτ hb (β, a)
            rw [abs_mul, abs_mul, abs_of_nonneg hwt_nn]
            have h1 := orthoQHermite_abs_le hl r_i (newCellRep_mem hl hJ a)
            have h2 := (orthoQHermite_abs_le hl m_i (newCellRep_mem hl hJ a)).trans (mul_le_mul_of_nonneg_left hmi hBq.le)
            calc _ ≤ wtPM_pos hl hJ₀ hJ τ b (β, a) * (qHermiteConst lam * ((r_i : ℝ) + 1)) * (qHermiteConst lam * ((h : ℝ) + 1)) := by gcongr
              _ = _ := by ring
        _ = (∑ a : Fin J, wtPM_pos hl hJ₀ hJ τ b (β, a)) * ((qHermiteConst lam) ^ 2 * ((r_i : ℝ) + 1) * ((h : ℝ) + 1)) :=
            (Finset.sum_mul _ _ _).symm
        _ ≤ (J₀ : ℝ)⁻¹ * (M_fac * ((r_i : ℝ) + 1) ^ 3 * ((h : ℝ) + 1) ^ 2) := by
            have hr1 : (r_i : ℝ) + 1 ≤ ((r_i : ℝ) + 1) ^ 3 := le_self_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) r_i]) (by omega)
            have hh1 : (h : ℝ) + 1 ≤ ((h : ℝ) + 1) ^ 2 := le_self_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) h]) (by omega)
            exact mul_le_mul (hwt_sum_old β) (by gcongr) (by positivity) (by positivity)
        _ = _ := by ring
    · have h1 := pmCellCoeff_abs_le hl hJ₀ hτ hb β r_i m_i
      have hm2 : ((m_i : ℝ) + 1) ^ 2 ≤ ((h : ℝ) + 1) ^ 2 := pow_le_pow_left₀ (by positivity) hmi 2
      exact h1.trans (by gcongr)
    · have h1 := sum_wtPM_pos_mul_e_mul_e_sub_pmCellCoeff_le hl hJ₀ hJ hτ hb β r_i m_i
      have hm4 : ((m_i : ℝ) + 1) ^ 4 ≤ ((h : ℝ) + 1) ^ 4 := pow_le_pow_left₀ (by positivity) hmi 4
      refine h1.trans ?_
      change qHermiteConst lam * C_lip * ((r_i : ℝ) + 1) ^ 5 * ((m_i : ℝ) + 1) ^ 4 * coarseMeshDiam hl hJ * (J₀ : ℝ)⁻¹ ≤ _
      gcongr
  have hpair_bd : ∀ (β : Fin J₀) (r1 r2 m1 n1 : ℕ), ((m1 : ℝ) + 1) ≤ (h : ℝ) + 1 → ((n1 : ℝ) + 1) ≤ (h : ℝ) + 1 →
      |∑ a : Fin J, wtPM_pos hl hJ₀ hJ τ b (β, a) * orthoQHermite lam r1 (newCellRep hl hJ a) *
          orthoQHermite lam r2 (newCellRep hl hJ a) * orthoQHermite lam m1 (newCellRep hl hJ a) *
          orthoQHermite lam n1 (newCellRep hl hJ a)| ≤
        M_fac * ((r1 : ℝ) + 1) ^ 5 * ((r2 : ℝ) + 1) ^ 4 * ((h : ℝ) + 1) ^ 7 * (J₀ : ℝ)⁻¹ ∧
      |∑ p ∈ Finset.range (r1 + r2 + 1), tripleQH hl r1 r2 p * pmPairKernel hl hJ₀ τ b β p m1 n1| ≤
        M_fac * ((r1 : ℝ) + 1) ^ 5 * ((r2 : ℝ) + 1) ^ 4 * ((h : ℝ) + 1) ^ 7 * (J₀ : ℝ)⁻¹ ∧
      |(∑ a : Fin J, wtPM_pos hl hJ₀ hJ τ b (β, a) * orthoQHermite lam r1 (newCellRep hl hJ a) *
          orthoQHermite lam r2 (newCellRep hl hJ a) * orthoQHermite lam m1 (newCellRep hl hJ a) *
          orthoQHermite lam n1 (newCellRep hl hJ a)) -
       (∑ p ∈ Finset.range (r1 + r2 + 1), tripleQH hl r1 r2 p * pmPairKernel hl hJ₀ τ b β p m1 n1)| ≤
        D_fac * ((r1 : ℝ) + 1) ^ 7 * ((r2 : ℝ) + 1) ^ 6 * ((h : ℝ) + 1) ^ 11 * coarseMeshDiam hl hJ * (J₀ : ℝ)⁻¹ := by
    intro β r1 r2 m1 n1 hm1 hn1
    have hBq4 : (qHermiteConst lam) ^ 4 ≤ M_fac := by dsimp only [M_fac]; linarith [pow_nonneg hBq.le 4]
    have hBq4_2 : 2 * (qHermiteConst lam) ^ 4 ≤ M_fac := by dsimp only [M_fac]; linarith
    have hD2 : (qHermiteConst lam) ^ 3 * C_lip ≤ D_fac := by dsimp only [D_fac]; linarith
    have hrew : (∑ a : Fin J, wtPM_pos hl hJ₀ hJ τ b (β, a) * orthoQHermite lam r1 (newCellRep hl hJ a) *
          orthoQHermite lam r2 (newCellRep hl hJ a) * orthoQHermite lam m1 (newCellRep hl hJ a) *
          orthoQHermite lam n1 (newCellRep hl hJ a)) =
        ∑ p ∈ Finset.range (r1 + r2 + 1), tripleQH hl r1 r2 p *
          ∑ a : Fin J, wtPM_pos hl hJ₀ hJ τ b (β, a) * orthoQHermite lam p (newCellRep hl hJ a) *
            orthoQHermite lam m1 (newCellRep hl hJ a) * orthoQHermite lam n1 (newCellRep hl hJ a) := by
      have h1 : ∀ a : Fin J,
          wtPM_pos hl hJ₀ hJ τ b (β, a) * orthoQHermite lam r1 (newCellRep hl hJ a) *
            orthoQHermite lam r2 (newCellRep hl hJ a) * orthoQHermite lam m1 (newCellRep hl hJ a) *
            orthoQHermite lam n1 (newCellRep hl hJ a) =
          ∑ p ∈ Finset.range (r1 + r2 + 1), tripleQH hl r1 r2 p *
            (wtPM_pos hl hJ₀ hJ τ b (β, a) * orthoQHermite lam p (newCellRep hl hJ a) *
             orthoQHermite lam m1 (newCellRep hl hJ a) * orthoQHermite lam n1 (newCellRep hl hJ a)) := fun a => by
        have hm := orthoQHermite_mul_eq_sum hl r1 r2 (newCellRep_mem hl hJ a)
        calc _ = (orthoQHermite lam r1 (newCellRep hl hJ a) * orthoQHermite lam r2 (newCellRep hl hJ a)) *
                (wtPM_pos hl hJ₀ hJ τ b (β, a) * orthoQHermite lam m1 (newCellRep hl hJ a) *
                 orthoQHermite lam n1 (newCellRep hl hJ a)) := by ring
          _ = (∑ p ∈ Finset.range (r1 + r2 + 1), tripleQH hl r1 r2 p * orthoQHermite lam p (newCellRep hl hJ a)) * _ := by rw [hm]
          _ = _ := by rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun p _ => by ring
      simp_rw [h1]; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun p _ => (Finset.mul_sum _ _ _).symm
    refine ⟨?_, ?_, ?_⟩
    · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ a : Fin J, |wtPM_pos hl hJ₀ hJ τ b (β, a) * orthoQHermite lam r1 (newCellRep hl hJ a) *
              orthoQHermite lam r2 (newCellRep hl hJ a) * orthoQHermite lam m1 (newCellRep hl hJ a) *
              orthoQHermite lam n1 (newCellRep hl hJ a)|
          ≤ ∑ a : Fin J, wtPM_pos hl hJ₀ hJ τ b (β, a) *
              ((qHermiteConst lam) ^ 4 * ((r1 : ℝ) + 1) * ((r2 : ℝ) + 1) * ((h : ℝ) + 1) ^ 2) := by
            refine Finset.sum_le_sum fun a _ => ?_
            have hwt_nn := wtPM_pos_nonneg hl hJ₀ hJ hτ hb (β, a)
            rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg hwt_nn]
            have h1 := orthoQHermite_abs_le hl r1 (newCellRep_mem hl hJ a)
            have h2 := orthoQHermite_abs_le hl r2 (newCellRep_mem hl hJ a)
            have h3 := (orthoQHermite_abs_le hl m1 (newCellRep_mem hl hJ a)).trans (mul_le_mul_of_nonneg_left hm1 hBq.le)
            have h4 := (orthoQHermite_abs_le hl n1 (newCellRep_mem hl hJ a)).trans (mul_le_mul_of_nonneg_left hn1 hBq.le)
            calc _ ≤ wtPM_pos hl hJ₀ hJ τ b (β, a) * (qHermiteConst lam * ((r1 : ℝ) + 1)) *
                  (qHermiteConst lam * ((r2 : ℝ) + 1)) * (qHermiteConst lam * ((h : ℝ) + 1)) *
                  (qHermiteConst lam * ((h : ℝ) + 1)) := by gcongr
              _ = _ := by ring
        _ = (∑ a : Fin J, wtPM_pos hl hJ₀ hJ τ b (β, a)) *
              ((qHermiteConst lam) ^ 4 * ((r1 : ℝ) + 1) * ((r2 : ℝ) + 1) * ((h : ℝ) + 1) ^ 2) :=
            (Finset.sum_mul _ _ _).symm
        _ ≤ (J₀ : ℝ)⁻¹ * (M_fac * ((r1 : ℝ) + 1) ^ 5 * ((r2 : ℝ) + 1) ^ 4 * ((h : ℝ) + 1) ^ 7) := by
            have hr1 : (r1 : ℝ) + 1 ≤ ((r1 : ℝ) + 1) ^ 5 := le_self_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) r1]) (by omega)
            have hr2 : (r2 : ℝ) + 1 ≤ ((r2 : ℝ) + 1) ^ 4 := le_self_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) r2]) (by omega)
            have hh2 : ((h : ℝ) + 1) ^ 2 ≤ ((h : ℝ) + 1) ^ 7 := pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) h]) (by omega)
            exact mul_le_mul (hwt_sum_old β) (by gcongr) (by positivity) (by positivity)
        _ = _ := by generalize ((r1 : ℝ) + 1) = R1; generalize ((r2 : ℝ) + 1) = R2; generalize ((h : ℝ) + 1) = H1; ring
    · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ p ∈ Finset.range (r1 + r2 + 1), |tripleQH hl r1 r2 p * pmPairKernel hl hJ₀ τ b β p m1 n1|
          ≤ ∑ _p ∈ Finset.range (r1 + r2 + 1),
              (2 * (qHermiteConst lam) ^ 4 * ((r1 : ℝ) + 1) ^ 4 * ((r2 : ℝ) + 1) ^ 3 * ((h : ℝ) + 1) ^ 7 * (J₀ : ℝ)⁻¹) := by
            refine Finset.sum_le_sum fun p hp => ?_
            have hple : p ≤ r1 + r2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
            have hpprod : ((p : ℝ) + 1) ≤ ((r1 : ℝ) + 1) * ((r2 : ℝ) + 1) :=
              nat_succ_le_mul_succ_of_le hple
            have hp3 : ((p : ℝ) + 1) ^ 3 ≤ ((r1 : ℝ) + 1) ^ 3 * ((r2 : ℝ) + 1) ^ 3 := by
              rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hpprod 3
            have hm4 : ((m1 : ℝ) + 1) ^ 4 ≤ ((h : ℝ) + 1) ^ 4 := pow_le_pow_left₀ (by positivity) hm1 4
            have hn3 : ((n1 : ℝ) + 1) ^ 3 ≤ ((h : ℝ) + 1) ^ 3 := pow_le_pow_left₀ (by positivity) hn1 3
            rw [abs_mul]
            have h1 := tripleQH_abs_le hl r1 r2 p
            have h2 := (pmPairKernel_abs_le hl hJ₀ hτ hb β p m1 n1).trans (by gcongr : _ ≤
              2 * (qHermiteConst lam) ^ 3 * (((r1 : ℝ) + 1) ^ 3 * ((r2 : ℝ) + 1) ^ 3) *
                ((h : ℝ) + 1) ^ 4 * ((h : ℝ) + 1) ^ 3 * (J₀ : ℝ)⁻¹)
            calc _ ≤ (qHermiteConst lam * ((r1 : ℝ) + 1)) * _ := mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
              _ = _ := by generalize ((r1 : ℝ) + 1) = R1; generalize ((r2 : ℝ) + 1) = R2; generalize ((h : ℝ) + 1) = H1; ring
        _ = ((r1 + r2 + 1 : ℕ) : ℝ) * (2 * (qHermiteConst lam) ^ 4 * ((r1 : ℝ) + 1) ^ 4 * ((r2 : ℝ) + 1) ^ 3 * ((h : ℝ) + 1) ^ 7 * (J₀ : ℝ)⁻¹) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ (((r1 : ℝ) + 1) * ((r2 : ℝ) + 1)) * (M_fac * ((r1 : ℝ) + 1) ^ 4 * ((r2 : ℝ) + 1) ^ 3 * ((h : ℝ) + 1) ^ 7 * (J₀ : ℝ)⁻¹) := by
            have hc : ((r1 + r2 + 1 : ℕ) : ℝ) ≤ ((r1 : ℝ) + 1) * ((r2 : ℝ) + 1) :=
              nat_add_succ_le_mul_succ r1 r2
            gcongr
        _ = _ := by generalize ((r1 : ℝ) + 1) = R1; generalize ((r2 : ℝ) + 1) = R2; generalize ((h : ℝ) + 1) = H1; ring
    · rw [hrew, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ p ∈ Finset.range (r1 + r2 + 1),
            |tripleQH hl r1 r2 p * (∑ a : Fin J, wtPM_pos hl hJ₀ hJ τ b (β, a) * orthoQHermite lam p (newCellRep hl hJ a) *
                orthoQHermite lam m1 (newCellRep hl hJ a) * orthoQHermite lam n1 (newCellRep hl hJ a)) -
             tripleQH hl r1 r2 p * pmPairKernel hl hJ₀ τ b β p m1 n1|
          ≤ ∑ _p ∈ Finset.range (r1 + r2 + 1),
              ((qHermiteConst lam) ^ 3 * C_lip * ((r1 : ℝ) + 1) ^ 6 * ((r2 : ℝ) + 1) ^ 5 *
                ((h : ℝ) + 1) ^ 11 * coarseMeshDiam hl hJ * (J₀ : ℝ)⁻¹) := by
            refine Finset.sum_le_sum fun p hp => ?_
            have hple : p ≤ r1 + r2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
            have hpprod : ((p : ℝ) + 1) ≤ ((r1 : ℝ) + 1) * ((r2 : ℝ) + 1) :=
              nat_succ_le_mul_succ_of_le hple
            have hp5 : ((p : ℝ) + 1) ^ 5 ≤ ((r1 : ℝ) + 1) ^ 5 * ((r2 : ℝ) + 1) ^ 5 := by
              rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hpprod 5
            have hm6 : ((m1 : ℝ) + 1) ^ 6 ≤ ((h : ℝ) + 1) ^ 6 := pow_le_pow_left₀ (by positivity) hm1 6
            have hn5 : ((n1 : ℝ) + 1) ^ 5 ≤ ((h : ℝ) + 1) ^ 5 := pow_le_pow_left₀ (by positivity) hn1 5
            rw [← mul_sub, abs_mul]
            have h1 := tripleQH_abs_le hl r1 r2 p
            have h2 := (pmPairKernel_sub_act_abs_le hl hJ₀ hJ hτ hb β p m1 n1).trans (by
              change (qHermiteConst lam) ^ 2 * C_lip * ((p : ℝ) + 1) ^ 5 * ((m1 : ℝ) + 1) ^ 6 * ((n1 : ℝ) + 1) ^ 5 *
                coarseMeshDiam hl hJ * (J₀ : ℝ)⁻¹ ≤
                (qHermiteConst lam) ^ 2 * C_lip * (((r1 : ℝ) + 1) ^ 5 * ((r2 : ℝ) + 1) ^ 5) *
                ((h : ℝ) + 1) ^ 6 * ((h : ℝ) + 1) ^ 5 * coarseMeshDiam hl hJ * (J₀ : ℝ)⁻¹
              gcongr)
            calc _ ≤ (qHermiteConst lam * ((r1 : ℝ) + 1)) * _ := mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
              _ = _ := by generalize ((r1 : ℝ) + 1) = R1; generalize ((r2 : ℝ) + 1) = R2; generalize ((h : ℝ) + 1) = H1; ring
        _ = ((r1 + r2 + 1 : ℕ) : ℝ) * ((qHermiteConst lam) ^ 3 * C_lip * ((r1 : ℝ) + 1) ^ 6 * ((r2 : ℝ) + 1) ^ 5 *
              ((h : ℝ) + 1) ^ 11 * coarseMeshDiam hl hJ * (J₀ : ℝ)⁻¹) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ (((r1 : ℝ) + 1) * ((r2 : ℝ) + 1)) * (D_fac * ((r1 : ℝ) + 1) ^ 6 * ((r2 : ℝ) + 1) ^ 5 *
              ((h : ℝ) + 1) ^ 11 * coarseMeshDiam hl hJ * (J₀ : ℝ)⁻¹) := by
            have hc : ((r1 + r2 + 1 : ℕ) : ℝ) ≤ ((r1 : ℝ) + 1) * ((r2 : ℝ) + 1) :=
              nat_add_succ_le_mul_succ r1 r2
            gcongr
        _ = _ := by generalize ((r1 : ℝ) + 1) = R1; generalize ((r2 : ℝ) + 1) = R2; generalize ((h : ℝ) + 1) = H1; ring
  let tDisc (p : (Fin 4 → ℕ) × (Fin 4 → ℕ)) : ℝ :=
    cG4.coeff p.1 * cG4.coeff p.2 *
      ∑ r ∈ box p.1, ∑ r' ∈ box p.2,
        (∏ i : Fin 4, chebToQHCoeff hl (p.1 i) (r i)) *
        (∏ j : Fin 4, chebToQHCoeff hl (p.2 j) (r' j)) *
        ∏ k : Fin 5, fiveVarIdDiscFactor hl hJ₀ hJ τ b isA2 α r r' m n k
  let maj (p : (Fin 4 → ℕ) × (Fin 4 → ℕ)) : ℝ :=
    (|cG4.coeff p.1| * ∏ i : Fin 4, ((p.1 i : ℝ) + 1) ^ 8) *
    (|cG4.coeff p.2| * ∏ j : Fin 4, ((p.2 j : ℝ) + 1) ^ 8)
  have hsum_maj : Summable maj := hsumG.mul_of_nonneg hsumG (fun _ => by positivity) (fun _ => by positivity)
  have htsum_maj : (∑' p, maj p) = S_G ^ 2 := by
    have hgn : Summable (fun l : Fin 4 → ℕ => ‖|cG4.coeff l| * ∏ i : Fin 4, ((l i : ℝ) + 1) ^ 8‖) :=
      hsumG.congr fun l => (Real.norm_of_nonneg (by positivity)).symm
    dsimp only [maj, S_G]; rw [sq, tsum_mul_tsum_of_summable_norm hgn hgn]
  have ht_bd : ∀ p : (Fin 4 → ℕ) × (Fin 4 → ℕ),
      |tDisc p| ≤ (M_fac ^ 5 * ((h : ℝ) + 1) ^ 25 * (J₀ : ℝ)⁻¹ ^ 5) * maj p ∧
      |tCont p| ≤ (M_fac ^ 5 * ((h : ℝ) + 1) ^ 25 * (J₀ : ℝ)⁻¹ ^ 5) * maj p ∧
      |tDisc p - tCont p| ≤ (5 * D_fac * M_fac ^ 4 * ((h : ℝ) + 1) ^ 29 * coarseMeshDiam hl hJ * (J₀ : ℝ)⁻¹ ^ 5) * maj p := by
    rintro ⟨l, l'⟩
    have hcard_box : ∀ q : Fin 4 → ℕ, ((box q).card : ℝ) = ∏ i : Fin 4, ((q i : ℝ) + 1) := fun q => by
      dsimp only [box]; rw [Fintype.card_piFinset]; push_cast
      exact Finset.prod_congr rfl fun i _ => by simp
    have hcheb1 : ∀ (q r : Fin 4 → ℕ), |∏ i : Fin 4, chebToQHCoeff hl (q i) (r i)| ≤ 1 := fun q r => by
      rw [Finset.abs_prod]; exact Finset.prod_le_one (fun _ _ => abs_nonneg _) fun i _ => chebToQHCoeff_abs_le_one hl (q i) (r i)
    have hbox_le : ∀ r ∈ box l, ∀ r' ∈ box l',
        let Mk : Fin 5 → ℝ := fun k =>
          if hk : k.val < 4 then
            let i : Fin 4 := ⟨k.val, hk⟩
            if i = aOutSlot isA2 then M_fac * ((l i : ℝ) + 1) ^ 5 * ((h : ℝ) + 1) ^ 2 * (J₀ : ℝ)⁻¹
            else M_fac * ((l i : ℝ) + 1) ^ 5 * ((l' i : ℝ) + 1) ^ 4 * ((h : ℝ) + 1) ^ 7 * (J₀ : ℝ)⁻¹
          else M_fac * ((l' (aOutSlot isA2) : ℝ) + 1) ^ 4 * ((h : ℝ) + 1) ^ 2 * (J₀ : ℝ)⁻¹
        (∀ k : Fin 5, |fiveVarIdDiscFactor hl hJ₀ hJ τ b isA2 α r r' m n k| ≤ Mk k ∧
                      |fiveVarIdContFactor hl hJ₀ τ b isA2 α r r' m n k| ≤ Mk k) ∧
        (∏ k : Fin 5, Mk k) ≤ M_fac ^ 5 * ((h : ℝ) + 1) ^ 25 * (J₀ : ℝ)⁻¹ ^ 5 *
          (∏ i : Fin 4, ((l i : ℝ) + 1) ^ 7) * (∏ j : Fin 4, ((l' j : ℝ) + 1) ^ 7) ∧
        |(∏ k : Fin 5, fiveVarIdDiscFactor hl hJ₀ hJ τ b isA2 α r r' m n k) -
         (∏ k : Fin 5, fiveVarIdContFactor hl hJ₀ τ b isA2 α r r' m n k)| ≤
          5 * D_fac * M_fac ^ 4 * ((h : ℝ) + 1) ^ 29 * coarseMeshDiam hl hJ * (J₀ : ℝ)⁻¹ ^ 5 *
            (∏ i : Fin 4, ((l i : ℝ) + 1) ^ 7) * (∏ j : Fin 4, ((l' j : ℝ) + 1) ^ 7) := by
      intro r hr r' hr' Mk
      have hrl : ∀ i : Fin 4, ((r i : ℝ) + 1) ≤ (l i : ℝ) + 1 := fun i => by
        have := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp hr i))
        exact_mod_cast Nat.add_le_add_right this 1
      have hr'l : ∀ j : Fin 4, ((r' j : ℝ) + 1) ≤ (l' j : ℝ) + 1 := fun j => by
        have := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp hr' j))
        exact_mod_cast Nat.add_le_add_right this 1
      have hl1 : ∀ i : Fin 4, (1 : ℝ) ≤ (l i : ℝ) + 1 := fun i => le_add_of_nonneg_left (Nat.cast_nonneg _)
      have hl'1 : ∀ j : Fin 4, (1 : ℝ) ≤ (l' j : ℝ) + 1 := fun j => le_add_of_nonneg_left (Nat.cast_nonneg _)
      have hh1 : (1 : ℝ) ≤ (h : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
      have hh_nn : (0 : ℝ) ≤ (h : ℝ) + 1 := zero_le_one.trans hh1
      have hJinv_nn : (0 : ℝ) ≤ (J₀ : ℝ)⁻¹ := inv_nonneg.mpr hJ₀pos.le
      have hMk : ∀ k : Fin 5, |fiveVarIdDiscFactor hl hJ₀ hJ τ b isA2 α r r' m n k| ≤ Mk k ∧
          |fiveVarIdContFactor hl hJ₀ τ b isA2 α r r' m n k| ≤ Mk k := by
        intro k
        unfold fiveVarIdDiscFactor fiveVarIdContFactor; dsimp only [Mk]
        split_ifs with hk hi
        · have hb1 := hsingle_bd (α k) (r ⟨k.val, hk⟩) (m.val ⟨k.val, hk⟩) (hhi_m m ⟨k.val, hk⟩)
          have h1 : ((r ⟨k.val, hk⟩ : ℝ) + 1) ^ 3 ≤ ((l ⟨k.val, hk⟩ : ℝ) + 1) ^ 5 :=
            (pow_le_pow_left₀ (add_nonneg (Nat.cast_nonneg _) zero_le_one) (hrl _) 3).trans (pow_le_pow_right₀ (hl1 _) (by decide))
          have hstep : M_fac * ((r ⟨k.val, hk⟩ : ℝ) + 1) ^ 3 * ((h : ℝ) + 1) ^ 2 * (J₀ : ℝ)⁻¹ ≤
              M_fac * ((l ⟨k.val, hk⟩ : ℝ) + 1) ^ 5 * ((h : ℝ) + 1) ^ 2 * (J₀ : ℝ)⁻¹ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hMfac_pos.le) (pow_nonneg hh_nn 2)) hJinv_nn
          exact ⟨hb1.1.trans hstep, hb1.2.1.trans hstep⟩
        · have hb1 := hpair_bd (α k) (r ⟨k.val, hk⟩) (r' ⟨k.val, hk⟩) (m.val ⟨k.val, hk⟩) (n.val ⟨k.val, hk⟩)
            (hhi_m m _) (hhi_m n _)
          have h1 := pow_le_pow_left₀ (add_nonneg (Nat.cast_nonneg _) zero_le_one) (hrl ⟨k.val, hk⟩) 5
          have h2 := pow_le_pow_left₀ (add_nonneg (Nat.cast_nonneg _) zero_le_one) (hr'l ⟨k.val, hk⟩) 4
          have hstep : M_fac * ((r ⟨k.val, hk⟩ : ℝ) + 1) ^ 5 * ((r' ⟨k.val, hk⟩ : ℝ) + 1) ^ 4 * ((h : ℝ) + 1) ^ 7 * (J₀ : ℝ)⁻¹ ≤
              M_fac * ((l ⟨k.val, hk⟩ : ℝ) + 1) ^ 5 * ((l' ⟨k.val, hk⟩ : ℝ) + 1) ^ 4 * ((h : ℝ) + 1) ^ 7 * (J₀ : ℝ)⁻¹ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul (mul_le_mul_of_nonneg_left h1 hMfac_pos.le) h2
                (pow_nonneg (add_nonneg (Nat.cast_nonneg _) zero_le_one) 4)
                (mul_nonneg hMfac_pos.le (pow_nonneg (zero_le_one.trans (hl1 _)) 5)))
              (pow_nonneg hh_nn 7)) hJinv_nn
          exact ⟨hb1.1.trans hstep, hb1.2.1.trans hstep⟩
        · have hb1 := hsingle_bd (α 4) (r' (aOutSlot isA2)) (n.val (aOutSlot isA2)) (hhi_m n _)
          have h1 : ((r' (aOutSlot isA2) : ℝ) + 1) ^ 3 ≤ ((l' (aOutSlot isA2) : ℝ) + 1) ^ 4 :=
            (pow_le_pow_left₀ (add_nonneg (Nat.cast_nonneg _) zero_le_one) (hr'l _) 3).trans (pow_le_pow_right₀ (hl'1 _) (by decide))
          have hstep : M_fac * ((r' (aOutSlot isA2) : ℝ) + 1) ^ 3 * ((h : ℝ) + 1) ^ 2 * (J₀ : ℝ)⁻¹ ≤
              M_fac * ((l' (aOutSlot isA2) : ℝ) + 1) ^ 4 * ((h : ℝ) + 1) ^ 2 * (J₀ : ℝ)⁻¹ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hMfac_pos.le) (pow_nonneg hh_nn 2)) hJinv_nn
          exact ⟨hb1.1.trans hstep, hb1.2.1.trans hstep⟩
      have hMprod_eq : (∏ k : Fin 5, Mk k) =
          M_fac ^ 5 * ((h : ℝ) + 1) ^ 25 * (J₀ : ℝ)⁻¹ ^ 5 *
            (∏ i : Fin 4, ((l i : ℝ) + 1) ^ 5) * (∏ j : Fin 4, ((l' j : ℝ) + 1) ^ 4) := by
        have hmk0 : (⟨0, by decide⟩ : Fin 4) = 0 := rfl
        have hmk1 : (⟨1, by decide⟩ : Fin 4) = 1 := rfl
        have hmk2 : (⟨2, by decide⟩ : Fin 4) = 2 := rfl
        have hmk3 : (⟨3, by decide⟩ : Fin 4) = 3 := rfl
        cases isA2 <;>
          · simp only [Fin.prod_univ_five, Fin.prod_univ_four, Mk, aOutSlot, Fin.val_zero, Fin.val_one, Fin.val_two,
              show (3 : Fin 5).val = 3 from rfl, show (4 : Fin 5).val = 4 from rfl,
              show (0 : ℕ) < 4 by decide, show (1 : ℕ) < 4 by decide, show (2 : ℕ) < 4 by decide,
              show (3 : ℕ) < 4 by decide, show ¬((4 : ℕ) < 4) by decide, ↓reduceDIte,
              Bool.false_eq_true, ↓reduceIte, hmk0, hmk1, hmk2, hmk3, Fin.reduceEq]
            generalize ((l 0 : ℝ) + 1) = L0; generalize ((l 1 : ℝ) + 1) = L1
            generalize ((l 2 : ℝ) + 1) = L2; generalize ((l 3 : ℝ) + 1) = L3
            generalize ((l' 0 : ℝ) + 1) = R0; generalize ((l' 1 : ℝ) + 1) = R1
            generalize ((l' 2 : ℝ) + 1) = R2; generalize ((l' 3 : ℝ) + 1) = R3
            generalize ((h : ℝ) + 1) = H1; ring
      have hMprod_le : (∏ k : Fin 5, Mk k) ≤ M_fac ^ 5 * ((h : ℝ) + 1) ^ 25 * (J₀ : ℝ)⁻¹ ^ 5 *
          (∏ i : Fin 4, ((l i : ℝ) + 1) ^ 7) * (∏ j : Fin 4, ((l' j : ℝ) + 1) ^ 7) := by
        rw [hMprod_eq]
        have h1 : (∏ i : Fin 4, ((l i : ℝ) + 1) ^ 5) ≤ ∏ i : Fin 4, ((l i : ℝ) + 1) ^ 7 :=
          Finset.prod_le_prod (fun i _ => pow_nonneg (zero_le_one.trans (hl1 i)) 5) fun i _ => pow_le_pow_right₀ (hl1 i) (by decide)
        have h2 : (∏ j : Fin 4, ((l' j : ℝ) + 1) ^ 4) ≤ ∏ j : Fin 4, ((l' j : ℝ) + 1) ^ 7 :=
          Finset.prod_le_prod (fun j _ => pow_nonneg (zero_le_one.trans (hl'1 j)) 4) fun j _ => pow_le_pow_right₀ (hl'1 j) (by decide)
        have hpref_nn : 0 ≤ M_fac ^ 5 * ((h : ℝ) + 1) ^ 25 * (J₀ : ℝ)⁻¹ ^ 5 :=
          mul_nonneg (mul_nonneg (pow_nonneg hMfac_pos.le 5) (pow_nonneg hh_nn 25)) (pow_nonneg hJinv_nn 5)
        exact mul_le_mul (mul_le_mul_of_nonneg_left h1 hpref_nn) h2
          (Finset.prod_nonneg fun j _ => pow_nonneg (zero_le_one.trans (hl'1 j)) 4)
          (mul_nonneg hpref_nn (Finset.prod_nonneg fun i _ => pow_nonneg (zero_le_one.trans (hl1 i)) 7))
      refine ⟨hMk, hMprod_le, ?_⟩
      refine (abs_prod5_sub_prod5_le _ _ Mk (fun k => (hMk k).1) (fun k => (hMk k).2)).trans ?_
      have hMk_pos : ∀ k : Fin 5, 0 < Mk k := fun k => by dsimp only [Mk]; split_ifs <;> positivity
      have hMne : M_fac ≠ 0 := hMfac_pos.ne'
      have hterm_k : ∀ k : Fin 5,
          |fiveVarIdDiscFactor hl hJ₀ hJ τ b isA2 α r r' m n k - fiveVarIdContFactor hl hJ₀ τ b isA2 α r r' m n k| *
            ∏ j ∈ Finset.univ.erase k, Mk j ≤
          D_fac * M_fac ^ 4 * ((h : ℝ) + 1) ^ 29 * coarseMeshDiam hl hJ * (J₀ : ℝ)⁻¹ ^ 5 *
            (∏ i : Fin 4, ((l i : ℝ) + 1) ^ 7) * (∏ j : Fin 4, ((l' j : ℝ) + 1) ^ 7) := by
        intro k
        have hrat : |fiveVarIdDiscFactor hl hJ₀ hJ τ b isA2 α r r' m n k - fiveVarIdContFactor hl hJ₀ τ b isA2 α r r' m n k| ≤
            (D_fac / M_fac) * ((h : ℝ) + 1) ^ 4 * coarseMeshDiam hl hJ *
              ((if hk : k.val < 4 then
                  let i : Fin 4 := ⟨k.val, hk⟩
                  ((l i : ℝ) + 1) ^ 2 * ((l' i : ℝ) + 1) ^ 2
                else ((l' (aOutSlot isA2) : ℝ) + 1) ^ 2) * Mk k) := by
          unfold fiveVarIdDiscFactor fiveVarIdContFactor; dsimp only [Mk]
          split_ifs with hk hi
          · have hb1 := hsingle_bd (α k) (r ⟨k.val, hk⟩) (m.val ⟨k.val, hk⟩) (hhi_m m _)
            have h1 := pow_le_pow_left₀ (add_nonneg (Nat.cast_nonneg _) zero_le_one) (hrl ⟨k.val, hk⟩) 5
            have h2 : (1 : ℝ) ≤ ((l ⟨k.val, hk⟩ : ℝ) + 1) ^ 2 := one_le_pow₀ (hl1 _)
            have h3 : (1 : ℝ) ≤ ((l' ⟨k.val, hk⟩ : ℝ) + 1) ^ 2 := one_le_pow₀ (hl'1 _)
            have hh2 : ((h : ℝ) + 1) ^ 4 ≤ ((h : ℝ) + 1) ^ 6 := pow_le_pow_right₀ hh1 (by decide)
            have hstep1 : D_fac * ((r ⟨k.val, hk⟩ : ℝ) + 1) ^ 5 * ((h : ℝ) + 1) ^ 4 * coarseMeshDiam hl hJ * (J₀ : ℝ)⁻¹ ≤
                D_fac * ((l ⟨k.val, hk⟩ : ℝ) + 1) ^ 5 * ((h : ℝ) + 1) ^ 6 * coarseMeshDiam hl hJ * (J₀ : ℝ)⁻¹ :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                (mul_le_mul (mul_le_mul_of_nonneg_left h1 hDfac_pos.le) hh2 (pow_nonneg hh_nn 4)
                  (mul_nonneg hDfac_pos.le (pow_nonneg (zero_le_one.trans (hl1 _)) 5)))
                hd_nn) hJinv_nn
            have hprod1 : (1 : ℝ) ≤ ((l ⟨k.val, hk⟩ : ℝ) + 1) ^ 2 * ((l' ⟨k.val, hk⟩ : ℝ) + 1) ^ 2 :=
              one_le_mul_of_one_le_of_one_le h2 h3
            exact hb1.2.2.trans (hstep1.trans ((le_mul_of_one_le_right
              (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hDfac_pos.le (pow_nonneg (zero_le_one.trans (hl1 _)) 5)) (pow_nonneg hh_nn 6)) hd_nn) hJinv_nn)
              hprod1).trans_eq (fiveVarId_rat_eq1 D_fac M_fac _ _ _ _ _ hMne)))
          · have hb1 := hpair_bd (α k) (r ⟨k.val, hk⟩) (r' ⟨k.val, hk⟩) (m.val ⟨k.val, hk⟩) (n.val ⟨k.val, hk⟩)
              (hhi_m m _) (hhi_m n _)
            have h1 := pow_le_pow_left₀ (add_nonneg (Nat.cast_nonneg _) zero_le_one) (hrl ⟨k.val, hk⟩) 7
            have h2 := pow_le_pow_left₀ (add_nonneg (Nat.cast_nonneg _) zero_le_one) (hr'l ⟨k.val, hk⟩) 6
            have hstep2 : D_fac * ((r ⟨k.val, hk⟩ : ℝ) + 1) ^ 7 * ((r' ⟨k.val, hk⟩ : ℝ) + 1) ^ 6 *
                    ((h : ℝ) + 1) ^ 11 * coarseMeshDiam hl hJ * (J₀ : ℝ)⁻¹ ≤
                D_fac * ((l ⟨k.val, hk⟩ : ℝ) + 1) ^ 7 * ((l' ⟨k.val, hk⟩ : ℝ) + 1) ^ 6 *
                    ((h : ℝ) + 1) ^ 11 * coarseMeshDiam hl hJ * (J₀ : ℝ)⁻¹ :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                (mul_le_mul (mul_le_mul_of_nonneg_left h1 hDfac_pos.le) h2
                  (pow_nonneg (add_nonneg (Nat.cast_nonneg _) zero_le_one) 6)
                  (mul_nonneg hDfac_pos.le (pow_nonneg (zero_le_one.trans (hl1 _)) 7)))
                (pow_nonneg hh_nn 11)) hd_nn) hJinv_nn
            exact hb1.2.2.trans (hstep2.trans_eq (fiveVarId_rat_eq2 D_fac M_fac _ _ _ _ _ hMne))
          · have hb1 := hsingle_bd (α 4) (r' (aOutSlot isA2)) (n.val (aOutSlot isA2)) (hhi_m n _)
            have h1 : ((r' (aOutSlot isA2) : ℝ) + 1) ^ 5 ≤ ((l' (aOutSlot isA2) : ℝ) + 1) ^ 6 :=
              (pow_le_pow_left₀ (add_nonneg (Nat.cast_nonneg _) zero_le_one) (hr'l _) 5).trans (pow_le_pow_right₀ (hl'1 _) (by decide))
            have hh2 : ((h : ℝ) + 1) ^ 4 ≤ ((h : ℝ) + 1) ^ 6 := pow_le_pow_right₀ hh1 (by decide)
            have hstep3 : D_fac * ((r' (aOutSlot isA2) : ℝ) + 1) ^ 5 * ((h : ℝ) + 1) ^ 4 * coarseMeshDiam hl hJ * (J₀ : ℝ)⁻¹ ≤
                D_fac * ((l' (aOutSlot isA2) : ℝ) + 1) ^ 6 * ((h : ℝ) + 1) ^ 6 * coarseMeshDiam hl hJ * (J₀ : ℝ)⁻¹ :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                (mul_le_mul (mul_le_mul_of_nonneg_left h1 hDfac_pos.le) hh2 (pow_nonneg hh_nn 4)
                  (mul_nonneg hDfac_pos.le (pow_nonneg (zero_le_one.trans (hl'1 _)) 6)))
                hd_nn) hJinv_nn
            exact hb1.2.2.trans (hstep3.trans_eq (fiveVarId_rat_eq3 D_fac M_fac _ _ _ _ hMne))
        have hprod_k : Mk k * ∏ j ∈ Finset.univ.erase k, Mk j = ∏ j : Fin 5, Mk j :=
          Finset.mul_prod_erase Finset.univ Mk (Finset.mem_univ k)
        have hbump := fiveVarId_bump_le isA2 l l' k
        have hpref2_nn : 0 ≤ (D_fac / M_fac) * ((h : ℝ) + 1) ^ 4 * coarseMeshDiam hl hJ *
            (M_fac ^ 5 * ((h : ℝ) + 1) ^ 25 * (J₀ : ℝ)⁻¹ ^ 5) :=
          mul_nonneg (mul_nonneg (mul_nonneg (div_nonneg hDfac_pos.le hMfac_pos.le) (pow_nonneg hh_nn 4)) hd_nn)
            (mul_nonneg (mul_nonneg (pow_nonneg hMfac_pos.le 5) (pow_nonneg hh_nn 25)) (pow_nonneg hJinv_nn 5))
        calc _ ≤ ((D_fac / M_fac) * ((h : ℝ) + 1) ^ 4 * coarseMeshDiam hl hJ *
              (if hk : k.val < 4 then let i : Fin 4 := ⟨k.val, hk⟩; ((l i : ℝ) + 1) ^ 2 * ((l' i : ℝ) + 1) ^ 2
               else ((l' (aOutSlot isA2) : ℝ) + 1) ^ 2)) * (Mk k * ∏ j ∈ Finset.univ.erase k, Mk j) := by
              have := mul_le_mul_of_nonneg_right hrat (Finset.prod_nonneg (s := Finset.univ.erase k) fun j _ => (hMk_pos j).le)
              exact this.trans_eq (by rw [← mul_assoc (D_fac / M_fac * ((h : ℝ) + 1) ^ 4 * coarseMeshDiam hl hJ), mul_assoc])
          _ = (D_fac / M_fac) * ((h : ℝ) + 1) ^ 4 * coarseMeshDiam hl hJ *
                (M_fac ^ 5 * ((h : ℝ) + 1) ^ 25 * (J₀ : ℝ)⁻¹ ^ 5) *
                ((if hk : k.val < 4 then let i : Fin 4 := ⟨k.val, hk⟩; ((l i : ℝ) + 1) ^ 2 * ((l' i : ℝ) + 1) ^ 2
                  else ((l' (aOutSlot isA2) : ℝ) + 1) ^ 2) *
                 ((∏ i : Fin 4, ((l i : ℝ) + 1) ^ 5) * (∏ j : Fin 4, ((l' j : ℝ) + 1) ^ 4))) := by
              rw [hprod_k, hMprod_eq, mul_assoc (M_fac ^ 5 * ((h : ℝ) + 1) ^ 25 * (J₀ : ℝ)⁻¹ ^ 5)]
              have hsw : ∀ (a b c d : ℝ), a * c * (b * d) = a * b * (c * d) := fun _ _ _ _ => by ring
              exact hsw _ _ _ _
          _ ≤ (D_fac / M_fac) * ((h : ℝ) + 1) ^ 4 * coarseMeshDiam hl hJ *
                (M_fac ^ 5 * ((h : ℝ) + 1) ^ 25 * (J₀ : ℝ)⁻¹ ^ 5) *
                ((∏ i : Fin 4, ((l i : ℝ) + 1) ^ 7) * (∏ j : Fin 4, ((l' j : ℝ) + 1) ^ 7)) :=
              mul_le_mul_of_nonneg_left hbump hpref2_nn
          _ = _ := fiveVarId_scale_eq D_fac M_fac _ _ _ _ _ hMne
      exact (Finset.sum_le_sum fun k _ => hterm_k k).trans (by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
        simp only [mul_assoc]; exact le_rfl)
    have hpow8 : ∀ q : Fin 4 → ℕ, (∏ i : Fin 4, ((q i : ℝ) + 1)) * (∏ i : Fin 4, ((q i : ℝ) + 1) ^ 7) =
        ∏ i : Fin 4, ((q i : ℝ) + 1) ^ 8 := fun q => by
      rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun i _ => by ring
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [tDisc, maj]; rw [abs_mul, abs_mul]
      let B_M := M_fac ^ 5 * ((h : ℝ) + 1) ^ 25 * (J₀ : ℝ)⁻¹ ^ 5 *
        (∏ i : Fin 4, ((l i : ℝ) + 1) ^ 7) * (∏ j : Fin 4, ((l' j : ℝ) + 1) ^ 7)
      have hb : |∑ r ∈ box l, ∑ r' ∈ box l', (∏ i, chebToQHCoeff hl (l i) (r i)) * (∏ j, chebToQHCoeff hl (l' j) (r' j)) *
          ∏ k : Fin 5, fiveVarIdDiscFactor hl hJ₀ hJ τ b isA2 α r r' m n k| ≤ ∑ _r ∈ box l, ∑ _r' ∈ box l', B_M :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r hr =>
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r' hr' => by
            rw [abs_mul, abs_mul]
            have h3 : |∏ k : Fin 5, fiveVarIdDiscFactor hl hJ₀ hJ τ b isA2 α r r' m n k| ≤ B_M := by
              rw [Finset.abs_prod]
              exact (Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun k _ => ((hbox_le r hr r' hr').1 k).1).trans
                (hbox_le r hr r' hr').2.1
            calc _ ≤ 1 * 1 * B_M := mul_le_mul (mul_le_mul (hcheb1 l r) (hcheb1 l' r') (abs_nonneg _) zero_le_one) h3 (abs_nonneg _) (by norm_num)
              _ = B_M := by rw [one_mul, one_mul]))
      refine (mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq ?_
      simp only [Finset.sum_const, nsmul_eq_mul, hcard_box, B_M]
      calc |cG4.coeff l| * |cG4.coeff l'| * ((∏ i, ((l i : ℝ) + 1)) * ((∏ j, ((l' j : ℝ) + 1)) *
              (M_fac ^ 5 * ((h : ℝ) + 1) ^ 25 * (J₀ : ℝ)⁻¹ ^ 5 * (∏ i, ((l i : ℝ) + 1) ^ 7) * (∏ j, ((l' j : ℝ) + 1) ^ 7))))
          = (M_fac ^ 5 * ((h : ℝ) + 1) ^ 25 * (J₀ : ℝ)⁻¹ ^ 5) *
              ((|cG4.coeff l| * ((∏ i, ((l i : ℝ) + 1)) * (∏ i, ((l i : ℝ) + 1) ^ 7))) *
               (|cG4.coeff l'| * ((∏ j, ((l' j : ℝ) + 1)) * (∏ j, ((l' j : ℝ) + 1) ^ 7)))) := by
            have hpm : ∀ (c1 c2 p1 p2 A q1 q2 : ℝ), c1 * c2 * (p1 * (p2 * (A * q1 * q2))) = A * ((c1 * (p1 * q1)) * (c2 * (p2 * q2))) := by intros; ring
            exact hpm _ _ _ _ _ _ _
        _ = _ := by rw [hpow8 l, hpow8 l']
    · dsimp only [tCont, maj]; rw [abs_mul, abs_mul]
      let B_M := M_fac ^ 5 * ((h : ℝ) + 1) ^ 25 * (J₀ : ℝ)⁻¹ ^ 5 *
        (∏ i : Fin 4, ((l i : ℝ) + 1) ^ 7) * (∏ j : Fin 4, ((l' j : ℝ) + 1) ^ 7)
      have hb : |∑ r ∈ box l, ∑ r' ∈ box l', (∏ i, chebToQHCoeff hl (l i) (r i)) * (∏ j, chebToQHCoeff hl (l' j) (r' j)) *
          ∏ k : Fin 5, fiveVarIdContFactor hl hJ₀ τ b isA2 α r r' m n k| ≤ ∑ _r ∈ box l, ∑ _r' ∈ box l', B_M :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r hr =>
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r' hr' => by
            rw [abs_mul, abs_mul]
            have h3 : |∏ k : Fin 5, fiveVarIdContFactor hl hJ₀ τ b isA2 α r r' m n k| ≤ B_M := by
              rw [Finset.abs_prod]
              exact (Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun k _ => ((hbox_le r hr r' hr').1 k).2).trans
                (hbox_le r hr r' hr').2.1
            calc _ ≤ 1 * 1 * B_M := mul_le_mul (mul_le_mul (hcheb1 l r) (hcheb1 l' r') (abs_nonneg _) zero_le_one) h3 (abs_nonneg _) (by norm_num)
              _ = B_M := by rw [one_mul, one_mul]))
      refine (mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq ?_
      simp only [Finset.sum_const, nsmul_eq_mul, hcard_box, B_M]
      calc |cG4.coeff l| * |cG4.coeff l'| * ((∏ i, ((l i : ℝ) + 1)) * ((∏ j, ((l' j : ℝ) + 1)) *
              (M_fac ^ 5 * ((h : ℝ) + 1) ^ 25 * (J₀ : ℝ)⁻¹ ^ 5 * (∏ i, ((l i : ℝ) + 1) ^ 7) * (∏ j, ((l' j : ℝ) + 1) ^ 7))))
          = (M_fac ^ 5 * ((h : ℝ) + 1) ^ 25 * (J₀ : ℝ)⁻¹ ^ 5) *
              ((|cG4.coeff l| * ((∏ i, ((l i : ℝ) + 1)) * (∏ i, ((l i : ℝ) + 1) ^ 7))) *
               (|cG4.coeff l'| * ((∏ j, ((l' j : ℝ) + 1)) * (∏ j, ((l' j : ℝ) + 1) ^ 7)))) := by
            have hpm : ∀ (c1 c2 p1 p2 A q1 q2 : ℝ), c1 * c2 * (p1 * (p2 * (A * q1 * q2))) = A * ((c1 * (p1 * q1)) * (c2 * (p2 * q2))) := by intros; ring
            exact hpm _ _ _ _ _ _ _
        _ = _ := by rw [hpow8 l, hpow8 l']
    · dsimp only [tDisc, tCont, maj]; rw [← mul_sub, abs_mul, abs_mul]
      simp_rw [← Finset.sum_sub_distrib, ← mul_sub]
      let B_D := 5 * D_fac * M_fac ^ 4 * ((h : ℝ) + 1) ^ 29 * coarseMeshDiam hl hJ * (J₀ : ℝ)⁻¹ ^ 5 *
        (∏ i : Fin 4, ((l i : ℝ) + 1) ^ 7) * (∏ j : Fin 4, ((l' j : ℝ) + 1) ^ 7)
      have hb : |∑ r ∈ box l, ∑ r' ∈ box l', (∏ i, chebToQHCoeff hl (l i) (r i)) * (∏ j, chebToQHCoeff hl (l' j) (r' j)) *
          ((∏ k : Fin 5, fiveVarIdDiscFactor hl hJ₀ hJ τ b isA2 α r r' m n k) -
           (∏ k : Fin 5, fiveVarIdContFactor hl hJ₀ τ b isA2 α r r' m n k))| ≤ ∑ _r ∈ box l, ∑ _r' ∈ box l', B_D :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r hr =>
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r' hr' => by
            rw [abs_mul, abs_mul]
            calc _ ≤ 1 * 1 * B_D :=
                  mul_le_mul (mul_le_mul (hcheb1 l r) (hcheb1 l' r') (abs_nonneg _) zero_le_one)
                    (hbox_le r hr r' hr').2.2 (abs_nonneg _) (by norm_num)
              _ = B_D := by rw [one_mul, one_mul]))
      refine (mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq ?_
      simp only [Finset.sum_const, nsmul_eq_mul, hcard_box, B_D]
      calc |cG4.coeff l| * |cG4.coeff l'| * ((∏ i, ((l i : ℝ) + 1)) * ((∏ j, ((l' j : ℝ) + 1)) *
              (5 * D_fac * M_fac ^ 4 * ((h : ℝ) + 1) ^ 29 * coarseMeshDiam hl hJ * (J₀ : ℝ)⁻¹ ^ 5 *
                (∏ i, ((l i : ℝ) + 1) ^ 7) * (∏ j, ((l' j : ℝ) + 1) ^ 7))))
          = (5 * D_fac * M_fac ^ 4 * ((h : ℝ) + 1) ^ 29 * coarseMeshDiam hl hJ * (J₀ : ℝ)⁻¹ ^ 5) *
              ((|cG4.coeff l| * ((∏ i, ((l i : ℝ) + 1)) * (∏ i, ((l i : ℝ) + 1) ^ 7))) *
               (|cG4.coeff l'| * ((∏ j, ((l' j : ℝ) + 1)) * (∏ j, ((l' j : ℝ) + 1) ^ 7)))) := by
            have hpm : ∀ (c1 c2 p1 p2 A q1 q2 : ℝ), c1 * c2 * (p1 * (p2 * (A * q1 * q2))) = A * ((c1 * (p1 * q1)) * (c2 * (p2 * q2))) := by intros; ring
            exact hpm _ _ _ _ _ _ _
        _ = _ := by rw [hpow8 l, hpow8 l']
  have hsum_tD : Summable tDisc :=
    Summable.of_norm_bounded (hsum_maj.mul_left _) fun p => by rw [Real.norm_eq_abs]; exact (ht_bd p).1
  have hsum_tC : Summable tCont :=
    Summable.of_norm_bounded (hsum_maj.mul_left _) fun p => by rw [Real.norm_eq_abs]; exact (ht_bd p).2.1
  refine ⟨hsum_tC, ?_⟩
  rw [fiveVarId_fineSum_eq_tsum hl hJ₀ hJ isA2 h α m n, ← hsum_tD.tsum_sub hsum_tC]
  let C_diff : ℝ := 5 * D_fac * M_fac ^ 4 * ((h : ℝ) + 1) ^ 29 * coarseMeshDiam hl hJ * (J₀ : ℝ)⁻¹ ^ 5
  have hle : ∀ p, ‖tDisc p - tCont p‖ ≤ C_diff * maj p := fun p => by
    rw [Real.norm_eq_abs]; exact (ht_bd p).2.2
  have hsum_rhs : Summable (fun p => C_diff * maj p) := hsum_maj.mul_left C_diff
  have hsum_abs : Summable (fun p => ‖tDisc p - tCont p‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle hsum_rhs
  have h1 : |∑' p, (tDisc p - tCont p)| ≤ ∑' p, ‖tDisc p - tCont p‖ := by
    rw [← Real.norm_eq_abs]; exact norm_tsum_le_tsum_norm hsum_abs
  have h2 : (∑' p, ‖tDisc p - tCont p‖) ≤ ∑' p, C_diff * maj p :=
    Summable.tsum_le_tsum hle hsum_abs hsum_rhs
  have h3 : (∑' p, C_diff * maj p) = (5 * D_fac * M_fac ^ 4 * S_G ^ 2) * ((h : ℝ) + 1) ^ 29 * coarseMeshDiam hl hJ * (J₀ : ℝ)⁻¹ ^ 5 := by
    rw [tsum_mul_left, htsum_maj]; dsimp only [C_diff]
    have hpt : ∀ (a b c d s : ℝ), a * b * c * d * s = a * s * b * c * d := by intros; ring
    exact hpt _ _ _ _ _
  refine (h1.trans (h2.trans_eq h3)).trans ?_
  have hK : 5 * D_fac * M_fac ^ 4 * S_G ^ 2 ≤ K_5d := by dsimp only [K_5d]; linarith
  gcongr

/-- Coordinate factor of `nativeMatA1` (`isA2 = false`) and `nativeMatA2` (`isA2 = true`) for mode `(r, r', qs)`. -/
def nativeAFactor {lam : ℝ} (hl : 0 < lam) (θ : ℝ) (isA2 : Bool) (r r' qs : Fin 4 → ℕ)
    (i : Fin 4) (j q : ℕ) : ℝ :=
  if i = aOutSlot isA2 then
    native1DCoeff hl θ (r i) j (aQMode isA2 qs i) * native1DCoeff hl θ (r' i) q (qs 3)
  else
    ∑ p ∈ Finset.range (r i + r' i + 1), tripleQH hl (r i) (r' i) p *
      nativePairKernel hl θ p (aQMode isA2 qs i) j q

/-- Continuous PM coordinate factor matching `nativeAFactor` (after summing `α : Fin 5 → Fin J₀` against `∏ avg e_{qs}`). -/
def pmAFactor {lam : ℝ} (hl : 0 < lam) {J₀ : ℕ} (hJ₀ : 0 < J₀) (τ b : ℝ) (isA2 : Bool)
    (r r' qs : Fin 4 → ℕ) (i : Fin 4) (j q : ℕ) : ℝ :=
  if i = aOutSlot isA2 then
    (∑ α : Fin J₀, pmCellCoeff hl hJ₀ τ b α (r i) j * cellProbAvg hl hJ₀ α (orthoQHermite lam (aQMode isA2 qs i))) *
    (∑ β : Fin J₀, pmCellCoeff hl hJ₀ τ b β (r' i) q * cellProbAvg hl hJ₀ β (orthoQHermite lam (qs 3)))
  else
    ∑ p ∈ Finset.range (r i + r' i + 1), tripleQH hl (r i) (r' i) p *
      ∑ α : Fin J₀, pmPairKernel hl hJ₀ τ b α p j q * cellProbAvg hl hJ₀ α (orthoQHermite lam (aQMode isA2 qs i))

/-- Exact `tsum` expansion of `(1/16) * nativeMatA1` (`isA2 = false`) and `(1/16) * nativeMatA2` (`isA2 = true`)
into Chebyshev modes `(l, l', ps) : (Fin 4 → ℕ) × (Fin 4 → ℕ) × (Fin 4 → ℕ)`. -/
theorem nativeMatA_eq_tsum {lam : ℝ} (hl : 0 < lam) (isA2 : Bool) {θ : ℝ} (hθ : 0 ≤ θ)
    (h : ℕ) (m n : HeadIdx4 h) :
    let cG4 := nativeG4_chebRep hl
    let cK4 := nativeQCumulant_chebRep hl 4
    let box (q : Fin 4 → ℕ) : Finset (Fin 4 → ℕ) := Fintype.piFinset fun i => Finset.range (q i + 1)
    let μ : Measure ℝ := qLaw hl
    (∫ x₀, ∫ x₁, ∫ x₂, ∫ x₃, ∫ y,
        fullDressedBasis4 lam m.val x₀ x₁ x₂ x₃ *
        fullDressedBasis4 lam n.val x₀ (if isA2 then x₁ else y) (if isA2 then y else x₂) x₃ *
        nativeK4Theta hl θ (if isA2 then ![x₁, x₂, x₃, y] else ![x₀, x₁, x₂, y])
        ∂μ ∂μ ∂μ ∂μ ∂μ) =
    ∑' triple : (Fin 4 → ℕ) × (Fin 4 → ℕ) × (Fin 4 → ℕ),
      cG4.coeff triple.1 * cG4.coeff triple.2.1 * cK4.coeff triple.2.2 *
        ∑ r ∈ box triple.1, ∑ r' ∈ box triple.2.1, ∑ qs ∈ box triple.2.2,
          (∏ i : Fin 4, chebToQHCoeff hl (triple.1 i) (r i)) *
          (∏ j : Fin 4, chebToQHCoeff hl (triple.2.1 j) (r' j)) *
          (∏ k : Fin 4, chebToQHCoeff hl (triple.2.2 k) (qs k)) *
          ∏ i : Fin 4, nativeAFactor hl θ isA2 r r' qs i (m.val i) (n.val i) := by
  intro cG4 cK4 box μ
  let μ5 : Measure (Fin 5 → ℝ) := Measure.pi fun _ : Fin 5 => μ
  haveI : IsProbabilityMeasure μ := inferInstance
  haveI : IsProbabilityMeasure μ5 := inferInstance
  have hR : 1 < chebR lam := chebR_gt_one hl
  have ha : 0 < bohrRawRadius lam := (bohr_raw_radius_lt_wall hl).1
  have hBq : 0 < qHermiteConst lam := qHermiteConst_pos hl
  -- First rewrite the iterated 5-fold integral as a `Measure.pi` integral over `xs : Fin 5 → ℝ`:
  let slotM : Fin 4 → Fin 5 := fun i => i.castSucc
  let slotN : Fin 4 → Fin 5 := aSlotN isA2
  let slotK : Fin 4 → Fin 5 := aKapSlot isA2
  have hiter : (∫ x₀, ∫ x₁, ∫ x₂, ∫ x₃, ∫ y,
        fullDressedBasis4 lam m.val x₀ x₁ x₂ x₃ *
        fullDressedBasis4 lam n.val x₀ (if isA2 then x₁ else y) (if isA2 then y else x₂) x₃ *
        nativeK4Theta hl θ (if isA2 then ![x₁, x₂, x₃, y] else ![x₀, x₁, x₂, y])
        ∂μ ∂μ ∂μ ∂μ ∂μ) =
      ∫ xs : Fin 5 → ℝ,
        fullDressedBasis4 lam m.val (xs 0) (xs 1) (xs 2) (xs 3) *
        fullDressedBasis4 lam n.val (xs (slotN 0)) (xs (slotN 1)) (xs (slotN 2)) (xs (slotN 3)) *
        nativeK4Theta hl θ (fun j => xs (slotK j)) ∂μ5 := by
    let F5 (xs : Fin 5 → ℝ) : ℝ :=
      fullDressedBasis4 lam m.val (xs 0) (xs 1) (xs 2) (xs 3) *
      fullDressedBasis4 lam n.val (xs (slotN 0)) (xs (slotN 1)) (xs (slotN 2)) (xs (slotN 3)) *
      nativeK4Theta hl θ (fun j => xs (slotK j))
    have hF5_cont : ContinuousOn F5 (Set.pi Set.univ fun _ : Fin 5 => Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) := by
      let R₁ := (1 + chebR lam) / 2
      have hR₁ : 1 < R₁ := by dsimp only [R₁]; linarith
      have hR₁lt : R₁ < chebR lam := by dsimp only [R₁]; linarith
      obtain ⟨cK4θ, _⟩ := markovKernelPow_chebRep hl hR₁.le hR₁lt hθ (nativeQCumulant_chebRep hl 4)
      have h1 : ContinuousOn (fun xs : Fin 5 → ℝ => fullDressedBasis4 lam m.val (xs 0) (xs 1) (xs 2) (xs 3))
          (Set.pi Set.univ fun _ : Fin 5 => Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) := by
        have hproj : Continuous (fun xs : Fin 5 → ℝ => ![xs 0, xs 1, xs 2, xs 3]) :=
          continuous_pi fun i => by fin_cases i <;> exact continuous_apply _
        have heq : (fun xs : Fin 5 → ℝ => fullDressedBasis4 lam m.val (xs 0) (xs 1) (xs 2) (xs 3)) =
            (fun ys : Fin 4 → ℝ => fullDressedBasis4 lam m.val (ys 0) (ys 1) (ys 2) (ys 3)) ∘
              (fun xs : Fin 5 → ℝ => ![xs 0, xs 1, xs 2, xs 3]) := by
          funext xs; dsimp only [Function.comp_apply]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
            Matrix.head_cons, Matrix.tail_cons]
        rw [heq]
        exact (fullDressedBasis4_continuousOn hl m.val).comp hproj.continuousOn
          fun xs hxs i _ => by fin_cases i <;> exact hxs _ (Set.mem_univ _)
      have h2 : ContinuousOn (fun xs : Fin 5 → ℝ => fullDressedBasis4 lam n.val (xs (slotN 0)) (xs (slotN 1)) (xs (slotN 2)) (xs (slotN 3)))
          (Set.pi Set.univ fun _ : Fin 5 => Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) := by
        have hproj : Continuous (fun xs : Fin 5 → ℝ => ![xs (slotN 0), xs (slotN 1), xs (slotN 2), xs (slotN 3)]) :=
          continuous_pi fun i => by fin_cases i <;> exact continuous_apply _
        have heq : (fun xs : Fin 5 → ℝ => fullDressedBasis4 lam n.val (xs (slotN 0)) (xs (slotN 1)) (xs (slotN 2)) (xs (slotN 3))) =
            (fun ys : Fin 4 → ℝ => fullDressedBasis4 lam n.val (ys 0) (ys 1) (ys 2) (ys 3)) ∘
              (fun xs : Fin 5 → ℝ => ![xs (slotN 0), xs (slotN 1), xs (slotN 2), xs (slotN 3)]) := by
          funext xs; dsimp only [Function.comp_apply]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
            Matrix.head_cons, Matrix.tail_cons]
        rw [heq]
        exact (fullDressedBasis4_continuousOn hl n.val).comp hproj.continuousOn
          fun xs hxs i _ => by fin_cases i <;> exact hxs _ (Set.mem_univ _)
      have h3 : ContinuousOn (fun xs : Fin 5 → ℝ => nativeK4Theta hl θ (fun j => xs (slotK j)))
          (Set.pi Set.univ fun _ : Fin 5 => Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) :=
        ((cK4θ.continuousOn_Icc hl hR₁).comp (continuous_pi fun j : Fin 4 => continuous_apply (slotK j)).continuousOn
          fun xs hxs j _ => hxs (slotK j) (Set.mem_univ _))
      exact (h1.mul h2).mul h3
    have hpi := pi_integral_fin5 hl hF5_cont
    refine (?_ : _ = _).trans hpi.symm
    refine integral_congr_ae (Eventually.of_forall fun x₀ => integral_congr_ae (Eventually.of_forall fun x₁ =>
      integral_congr_ae (Eventually.of_forall fun x₂ => integral_congr_ae (Eventually.of_forall fun x₃ =>
        integral_congr_ae (Eventually.of_forall fun y => ?_)))))
    dsimp only [F5, slotN, slotK, aSlotN, aKapSlot, aOutSlot]
    cases isA2
    · have hK : (fun j : Fin 4 => (![x₀, x₁, x₂, x₃, y] : Fin 5 → ℝ) ((![0, 1, 2, 4] : Fin 4 → Fin 5) j)) = ![x₀, x₁, x₂, y] := by
        funext j; fin_cases j <;> rfl
      simp only [Bool.false_eq_true, ↓reduceIte, hK]; rfl
    · have hK : (fun j : Fin 4 => (![x₀, x₁, x₂, x₃, y] : Fin 5 → ℝ) ((![1, 2, 3, 4] : Fin 4 → Fin 5) j)) = ![x₁, x₂, x₃, y] := by
        funext j; fin_cases j <;> rfl
      simp only [↓reduceIte, hK]; rfl
  rw [hiter]
  have hI_ae : ∀ᵐ xs : Fin 5 → ℝ ∂μ5, ∀ k : Fin 5, xs k ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) :=
    ae_all_iff.mpr fun k =>
      (MeasureTheory.measurePreserving_eval (fun _ : Fin 5 => μ) k).quasiMeasurePreserving.ae (qLaw_ae_mem_Icc hl)
  let phiG (l : Fin 4 → ℕ) (sl : Fin 4 → Fin 5) (xs : Fin 5 → ℝ) : ℝ :=
    cG4.coeff l * ∏ i : Fin 4, (T ℝ (l i : ℤ)).eval (xs (sl i) / bohrRawRadius lam)
  let phiK (ps : Fin 4 → ℕ) (xs : Fin 5 → ℝ) : ℝ :=
    cK4.coeff ps * ∏ j : Fin 4, ∑ q ∈ Finset.range (ps j + 1),
      chebToQHCoeff hl (ps j) q * Real.exp (-θ * (q : ℝ)) * orthoQHermite lam q (xs (slotK j))
  let term (triple : (Fin 4 → ℕ) × (Fin 4 → ℕ) × (Fin 4 → ℕ)) (xs : Fin 5 → ℝ) : ℝ :=
    phiG triple.1 slotM xs * phiG triple.2.1 slotN xs * phiK triple.2.2 xs *
      (orthoBasis4 lam m.val (fun i => xs (slotM i)) * orthoBasis4 lam n.val (fun j => xs (slotN j)))
  let M_mn : ℝ := (qHermiteConst lam) ^ 8 * (∏ i : Fin 4, ((m.val i : ℝ) + 1)) * (∏ j : Fin 4, ((n.val j : ℝ) + 1))
  have hMmn_nn : 0 ≤ M_mn := by dsimp only [M_mn]; positivity
  have hsumG0 : Summable (fun l : Fin 4 → ℕ => |cG4.coeff l|) :=
    cG4.summable_weighted.of_nonneg_of_le (fun _ => abs_nonneg _) fun l => le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ hR.le)
  have hsumK2 : Summable (fun ps : Fin 4 → ℕ => |cK4.coeff ps| * ∏ j : Fin 4, ((ps j : ℝ) + 1) ^ 2) :=
    chebRep_summable_poly hl cK4 2
  have hterm_meas : ∀ triple, AEStronglyMeasurable (term triple) μ5 := fun ⟨l, l', ps⟩ => by
    have h1 : Continuous (fun xs : Fin 5 → ℝ => phiG l slotM xs) :=
      continuous_const.mul (continuous_finset_prod _ fun i _ =>
        ((T ℝ (l i : ℤ)).continuous).comp ((continuous_apply (slotM i)).div_const _))
    have h2 : Continuous (fun xs : Fin 5 → ℝ => phiG l' slotN xs) :=
      continuous_const.mul (continuous_finset_prod _ fun j _ =>
        ((T ℝ (l' j : ℤ)).continuous).comp ((continuous_apply (slotN j)).div_const _))
    have h3 : Continuous (fun xs : Fin 5 → ℝ => phiK ps xs) :=
      continuous_const.mul (continuous_finset_prod _ fun j _ =>
        continuous_finset_sum _ fun q _ =>
          continuous_const.mul ((orthoQHermite_continuous lam q).comp (continuous_apply (slotK j))))
    have h4 : Continuous (fun xs : Fin 5 → ℝ => orthoBasis4 lam m.val (fun i => xs (slotM i))) :=
      continuous_finset_prod _ fun i _ => (orthoQHermite_continuous lam (m.val i)).comp (continuous_apply (slotM i))
    have h5 : Continuous (fun xs : Fin 5 → ℝ => orthoBasis4 lam n.val (fun j => xs (slotN j))) :=
      continuous_finset_prod _ fun j _ => (orthoQHermite_continuous lam (n.val j)).comp (continuous_apply (slotN j))
    exact (((h1.mul h2).mul h3).mul (h4.mul h5)).aestronglyMeasurable
  let B3 (triple : (Fin 4 → ℕ) × (Fin 4 → ℕ) × (Fin 4 → ℕ)) : ℝ :=
    ((qHermiteConst lam) ^ 4 * M_mn) * (|cG4.coeff triple.1| * (|cG4.coeff triple.2.1| *
      (|cK4.coeff triple.2.2| * ∏ j : Fin 4, ((triple.2.2 j : ℝ) + 1) ^ 2)))
  have hB3_sum : Summable B3 :=
    (hsumG0.mul_of_nonneg (hsumG0.mul_of_nonneg hsumK2 (fun _ => abs_nonneg _) (fun _ => by positivity))
      (fun _ => abs_nonneg _) (fun _ => by positivity)).mul_left _
  have hphiG_le : ∀ (l : Fin 4 → ℕ) (sl : Fin 4 → Fin 5) (xs : Fin 5 → ℝ),
      (∀ k, xs k ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) → |phiG l sl xs| ≤ |cG4.coeff l| := fun l sl xs hxs => by
    dsimp only [phiG]; rw [abs_mul, Finset.abs_prod]
    exact mul_le_of_le_one_right (abs_nonneg _) (Finset.prod_le_one (fun _ _ => abs_nonneg _) fun i _ =>
      abs_eval_T_real_le_one _ (by rw [abs_div, abs_of_pos ha, div_le_one ha, abs_le]; exact hxs (sl i)))
  have hphiK_le : ∀ (ps : Fin 4 → ℕ) (xs : Fin 5 → ℝ),
      (∀ k, xs k ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) →
      |phiK ps xs| ≤ (qHermiteConst lam) ^ 4 * (|cK4.coeff ps| * ∏ j : Fin 4, ((ps j : ℝ) + 1) ^ 2) := fun ps xs hxs => by
    dsimp only [phiK]; rw [abs_mul, Finset.abs_prod]
    have hprod : (∏ j : Fin 4, |∑ q ∈ Finset.range (ps j + 1),
          chebToQHCoeff hl (ps j) q * Real.exp (-θ * (q : ℝ)) * orthoQHermite lam q (xs (slotK j))|) ≤
        (qHermiteConst lam) ^ 4 * ∏ j : Fin 4, ((ps j : ℝ) + 1) ^ 2 := by
      calc _ ≤ ∏ j : Fin 4, (qHermiteConst lam * ((ps j : ℝ) + 1) ^ 2) := by
            refine Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun j _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
            calc ∑ q ∈ Finset.range (ps j + 1), |chebToQHCoeff hl (ps j) q * Real.exp (-θ * (q : ℝ)) * orthoQHermite lam q (xs (slotK j))|
                ≤ ∑ _q ∈ Finset.range (ps j + 1), (qHermiteConst lam * ((ps j : ℝ) + 1)) := by
                  refine Finset.sum_le_sum fun q hq => ?_
                  have hqle : ((q : ℝ) + 1) ≤ (ps j : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right (Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)) 1
                  have hexp : Real.exp (-θ * (q : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) q])
                  rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
                  calc _ ≤ 1 * 1 * (qHermiteConst lam * ((q : ℝ) + 1)) :=
                        mul_le_mul (mul_le_mul (chebToQHCoeff_abs_le_one hl (ps j) q) hexp (Real.exp_pos _).le zero_le_one)
                          (orthoQHermite_abs_le hl q (hxs (slotK j))) (abs_nonneg _) (by norm_num)
                    _ ≤ qHermiteConst lam * ((ps j : ℝ) + 1) := by rw [one_mul, one_mul]; gcongr
              _ = ((ps j + 1 : ℕ) : ℝ) * (qHermiteConst lam * ((ps j : ℝ) + 1)) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
              _ = qHermiteConst lam * ((ps j : ℝ) + 1) ^ 2 := by push_cast; ring
        _ = (qHermiteConst lam) ^ 4 * ∏ j : Fin 4, ((ps j : ℝ) + 1) ^ 2 := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
    exact (mul_le_mul_of_nonneg_left hprod (abs_nonneg _)).trans_eq (by ring)
  have hterm_bd : ∀ triple, ∀ᵐ xs : Fin 5 → ℝ ∂μ5, ‖term triple xs‖ ≤ B3 triple := fun ⟨l, l', ps⟩ =>
    hI_ae.mono fun xs hxs => by
      dsimp only [term, B3]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul (orthoBasis4 lam m.val _)]
      have h1 := hphiG_le l slotM xs hxs
      have h2 := hphiG_le l' slotN xs hxs
      have h3 := hphiK_le ps xs hxs
      have h4 : |orthoBasis4 lam m.val (fun i => xs (slotM i))| ≤ (qHermiteConst lam) ^ 4 * ∏ i : Fin 4, ((m.val i : ℝ) + 1) := by
        unfold orthoBasis4; rw [Finset.abs_prod]
        calc _ ≤ ∏ i : Fin 4, (qHermiteConst lam * ((m.val i : ℝ) + 1)) :=
              Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun i _ => orthoQHermite_abs_le hl (m.val i) (hxs (slotM i))
          _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
      have h5 : |orthoBasis4 lam n.val (fun j => xs (slotN j))| ≤ (qHermiteConst lam) ^ 4 * ∏ j : Fin 4, ((n.val j : ℝ) + 1) := by
        unfold orthoBasis4; rw [Finset.abs_prod]
        calc _ ≤ ∏ j : Fin 4, (qHermiteConst lam * ((n.val j : ℝ) + 1)) :=
              Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun j _ => orthoQHermite_abs_le hl (n.val j) (hxs (slotN j))
          _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
      have h45 : |orthoBasis4 lam m.val (fun i => xs (slotM i))| * |orthoBasis4 lam n.val (fun j => xs (slotN j))| ≤ M_mn :=
        (mul_le_mul h4 h5 (abs_nonneg _) (by positivity)).trans_eq (by dsimp only [M_mn]; ring)
      exact (mul_le_mul (mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) (abs_nonneg _)) h3 (abs_nonneg _) (by positivity))
        h45 (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by positivity)).trans_eq (by ring)
  have hterm_int : ∀ triple, Integrable (term triple) μ5 := fun triple =>
    Integrable.of_bound (hterm_meas triple) (B3 triple) (hterm_bd triple)
  have hae_eq : (fun xs : Fin 5 → ℝ =>
        fullDressedBasis4 lam m.val (xs 0) (xs 1) (xs 2) (xs 3) *
        fullDressedBasis4 lam n.val (xs (slotN 0)) (xs (slotN 1)) (xs (slotN 2)) (xs (slotN 3)) *
        nativeK4Theta hl θ (fun j => xs (slotK j))) =ᵐ[μ5]
      fun xs => ∑' triple, term triple xs :=
    hI_ae.mono fun xs hxs => by
      have hG1 := cG4.eq_eval (fun i => xs (slotM i)) (fun i => hxs (slotM i))
      have hG2 := cG4.eq_eval (fun j => xs (slotN j)) (fun j => hxs (slotN j))
      have hK := markovKernelPow_eq_tsum_cheb hl cK4 hθ (fun j => hxs (slotK j))
      have hvecM : ![xs 0, xs 1, xs 2, xs 3] = fun i => xs (slotM i) := by funext i; fin_cases i <;> rfl
      have hvecN : ![xs (slotN 0), xs (slotN 1), xs (slotN 2), xs (slotN 3)] = fun j => xs (slotN j) := by funext j; fin_cases j <;> rfl
      have hs1 : Summable (fun l => ‖phiG l slotM xs‖) :=
        hsumG0.of_nonneg_of_le (fun _ => norm_nonneg _) fun l => by rw [Real.norm_eq_abs]; exact hphiG_le l slotM xs hxs
      have hs2 : Summable (fun l' => ‖phiG l' slotN xs‖) :=
        hsumG0.of_nonneg_of_le (fun _ => norm_nonneg _) fun l' => by rw [Real.norm_eq_abs]; exact hphiG_le l' slotN xs hxs
      have hs3 : Summable (fun ps => ‖phiK ps xs‖) :=
        (hsumK2.mul_left ((qHermiteConst lam) ^ 4)).of_nonneg_of_le (fun _ => norm_nonneg _) fun ps => by
          rw [Real.norm_eq_abs]; exact hphiK_le ps xs hxs
      have hs23 : Summable (fun p : (Fin 4 → ℕ) × (Fin 4 → ℕ) => ‖phiG p.1 slotN xs * phiK p.2 xs‖) := by
        simpa [norm_mul] using hs2.mul_of_nonneg hs3 (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
      have hmul23 := (tsum_mul_tsum_of_summable_norm hs2 hs3).symm
      have hmul123 := (tsum_mul_tsum_of_summable_norm hs1 hs23).symm
      dsimp only
      unfold fullDressedBasis4 nativeK4Theta
      have hG1' : nativeGKernel lam (xs 0) (xs 1) * nativeGKernel lam (xs 1) (xs 2) *
          nativeGKernel lam (xs 2) (xs 3) * nativeGKernel lam (xs 3) (xs 0) =
          ∑' l, phiG l slotM xs := hG1
      have hG2' : nativeGKernel lam (xs (slotN 0)) (xs (slotN 1)) * nativeGKernel lam (xs (slotN 1)) (xs (slotN 2)) *
          nativeGKernel lam (xs (slotN 2)) (xs (slotN 3)) * nativeGKernel lam (xs (slotN 3)) (xs (slotN 0)) =
          ∑' l', phiG l' slotN xs := hG2
      rw [hvecM, hvecN, hG1', hG2', hK]
      change ((∑' l, phiG l slotM xs) * orthoBasis4 lam m.val (fun i => xs (slotM i))) *
        ((∑' l', phiG l' slotN xs) * orthoBasis4 lam n.val (fun j => xs (slotN j))) * (∑' ps, phiK ps xs) =
        ∑' triple, term triple xs
      calc _ = ((∑' l, phiG l slotM xs) * ((∑' l', phiG l' slotN xs) * (∑' ps, phiK ps xs))) *
              (orthoBasis4 lam m.val (fun i => xs (slotM i)) * orthoBasis4 lam n.val (fun j => xs (slotN j))) := by ring
        _ = (∑' triple : (Fin 4 → ℕ) × (Fin 4 → ℕ) × (Fin 4 → ℕ), phiG triple.1 slotM xs * (phiG triple.2.1 slotN xs * phiK triple.2.2 xs)) *
              (orthoBasis4 lam m.val (fun i => xs (slotM i)) * orthoBasis4 lam n.val (fun j => xs (slotN j))) := by
            rw [← hmul23, ← hmul123]
        _ = ∑' triple, term triple xs := by
            rw [← tsum_mul_right]; refine tsum_congr fun _ => by dsimp only [term]; ring
  rw [integral_congr_ae hae_eq, MeasureTheory.integral_tsum hterm_meas (by
    refine ne_of_lt (lt_of_le_of_lt (ENNReal.tsum_le_tsum (g := fun t => ENNReal.ofReal (B3 t)) fun t => ?_) ?_)
    · rw [← ofReal_integral_norm_eq_lintegral_enorm (hterm_int t)]
      exact ENNReal.ofReal_le_ofReal (by
        calc ∫ xs, ‖term t xs‖ ∂μ5 ≤ ∫ _xs, B3 t ∂μ5 := integral_mono_ae (hterm_int t).norm (integrable_const _) (hterm_bd t)
          _ = B3 t := by simp [MeasureTheory.integral_const, probReal_univ])
    · rw [← ENNReal.ofReal_tsum_of_nonneg (fun t => by dsimp only [B3]; positivity) hB3_sum]
      exact ENNReal.ofReal_lt_top)]
  refine tsum_congr fun ⟨l, l', ps⟩ => ?_
  -- Expand `term (l, l', ps) xs` into the finite `(r, r', qs)` box sum and integrate factor-by-factor over `Fin 5 → ℝ`:
  let fac5 (r r' qs : Fin 4 → ℕ) (k : Fin 5) (x : ℝ) : ℝ :=
    if hk : k.val < 4 then
      let i : Fin 4 := ⟨k.val, hk⟩
      if i = aOutSlot isA2 then
        Real.exp (-θ * (aQMode isA2 qs i : ℝ)) * orthoQHermite lam (r i) x * orthoQHermite lam (m.val i) x *
          orthoQHermite lam (aQMode isA2 qs i) x
      else
        Real.exp (-θ * (aQMode isA2 qs i : ℝ)) * orthoQHermite lam (r i) x * orthoQHermite lam (r' i) x *
          orthoQHermite lam (m.val i) x * orthoQHermite lam (n.val i) x * orthoQHermite lam (aQMode isA2 qs i) x
    else
      Real.exp (-θ * (qs 3 : ℝ)) * orthoQHermite lam (r' (aOutSlot isA2)) x *
        orthoQHermite lam (n.val (aOutSlot isA2)) x * orthoQHermite lam (qs 3) x
  have hbox_ae : term (l, l', ps) =ᵐ[μ5] fun xs =>
      cG4.coeff l * cG4.coeff l' * cK4.coeff ps *
        ∑ r ∈ box l, ∑ r' ∈ box l', ∑ qs ∈ box ps,
          ((∏ i : Fin 4, chebToQHCoeff hl (l i) (r i)) * (∏ j : Fin 4, chebToQHCoeff hl (l' j) (r' j)) *
           (∏ k : Fin 4, chebToQHCoeff hl (ps k) (qs k))) * ∏ k : Fin 5, fac5 r r' qs k (xs k) :=
    hI_ae.mono fun xs hxs => by
      dsimp only [term, phiG, phiK]
      have hTM : (∏ i : Fin 4, (T ℝ (l i : ℤ)).eval (xs (slotM i) / bohrRawRadius lam)) =
          ∑ r ∈ box l, (∏ i : Fin 4, chebToQHCoeff hl (l i) (r i)) * ∏ i : Fin 4, orthoQHermite lam (r i) (xs (slotM i)) := by
        simp_rw [fun i => chebT_eq_sum_orthoQHermite hl (l i) (hxs (slotM i)), Finset.prod_univ_sum]
        dsimp only [box]; exact Finset.sum_congr rfl fun r _ => Finset.prod_mul_distrib
      have hTN : (∏ j : Fin 4, (T ℝ (l' j : ℤ)).eval (xs (slotN j) / bohrRawRadius lam)) =
          ∑ r' ∈ box l', (∏ j : Fin 4, chebToQHCoeff hl (l' j) (r' j)) * ∏ j : Fin 4, orthoQHermite lam (r' j) (xs (slotN j)) := by
        simp_rw [fun j => chebT_eq_sum_orthoQHermite hl (l' j) (hxs (slotN j)), Finset.prod_univ_sum]
        dsimp only [box]; exact Finset.sum_congr rfl fun r' _ => Finset.prod_mul_distrib
      have hTK : (∏ j : Fin 4, ∑ q ∈ Finset.range (ps j + 1),
            chebToQHCoeff hl (ps j) q * Real.exp (-θ * (q : ℝ)) * orthoQHermite lam q (xs (slotK j))) =
          ∑ qs ∈ box ps, (∏ k : Fin 4, chebToQHCoeff hl (ps k) (qs k)) *
            ∏ k : Fin 4, (Real.exp (-θ * (qs k : ℝ)) * orthoQHermite lam (qs k) (xs (slotK k))) := by
        rw [Finset.prod_univ_sum]; dsimp only [box]
        refine Finset.sum_congr rfl fun qs _ => ?_
        rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun k _ => by ring
      rw [hTM, hTN, hTK]
      have hexp3 : ∀ (c1 c2 c3 o : ℝ) (f1 f2 f3 : (Fin 4 → ℕ) → ℝ),
          (c1 * ∑ r ∈ box l, f1 r) * (c2 * ∑ r' ∈ box l', f2 r') * (c3 * ∑ qs ∈ box ps, f3 qs) * o =
          c1 * c2 * c3 * ∑ r ∈ box l, ∑ r' ∈ box l', ∑ qs ∈ box ps, f1 r * f2 r' * f3 qs * o := by
        intro c1 c2 c3 o f1 f2 f3
        calc _ = (c1 * c2 * c3) * ((∑ r ∈ box l, f1 r) * ((∑ r' ∈ box l', f2 r') * ((∑ qs ∈ box ps, f3 qs) * o))) := by ring
          _ = _ := by
              congr 1; rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun r _ => ?_
              rw [← mul_assoc, Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun r' _ => ?_
              rw [Finset.sum_mul, Finset.mul_sum]
              exact Finset.sum_congr rfl fun qs _ => by ring
      rw [hexp3]; congr 1
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun r' _ => Finset.sum_congr rfl fun qs _ => ?_
      unfold orthoBasis4
      have hmk0 : (⟨0, by decide⟩ : Fin 4) = 0 := rfl
      have hmk1 : (⟨1, by decide⟩ : Fin 4) = 1 := rfl
      have hmk2 : (⟨2, by decide⟩ : Fin 4) = 2 := rfl
      have hmk3 : (⟨3, by decide⟩ : Fin 4) = 3 := rfl
      cases isA2 <;>
        · simp only [Fin.prod_univ_four, Fin.prod_univ_five, fac5, aQMode, slotM, slotN, slotK, aSlotN, aKapSlot, aOutSlot,
            Fin.castSucc_zero, Fin.castSucc_one, Fin.val_zero, Fin.val_one, Fin.val_two,
            show (3 : Fin 5).val = 3 from rfl, show (4 : Fin 5).val = 4 from rfl,
            show (2 : Fin 4).castSucc = (2 : Fin 5) from rfl, show (3 : Fin 4).castSucc = (3 : Fin 5) from rfl,
            show (0 : ℕ) < 4 by decide, show (1 : ℕ) < 4 by decide, show (2 : ℕ) < 4 by decide,
            show (3 : ℕ) < 4 by decide, show ¬((4 : ℕ) < 4) by decide, ↓reduceDIte,
            Bool.false_eq_true, ↓reduceIte, Fin.reduceEq, hmk0, hmk1, hmk2, hmk3,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
            Matrix.head_cons, Matrix.tail_cons, Nat.cast_zero, mul_zero, Real.exp_zero, orthoQHermite_zero]
          norm_num; ring
  rw [integral_congr_ae hbox_ae, integral_const_mul]
  congr 1
  have hfac_cont : ∀ r r' qs (k : Fin 5), Continuous (fac5 r r' qs k) := fun r r' qs k => by
    by_cases hk : k.val < 4
    · by_cases hi : (⟨k.val, hk⟩ : Fin 4) = aOutSlot isA2
      · simp only [fac5, hk, hi, ↓reduceDIte, ↓reduceIte]
        exact ((continuous_const.mul (orthoQHermite_continuous lam _)).mul (orthoQHermite_continuous lam _)).mul (orthoQHermite_continuous lam _)
      · simp only [fac5, hk, hi, ↓reduceDIte, ↓reduceIte]
        exact ((((continuous_const.mul (orthoQHermite_continuous lam _)).mul (orthoQHermite_continuous lam _)).mul
          (orthoQHermite_continuous lam _)).mul (orthoQHermite_continuous lam _)).mul (orthoQHermite_continuous lam _)
    · simp only [fac5, hk, ↓reduceDIte]
      exact ((continuous_const.mul (orthoQHermite_continuous lam _)).mul (orthoQHermite_continuous lam _)).mul (orthoQHermite_continuous lam _)
  have hint_prod : ∀ r r' qs, Integrable (fun xs : Fin 5 → ℝ => ∏ k : Fin 5, fac5 r r' qs k (xs k)) μ5 := fun r r' qs => by
    have hcont : Continuous (fun xs : Fin 5 → ℝ => ∏ k : Fin 5, fac5 r r' qs k (xs k)) :=
      continuous_finset_prod _ fun k _ => (hfac_cont r r' qs k).comp (continuous_apply k)
    have hcomp : IsCompact (Set.pi Set.univ fun _ : Fin 5 => Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) :=
      isCompact_univ_pi fun _ => isCompact_Icc
    obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn hcont.continuousOn
    exact Integrable.of_bound hcont.aestronglyMeasurable C (hI_ae.mono fun xs hxs => hC xs fun k _ => hxs k)
  rw [integral_finset_sum _ fun r _ => integrable_finset_sum _ fun r' _ => integrable_finset_sum _ fun qs _ =>
    (hint_prod r r' qs).const_mul _]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [integral_finset_sum _ fun r' _ => integrable_finset_sum _ fun qs _ => (hint_prod r r' qs).const_mul _]
  refine Finset.sum_congr rfl fun r' _ => ?_
  rw [integral_finset_sum _ fun qs _ => (hint_prod r r' qs).const_mul _]
  refine Finset.sum_congr rfl fun qs _ => ?_
  rw [integral_const_mul, MeasureTheory.integral_fintype_prod_eq_prod (f := fac5 r r' qs)]
  congr 1
  -- Evaluate each 1D integral `∫ x, fac5 r r' qs k x ∂μ` into `native1DCoeff` and `nativePairKernel`!
  have h1d_single : ∀ (a b c : ℕ),
      (∫ x, Real.exp (-θ * (c : ℝ)) * orthoQHermite lam a x * orthoQHermite lam b x * orthoQHermite lam c x ∂μ) =
        native1DCoeff hl θ a b c := fun a b c => by
    unfold native1DCoeff tripleQH
    have : (fun x => Real.exp (-θ * (c : ℝ)) * orthoQHermite lam a x * orthoQHermite lam b x * orthoQHermite lam c x) =
        fun x => Real.exp (-θ * (c : ℝ)) * (orthoQHermite lam a x * orthoQHermite lam b x * orthoQHermite lam c x) := by
      funext x; ring
    rw [this, integral_const_mul]
  have h1d_pair : ∀ (a b c d e : ℕ),
      (∫ x, Real.exp (-θ * (e : ℝ)) * orthoQHermite lam a x * orthoQHermite lam b x *
          orthoQHermite lam c x * orthoQHermite lam d x * orthoQHermite lam e x ∂μ) =
        ∑ p ∈ Finset.range (a + b + 1), tripleQH hl a b p * nativePairKernel hl θ p e c d := fun a b c d e => by
    have hae : (fun x => Real.exp (-θ * (e : ℝ)) * orthoQHermite lam a x * orthoQHermite lam b x *
          orthoQHermite lam c x * orthoQHermite lam d x * orthoQHermite lam e x) =ᵐ[μ]
        fun x => ∑ p ∈ Finset.range (a + b + 1), (tripleQH hl a b p * Real.exp (-θ * (e : ℝ))) *
          (orthoQHermite lam p x * orthoQHermite lam e x * orthoQHermite lam c x * orthoQHermite lam d x) :=
      (qLaw_ae_mem_Icc hl).mono fun x hx => by
        have hm := orthoQHermite_mul_eq_sum hl a b hx
        calc _ = (orthoQHermite lam a x * orthoQHermite lam b x) *
                (Real.exp (-θ * (e : ℝ)) * orthoQHermite lam c x * orthoQHermite lam d x * orthoQHermite lam e x) := by ring
          _ = (∑ p ∈ Finset.range (a + b + 1), tripleQH hl a b p * orthoQHermite lam p x) * _ := by rw [hm]
          _ = _ := by rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun p _ => by ring
    rw [integral_congr_ae hae, integral_finset_sum _ fun p _ => by
      have hc : Continuous (fun x => orthoQHermite lam p x * orthoQHermite lam e x * orthoQHermite lam c x * orthoQHermite lam d x) :=
        (((orthoQHermite_continuous lam p).mul (orthoQHermite_continuous lam e)).mul
          (orthoQHermite_continuous lam c)).mul (orthoQHermite_continuous lam d)
      obtain ⟨C, hC⟩ := (isCompact_Icc (a := -bohrRawRadius lam) (b := bohrRawRadius lam)).exists_bound_of_continuousOn hc.continuousOn
      exact (Integrable.of_bound hc.aestronglyMeasurable C ((qLaw_ae_mem_Icc hl).mono fun x hx => hC x hx)).const_mul _]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [integral_const_mul, ← quadQH_eq_integral hl p e c d]; unfold nativePairKernel; ring
  have hmk0 : (⟨0, by decide⟩ : Fin 4) = 0 := rfl
  have hmk1 : (⟨1, by decide⟩ : Fin 4) = 1 := rfl
  have hmk2 : (⟨2, by decide⟩ : Fin 4) = 2 := rfl
  have hmk3 : (⟨3, by decide⟩ : Fin 4) = 3 := rfl
  cases isA2 <;>
    · simp only [Fin.prod_univ_five, Fin.prod_univ_four, fac5, nativeAFactor, aOutSlot, Fin.val_zero, Fin.val_one, Fin.val_two,
        show (3 : Fin 5).val = 3 from rfl, show (4 : Fin 5).val = 4 from rfl,
        show (0 : ℕ) < 4 by decide, show (1 : ℕ) < 4 by decide, show (2 : ℕ) < 4 by decide,
        show (3 : ℕ) < 4 by decide, show ¬((4 : ℕ) < 4) by decide, ↓reduceDIte,
        Bool.false_eq_true, ↓reduceIte, Fin.reduceEq, hmk0, hmk1, hmk2, hmk3]
      simp only [h1d_single, h1d_pair]; ring

private theorem fiveVar_prod4_factor (a b c d : Fin 4 → ℝ) (X Y : ℝ) :
    (a 0 * b 0 * c 0 * d 0 * X) * (a 1 * b 1 * c 1 * d 1 * X) *
    (a 2 * b 2 * c 2 * d 2 * X) * (a 3 * b 3 * c 3 * d 3 * X) * Y =
    (a 0 * a 1 * a 2 * a 3) * (b 0 * b 1 * b 2 * b 3) *
    (c 0 * c 1 * c 2 * c 3) * (d 0 * d 1 * d 2 * d 3) * (X ^ 4 * Y) := by
  ring

private theorem fiveVar_hM4_prod_le (isA2 : Bool) (s : ℕ) (l l' qs ps : Fin 4 → ℕ)
    (M_c θ : ℝ) (hMc : 0 ≤ M_c) (hθ : 0 < θ) (hqle : ∀ k : Fin 4, ((qs k : ℝ) + 1) ≤ (ps k : ℝ) + 1) :
    let M4 (i : Fin 4) : ℝ := M_c * ((l i : ℝ) + 1) ^ (s + 6) * ((l' i : ℝ) + 1) ^ (s + 5) *
      (if i = aOutSlot isA2 then ((qs 1 : ℝ) + 1) ^ (s + 1) * ((qs 3 : ℝ) + 1) else ((aQMode isA2 qs i : ℝ) + 1) ^ (s + 2)) *
      θ ^ (-(s + 4 : ℤ))
    (∏ i : Fin 4, M4 i) ≤ M_c ^ 4 * θ ^ (-(4 * s + 16 : ℤ)) *
      (∏ i : Fin 4, ((l i : ℝ) + 1) ^ (s + 6)) * (∏ j : Fin 4, ((l' j : ℝ) + 1) ^ (s + 5)) *
      (∏ k : Fin 4, ((ps k : ℝ) + 1) ^ (s + 3)) := by
  intro M4
  let qM (i : Fin 4) : ℝ :=
    if i = aOutSlot isA2 then ((qs 1 : ℝ) + 1) ^ (s + 1) * ((qs 3 : ℝ) + 1) else ((aQMode isA2 qs i : ℝ) + 1) ^ (s + 2)
  have hfact : (∏ i : Fin 4, M4 i) =
      M_c ^ 4 * θ ^ (-(4 * s + 16 : ℤ)) *
        (∏ i : Fin 4, ((l i : ℝ) + 1) ^ (s + 6)) * (∏ j : Fin 4, ((l' j : ℝ) + 1) ^ (s + 5)) *
        (∏ k : Fin 4, qM k) := by
    have hz : (θ ^ (-(s + 4 : ℤ))) ^ 4 = θ ^ (-(4 * s + 16 : ℤ)) := by
      rw [← zpow_natCast (θ ^ (-(s + 4 : ℤ))) 4, ← _root_.zpow_mul]; congr 1; omega
    simp only [Fin.prod_univ_four, M4, qM]
    rw [← hz]
    generalize ((l 0 : ℝ) + 1) ^ (s + 6) = L0; generalize ((l 1 : ℝ) + 1) ^ (s + 6) = L1
    generalize ((l 2 : ℝ) + 1) ^ (s + 6) = L2; generalize ((l 3 : ℝ) + 1) ^ (s + 6) = L3
    generalize ((l' 0 : ℝ) + 1) ^ (s + 5) = R0; generalize ((l' 1 : ℝ) + 1) ^ (s + 5) = R1
    generalize ((l' 2 : ℝ) + 1) ^ (s + 5) = R2; generalize ((l' 3 : ℝ) + 1) ^ (s + 5) = R3
    generalize θ ^ (-(s + 4 : ℤ)) = T1
    ring
  rw [hfact]
  have hp1 : ∀ k : Fin 4, (1 : ℝ) ≤ (ps k : ℝ) + 1 := fun k => le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hq0_nn : (0 : ℝ) ≤ (qs 0 : ℝ) + 1 := add_nonneg (Nat.cast_nonneg _) zero_le_one
  have hq1_nn : (0 : ℝ) ≤ (qs 1 : ℝ) + 1 := add_nonneg (Nat.cast_nonneg _) zero_le_one
  have hq2_nn : (0 : ℝ) ≤ (qs 2 : ℝ) + 1 := add_nonneg (Nat.cast_nonneg _) zero_le_one
  have hq3_nn : (0 : ℝ) ≤ (qs 3 : ℝ) + 1 := add_nonneg (Nat.cast_nonneg _) zero_le_one
  have hq0 := (pow_le_pow_left₀ hq0_nn (hqle 0) (s + 2)).trans (pow_le_pow_right₀ (hp1 0) (by omega : s + 2 ≤ s + 3))
  have hq1 := (pow_le_pow_left₀ hq1_nn (hqle 1) (s + 1)).trans (pow_le_pow_right₀ (hp1 1) (by omega : s + 1 ≤ s + 3))
  have hq2 := (pow_le_pow_left₀ hq2_nn (hqle 2) (s + 2)).trans (pow_le_pow_right₀ (hp1 2) (by omega : s + 2 ≤ s + 3))
  have hq3 := (hqle 3).trans (le_self_pow₀ (hp1 3) (by omega : s + 3 ≠ 0))
  have hqM_le : (∏ k : Fin 4, qM k) ≤ ∏ k : Fin 4, ((ps k : ℝ) + 1) ^ (s + 3) := by
    have hmul4 : ∀ a0 a1 a2 a3 b0 b1 b2 b3 : ℝ, 0 ≤ a0 → 0 ≤ a1 → 0 ≤ a2 → 0 ≤ a3 →
        a0 ≤ b0 → a1 ≤ b1 → a2 ≤ b2 → a3 ≤ b3 → a0 * a1 * a2 * a3 ≤ b0 * b1 * b2 * b3 := by
      intro a0 a1 a2 a3 b0 b1 b2 b3 ha0 ha1 ha2 ha3 h0 h1 h2 h3
      exact mul_le_mul (mul_le_mul (mul_le_mul h0 h1 ha1 (ha0.trans h0)) h2 ha2 (mul_nonneg (ha0.trans h0) (ha1.trans h1)))
        h3 ha3 (mul_nonneg (mul_nonneg (ha0.trans h0) (ha1.trans h1)) (ha2.trans h2))
    rw [Fin.prod_univ_four, Fin.prod_univ_four]
    cases isA2 <;>
      · simp only [qM, aOutSlot, aQMode, Bool.false_eq_true, ↓reduceIte, Fin.reduceEq,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
          Matrix.head_cons, Matrix.tail_cons, Nat.cast_zero, zero_add, one_pow, one_mul, mul_one]
        have hre : ∀ x0 x1 x2 x3 : ℝ, x0 * (x1 * x3) * x2 = x0 * x1 * x2 * x3 := fun _ _ _ _ => by ring
        rw [hre]
        exact hmul4 _ _ _ _ _ _ _ _ (pow_nonneg hq0_nn _) (pow_nonneg hq1_nn _) (pow_nonneg hq2_nn _) hq3_nn hq0 hq1 hq2 hq3
  have hpref_nn : 0 ≤ M_c ^ 4 * θ ^ (-(4 * s + 16 : ℤ)) *
      (∏ i : Fin 4, ((l i : ℝ) + 1) ^ (s + 6)) * (∏ j : Fin 4, ((l' j : ℝ) + 1) ^ (s + 5)) :=
    mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hMc 4) (zpow_nonneg hθ.le _))
      (Finset.prod_nonneg fun i _ => pow_nonneg (add_nonneg (Nat.cast_nonneg _) zero_le_one) _))
      (Finset.prod_nonneg fun j _ => pow_nonneg (add_nonneg (Nat.cast_nonneg _) zero_le_one) _)
  exact mul_le_mul_of_nonneg_left hqM_le hpref_nn

private theorem fiveVar_hsum4_le (isA2 : Bool) (s : ℕ) (l l' qs ps : Fin 4 → ℕ)
    (D_c M_c θ tail : ℝ) (hDc : 0 ≤ D_c) (hMc : 0 ≤ M_c) (hθ : 0 < θ) (htail : 0 ≤ tail)
    (hqle : ∀ k : Fin 4, ((qs k : ℝ) + 1) ≤ (ps k : ℝ) + 1) :
    let M4 (i : Fin 4) : ℝ := M_c * ((l i : ℝ) + 1) ^ (s + 6) * ((l' i : ℝ) + 1) ^ (s + 5) *
      (if i = aOutSlot isA2 then ((qs 1 : ℝ) + 1) ^ (s + 1) * ((qs 3 : ℝ) + 1) else ((aQMode isA2 qs i : ℝ) + 1) ^ (s + 2)) *
      θ ^ (-(s + 4 : ℤ))
    let D4 (i : Fin 4) : ℝ := D_c * ((l i : ℝ) + 1) ^ (s + 6) * ((l' i : ℝ) + 1) ^ (s + 5) *
      (if i = aOutSlot isA2 then ((qs 1 : ℝ) + 1) ^ (s + 3) * ((qs 3 : ℝ) + 1) ^ 3 else ((aQMode isA2 qs i : ℝ) + 1) ^ 3) *
      θ ^ (-(s + 6 : ℤ)) * tail
    D4 0 * M4 1 * M4 2 * M4 3 + M4 0 * D4 1 * M4 2 * M4 3 +
    M4 0 * M4 1 * D4 2 * M4 3 + M4 0 * M4 1 * M4 2 * D4 3 ≤
    (4 * D_c * M_c ^ 3) * θ ^ (-(4 * s + 18 : ℤ)) * tail *
      (∏ i : Fin 4, ((l i : ℝ) + 1) ^ (s + 6)) * (∏ j : Fin 4, ((l' j : ℝ) + 1) ^ (s + 5)) *
      (∏ j : Fin 4, ((ps j : ℝ) + 1) ^ (s + 3)) := by
  intro M4 D4
  let qM (i : Fin 4) : ℝ :=
    if i = aOutSlot isA2 then ((qs 1 : ℝ) + 1) ^ (s + 1) * ((qs 3 : ℝ) + 1) else ((aQMode isA2 qs i : ℝ) + 1) ^ (s + 2)
  let qD (i : Fin 4) : ℝ :=
    if i = aOutSlot isA2 then ((qs 1 : ℝ) + 1) ^ (s + 3) * ((qs 3 : ℝ) + 1) ^ 3 else ((aQMode isA2 qs i : ℝ) + 1) ^ 3
  have hz : θ ^ (-(s + 6 : ℤ)) * (θ ^ (-(s + 4 : ℤ))) ^ 3 = θ ^ (-(4 * s + 18 : ℤ)) := by
    rw [← zpow_natCast (θ ^ (-(s + 4 : ℤ))) 3, ← _root_.zpow_mul, ← zpow_add₀ hθ.ne']; congr 1; omega
  let P0 : ℝ := (D_c * M_c ^ 3) * θ ^ (-(4 * s + 18 : ℤ)) * tail *
    (∏ i : Fin 4, ((l i : ℝ) + 1) ^ (s + 6)) * (∏ j : Fin 4, ((l' j : ℝ) + 1) ^ (s + 5))
  have hP0_nn : 0 ≤ P0 :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hDc (pow_nonneg hMc 3)) (zpow_nonneg hθ.le _)) htail)
      (Finset.prod_nonneg fun i _ => pow_nonneg (add_nonneg (Nat.cast_nonneg _) zero_le_one) _))
      (Finset.prod_nonneg fun j _ => pow_nonneg (add_nonneg (Nat.cast_nonneg _) zero_le_one) _)
  have hsum_eq : D4 0 * M4 1 * M4 2 * M4 3 + M4 0 * D4 1 * M4 2 * M4 3 +
      M4 0 * M4 1 * D4 2 * M4 3 + M4 0 * M4 1 * M4 2 * D4 3 =
      P0 * (qD 0 * qM 1 * qM 2 * qM 3 + qM 0 * qD 1 * qM 2 * qM 3 +
            qM 0 * qM 1 * qD 2 * qM 3 + qM 0 * qM 1 * qM 2 * qD 3) := by
    dsimp only [P0, D4, M4, qM, qD]
    rw [Fin.prod_univ_four, Fin.prod_univ_four, ← hz]
    generalize ((l 0 : ℝ) + 1) ^ (s + 6) = L0; generalize ((l 1 : ℝ) + 1) ^ (s + 6) = L1
    generalize ((l 2 : ℝ) + 1) ^ (s + 6) = L2; generalize ((l 3 : ℝ) + 1) ^ (s + 6) = L3
    generalize ((l' 0 : ℝ) + 1) ^ (s + 5) = R0; generalize ((l' 1 : ℝ) + 1) ^ (s + 5) = R1
    generalize ((l' 2 : ℝ) + 1) ^ (s + 5) = R2; generalize ((l' 3 : ℝ) + 1) ^ (s + 5) = R3
    generalize θ ^ (-(s + 4 : ℤ)) = T1; generalize θ ^ (-(s + 6 : ℤ)) = T2
    ring
  have hp1 : ∀ k : Fin 4, (1 : ℝ) ≤ (ps k : ℝ) + 1 := fun k => le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hq0_nn : (0 : ℝ) ≤ (qs 0 : ℝ) + 1 := add_nonneg (Nat.cast_nonneg _) zero_le_one
  have hq1_nn : (0 : ℝ) ≤ (qs 1 : ℝ) + 1 := add_nonneg (Nat.cast_nonneg _) zero_le_one
  have hq2_nn : (0 : ℝ) ≤ (qs 2 : ℝ) + 1 := add_nonneg (Nat.cast_nonneg _) zero_le_one
  have hq3_nn : (0 : ℝ) ≤ (qs 3 : ℝ) + 1 := add_nonneg (Nat.cast_nonneg _) zero_le_one
  have hq0_s2 := (pow_le_pow_left₀ hq0_nn (hqle 0) (s + 2)).trans (pow_le_pow_right₀ (hp1 0) (by omega : s + 2 ≤ s + 3))
  have hq0_3 := (pow_le_pow_left₀ hq0_nn (hqle 0) 3).trans (pow_le_pow_right₀ (hp1 0) (by omega : 3 ≤ s + 3))
  have hq1_s1 := (pow_le_pow_left₀ hq1_nn (hqle 1) (s + 1)).trans (pow_le_pow_right₀ (hp1 1) (by omega : s + 1 ≤ s + 3))
  have hq1_s3 := pow_le_pow_left₀ hq1_nn (hqle 1) (s + 3)
  have hq2_s2 := (pow_le_pow_left₀ hq2_nn (hqle 2) (s + 2)).trans (pow_le_pow_right₀ (hp1 2) (by omega : s + 2 ≤ s + 3))
  have hq2_3 := (pow_le_pow_left₀ hq2_nn (hqle 2) 3).trans (pow_le_pow_right₀ (hp1 2) (by omega : 3 ≤ s + 3))
  have hq3_1 := (hqle 3).trans (le_self_pow₀ (hp1 3) (by omega : s + 3 ≠ 0))
  have hq3_3 := (pow_le_pow_left₀ hq3_nn (hqle 3) 3).trans (pow_le_pow_right₀ (hp1 3) (by omega : 3 ≤ s + 3))
  have hmul4 : ∀ a0 a1 a2 a3 b0 b1 b2 b3 : ℝ, 0 ≤ a0 → 0 ≤ a1 → 0 ≤ a2 → 0 ≤ a3 →
      a0 ≤ b0 → a1 ≤ b1 → a2 ≤ b2 → a3 ≤ b3 → a0 * a1 * a2 * a3 ≤ b0 * b1 * b2 * b3 := by
    intro a0 a1 a2 a3 b0 b1 b2 b3 ha0 ha1 ha2 ha3 h0 h1 h2 h3
    exact mul_le_mul (mul_le_mul (mul_le_mul h0 h1 ha1 (ha0.trans h0)) h2 ha2 (mul_nonneg (ha0.trans h0) (ha1.trans h1)))
      h3 ha3 (mul_nonneg (mul_nonneg (ha0.trans h0) (ha1.trans h1)) (ha2.trans h2))
  let Qp : ℝ := ∏ j : Fin 4, ((ps j : ℝ) + 1) ^ (s + 3)
  have hq_terms : qD 0 * qM 1 * qM 2 * qM 3 ≤ Qp ∧ qM 0 * qD 1 * qM 2 * qM 3 ≤ Qp ∧
      qM 0 * qM 1 * qD 2 * qM 3 ≤ Qp ∧ qM 0 * qM 1 * qM 2 * qD 3 ≤ Qp := by
    dsimp only [Qp]; rw [Fin.prod_univ_four]
    have hre : ∀ x0 x1 x2 x3 : ℝ, x0 * (x1 * x3) * x2 = x0 * x1 * x2 * x3 := fun _ _ _ _ => by ring
    cases isA2 <;>
      · simp only [qD, qM, aOutSlot, aQMode, Bool.false_eq_true, ↓reduceIte, Fin.reduceEq,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
          Matrix.head_cons, Matrix.tail_cons, Nat.cast_zero, zero_add, one_pow, one_mul, mul_one]
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [hre]
          first
            | exact hmul4 _ _ _ _ _ _ _ _ (pow_nonneg hq0_nn _) (pow_nonneg hq1_nn _) (pow_nonneg hq2_nn _) hq3_nn hq0_3 hq1_s1 hq2_s2 hq3_1
            | exact hmul4 _ _ _ _ _ _ _ _ (pow_nonneg hq0_nn _) (pow_nonneg hq1_nn _) (pow_nonneg hq2_nn _) hq3_nn hq0_s2 hq1_s1 hq2_s2 hq3_1
        · rw [hre]
          first
            | exact hmul4 _ _ _ _ _ _ _ _ (pow_nonneg hq0_nn _) (pow_nonneg hq1_nn _) (pow_nonneg hq2_nn _) (pow_nonneg hq3_nn _) hq0_s2 hq1_s3 hq2_s2 hq3_3
            | exact hmul4 _ _ _ _ _ _ _ _ (pow_nonneg hq0_nn _) (pow_nonneg hq1_nn _) (pow_nonneg hq2_nn _) hq3_nn hq0_3 hq1_s1 hq2_s2 hq3_1
        · rw [hre]
          first
            | exact hmul4 _ _ _ _ _ _ _ _ (pow_nonneg hq0_nn _) (pow_nonneg hq1_nn _) (pow_nonneg hq2_nn _) hq3_nn hq0_s2 hq1_s1 hq2_3 hq3_1
            | exact hmul4 _ _ _ _ _ _ _ _ (pow_nonneg hq0_nn _) (pow_nonneg hq1_nn _) (pow_nonneg hq2_nn _) (pow_nonneg hq3_nn _) hq0_s2 hq1_s3 hq2_s2 hq3_3
        · rw [hre]
          first
            | exact hmul4 _ _ _ _ _ _ _ _ (pow_nonneg hq0_nn _) (pow_nonneg hq1_nn _) (pow_nonneg hq2_nn _) hq3_nn hq0_s2 hq1_s1 hq2_s2 hq3_1
            | exact hmul4 _ _ _ _ _ _ _ _ (pow_nonneg hq0_nn _) (pow_nonneg hq1_nn _) (pow_nonneg hq2_nn _) hq3_nn hq0_s2 hq1_s1 hq2_3 hq3_1
  rw [hsum_eq]
  have h4Qp : qD 0 * qM 1 * qM 2 * qM 3 + qM 0 * qD 1 * qM 2 * qM 3 +
      qM 0 * qM 1 * qD 2 * qM 3 + qM 0 * qM 1 * qM 2 * qD 3 ≤ 4 * Qp := by
    linarith [hq_terms.1, hq_terms.2.1, hq_terms.2.2.1, hq_terms.2.2.2]
  exact (mul_le_mul_of_nonneg_left h4Qp hP0_nn).trans_eq (by dsimp only [P0, Qp]; ring)

private theorem fiveVar_h1d_schur {lam : ℝ} (hl : 0 < lam) (s : ℕ) (isA2 : Bool) :
    ∃ M_c D_c : ℝ, 0 < M_c ∧ 0 < D_c ∧ ∀ {J₀ : ℕ} (hJ₀ : 0 < J₀) {τ b : ℝ},
      1 ≤ τ → 0 < b → τ * b ≤ 1 → ∀ (h : ℕ) (l l' ps r r' qs : Fin 4 → ℕ),
        let box (q : Fin 4 → ℕ) : Finset (Fin 4 → ℕ) := Fintype.piFinset fun i => Finset.range (q i + 1)
        r ∈ box l → r' ∈ box l' → qs ∈ box ps →
        ∀ i : Fin 4,
          let qi := aQMode isA2 qs i
          let bi_M : ℝ := M_c * ((l i : ℝ) + 1) ^ (s + 6) * ((l' i : ℝ) + 1) ^ (s + 5) *
            (if i = aOutSlot isA2 then ((qs 1 : ℝ) + 1) ^ (s + 1) * ((qs 3 : ℝ) + 1) else ((qi : ℝ) + 1) ^ (s + 2)) *
            (τ * b) ^ (-(s + 4 : ℤ))
          let bi_D : ℝ := D_c * ((l i : ℝ) + 1) ^ (s + 6) * ((l' i : ℝ) + 1) ^ (s + 5) *
            (if i = aOutSlot isA2 then ((qs 1 : ℝ) + 1) ^ (s + 3) * ((qs 3 : ℝ) + 1) ^ 3 else ((qi : ℝ) + 1) ^ 3) *
            (τ * b) ^ (-(s + 6 : ℤ)) * (coarseMeshDiam hl hJ₀ ^ 2 + τ⁻¹)
          ((∀ j : Fin (h + 1), ∑ q : Fin (h + 1), (((j.val : ℝ) + 1) ^ s / ((q.val : ℝ) + 1) ^ s) *
              ‖(pmAFactor hl hJ₀ τ b isA2 r r' qs i j.val q.val : ℂ)‖ ≤ bi_M) ∧
           (∀ q : Fin (h + 1), ∑ j : Fin (h + 1), (((j.val : ℝ) + 1) ^ s / ((q.val : ℝ) + 1) ^ s) *
              ‖(pmAFactor hl hJ₀ τ b isA2 r r' qs i j.val q.val : ℂ)‖ ≤ bi_M)) ∧
          ((∀ j : Fin (h + 1), ∑ q : Fin (h + 1), (((j.val : ℝ) + 1) ^ s / ((q.val : ℝ) + 1) ^ s) *
              ‖(nativeAFactor hl (τ * b) isA2 r r' qs i j.val q.val : ℂ)‖ ≤ bi_M) ∧
           (∀ q : Fin (h + 1), ∑ j : Fin (h + 1), (((j.val : ℝ) + 1) ^ s / ((q.val : ℝ) + 1) ^ s) *
              ‖(nativeAFactor hl (τ * b) isA2 r r' qs i j.val q.val : ℂ)‖ ≤ bi_M)) ∧
          ((∀ j : Fin (h + 1), ∑ q : Fin (h + 1), (((j.val : ℝ) + 1) ^ s / ((q.val : ℝ) + 1) ^ s) *
              ‖((pmAFactor hl hJ₀ τ b isA2 r r' qs i j.val q.val : ℂ) -
                (nativeAFactor hl (τ * b) isA2 r r' qs i j.val q.val : ℂ))‖ ≤ bi_D) ∧
           (∀ q : Fin (h + 1), ∑ j : Fin (h + 1), (((j.val : ℝ) + 1) ^ s / ((q.val : ℝ) + 1) ^ s) *
              ‖((pmAFactor hl hJ₀ τ b isA2 r r' qs i j.val q.val : ℂ) -
                (nativeAFactor hl (τ * b) isA2 r r' qs i j.val q.val : ℂ))‖ ≤ bi_D)) := by
  obtain ⟨C_d1, hCd1_pos, hpmPair_d1⟩ := pmPairKernel_dot1_weighted_schur hl s
  obtain ⟨C_p2, hCp2_pos, hpmPair_sub⟩ := pmPairKernel_dot1_sub_native_weighted_schur hl s
  obtain ⟨C_c1s, hCc1s_pos, hpmCell_s⟩ := pmCellCoeff_dot1_weighted_l1_le hl s
  obtain ⟨C_c10, hCc10_pos, hpmCell_0⟩ := pmCellCoeff_dot1_weighted_l1_le hl 0
  obtain ⟨C_2s, hC2s_pos, hpmCell_sub_s⟩ := pmCellCoeff_native_dot_sub_le hl s
  obtain ⟨C_20, hC20_pos, hpmCell_sub_0⟩ := pmCellCoeff_native_dot_sub_le hl 0
  have hBq : 0 < qHermiteConst lam := qHermiteConst_pos hl
  let M_pair : ℝ := (max C_d1 (4 * (qHermiteConst lam) ^ 2)) * qHermiteConst lam + 1
  let M_r1s : ℝ := max C_c1s (2 * qHermiteConst lam) + 1
  let M_r10 : ℝ := max C_c10 (2 * qHermiteConst lam) + 1
  let M_r1 : ℝ := M_r1s * M_r10
  let M_c : ℝ := max M_pair M_r1
  let D_pair : ℝ := C_p2 * qHermiteConst lam + 1
  let D_r1 : ℝ := C_2s * M_r10 + M_r1s * C_20 + 1
  let D_c : ℝ := max D_pair D_r1
  have hMc_pos : 0 < M_c := by dsimp only [M_c, M_pair]; positivity
  have hDc_pos : 0 < D_c := by dsimp only [D_c, D_pair]; positivity
  refine ⟨M_c, D_c, hMc_pos, hDc_pos, ?_⟩
  intro J₀ hJ₀ τ b hτ hb hθ1 h l l' ps r r' qs box hr hr' hqs i qi bi_M bi_D
  have hθpos : 0 < τ * b := mul_pos (by linarith) hb
  have hrl : ((r i : ℝ) + 1) ≤ (l i : ℝ) + 1 := by
    exact_mod_cast Nat.add_le_add_right (Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp hr i))) 1
  have hr'l : ((r' i : ℝ) + 1) ≤ (l' i : ℝ) + 1 := by
    exact_mod_cast Nat.add_le_add_right (Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp hr' i))) 1
  have hl1 : (1 : ℝ) ≤ (l i : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hl'1 : (1 : ℝ) ≤ (l' i : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hθinv : ∀ n : ℕ, (1 : ℝ) ≤ (τ * b) ^ (-(n : ℤ)) := fun n => by
    rw [_root_.zpow_neg, zpow_natCast, one_le_inv₀ (pow_pos hθpos _)]; exact pow_le_one₀ hθpos.le hθ1
  by_cases hi : i = aOutSlot isA2
  · have hqi_eq : qi = qs 1 := by dsimp only [qi, aQMode]; rw [hi]; cases isA2 <;> rfl
    have hq1_1 : (1 : ℝ) ≤ (qs 1 : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
    have hq3_1 : (1 : ℝ) ≤ (qs 3 : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
    have hr_s : ((r i : ℝ) + 1) ^ (s + 2) ≤ ((l i : ℝ) + 1) ^ (s + 6) :=
      (pow_le_pow_left₀ (add_nonneg (Nat.cast_nonneg _) zero_le_one) hrl (s + 2)).trans (pow_le_pow_right₀ hl1 (by omega))
    have hr'_0 : ((r' i : ℝ) + 1) ^ 2 ≤ ((l' i : ℝ) + 1) ^ (s + 5) :=
      (pow_le_pow_left₀ (add_nonneg (Nat.cast_nonneg _) zero_le_one) hr'l 2).trans (pow_le_pow_right₀ hl'1 (by omega))
    let uA (j : ℕ) : ℝ := ∑ α : Fin J₀, pmCellCoeff hl hJ₀ τ b α (r i) j * cellProbAvg hl hJ₀ α (orthoQHermite lam qi)
    let vA (q : ℕ) : ℝ := ∑ β : Fin J₀, pmCellCoeff hl hJ₀ τ b β (r' i) q * cellProbAvg hl hJ₀ β (orthoQHermite lam (qs 3))
    let uB (j : ℕ) : ℝ := native1DCoeff hl (τ * b) (r i) j qi
    let vB (q : ℕ) : ℝ := native1DCoeff hl (τ * b) (r' i) q (qs 3)
    have hpm_eq : ∀ j q, pmAFactor hl hJ₀ τ b isA2 r r' qs i j q = uA j * vA q := fun j q => by
      unfold pmAFactor; rw [if_pos hi]
    have hnat_eq : ∀ j q, nativeAFactor hl (τ * b) isA2 r r' qs i j q = uB j * vB q := fun j q => by
      unfold nativeAFactor; rw [if_pos hi]
    have hMuA : (∑ j ∈ Finset.range (h + 1), ((j : ℝ) + 1) ^ s * |uA j|) ≤
        M_r1s * ((l i : ℝ) + 1) ^ (s + 6) * ((qs 1 : ℝ) + 1) ^ (s + 1) * (τ * b) ^ (-(s + 2 : ℤ)) := by
      refine (hpmCell_s hJ₀ hτ hb hθ1 h (r i) qi).trans ?_
      rw [hqi_eq]
      have h1 : C_c1s ≤ M_r1s := by dsimp only [M_r1s]; linarith [le_max_left C_c1s (2 * qHermiteConst lam)]
      have h2 : ((qs 1 : ℝ) + 1) ≤ ((qs 1 : ℝ) + 1) ^ (s + 1) := le_self_pow₀ hq1_1 (by omega)
      have := zpow_nonneg hθpos.le (-(s + 2 : ℤ)); gcongr
    have hMvA : (∑ q ∈ Finset.range (h + 1), |vA q|) ≤
        M_r10 * ((l' i : ℝ) + 1) ^ (s + 5) * ((qs 3 : ℝ) + 1) * (τ * b) ^ (-(2 : ℤ)) := by
      have h0 : (∑ q ∈ Finset.range (h + 1), |vA q|) ≤
          C_c10 * ((r' i : ℝ) + 1) ^ 2 * ((qs 3 : ℝ) + 1) * (τ * b) ^ (-(2 : ℤ)) := by
        simpa [vA] using hpmCell_0 hJ₀ hτ hb hθ1 h (r' i) (qs 3)
      refine h0.trans ?_
      have h1 : C_c10 ≤ M_r10 := by dsimp only [M_r10]; linarith [le_max_left C_c10 (2 * qHermiteConst lam)]
      have := zpow_nonneg hθpos.le (-(2 : ℤ)); gcongr
    have hMuB : (∑ j ∈ Finset.range (h + 1), ((j : ℝ) + 1) ^ s * |uB j|) ≤
        M_r1s * ((l i : ℝ) + 1) ^ (s + 6) * ((qs 1 : ℝ) + 1) ^ (s + 1) * (τ * b) ^ (-(s + 2 : ℤ)) := by
      refine (native1DCoeff_weighted_l1_le hl s h (r i) qi hθpos.le).trans ?_
      rw [hqi_eq]
      have h1 : 2 * qHermiteConst lam ≤ M_r1s := by dsimp only [M_r1s]; linarith [le_max_right C_c1s (2 * qHermiteConst lam)]
      have h2 : ((qs 1 : ℝ) + 1) ^ s ≤ ((qs 1 : ℝ) + 1) ^ (s + 1) := pow_le_pow_right₀ hq1_1 (by omega)
      have h3 : (1 : ℝ) ≤ (τ * b) ^ (-(s + 2 : ℤ)) := hθinv (s + 2)
      calc 2 * qHermiteConst lam * ((r i : ℝ) + 1) ^ (s + 2) * ((qs 1 : ℝ) + 1) ^ s
          ≤ (M_r1s * ((l i : ℝ) + 1) ^ (s + 6) * ((qs 1 : ℝ) + 1) ^ (s + 1)) * 1 := by rw [mul_one]; gcongr
        _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)
    have hMvB : (∑ q ∈ Finset.range (h + 1), |vB q|) ≤
        M_r10 * ((l' i : ℝ) + 1) ^ (s + 5) * ((qs 3 : ℝ) + 1) * (τ * b) ^ (-(2 : ℤ)) := by
      have h0 : (∑ q ∈ Finset.range (h + 1), |vB q|) ≤ 2 * qHermiteConst lam * ((r' i : ℝ) + 1) ^ 2 := by
        simpa [vB] using native1DCoeff_weighted_l1_le hl 0 h (r' i) (qs 3) hθpos.le
      refine h0.trans ?_
      have h1 : 2 * qHermiteConst lam ≤ M_r10 := by dsimp only [M_r10]; linarith [le_max_right C_c10 (2 * qHermiteConst lam)]
      have h3 : (1 : ℝ) ≤ (τ * b) ^ (-(2 : ℤ)) := hθinv 2
      calc 2 * qHermiteConst lam * ((r' i : ℝ) + 1) ^ 2
          ≤ (M_r10 * ((l' i : ℝ) + 1) ^ (s + 5)) * 1 * 1 := by rw [mul_one, mul_one]; gcongr
        _ ≤ (M_r10 * ((l' i : ℝ) + 1) ^ (s + 5)) * ((qs 3 : ℝ) + 1) * (τ * b) ^ (-(2 : ℤ)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hq3_1 (by positivity)) h3 zero_le_one (by positivity)
    have hDu : (∑ j ∈ Finset.range (h + 1), ((j : ℝ) + 1) ^ s * |uA j - uB j|) ≤
        C_2s * ((l i : ℝ) + 1) ^ (s + 6) * ((qs 1 : ℝ) + 1) ^ 3 * (τ * b) ^ (-(s + 4 : ℤ)) *
          (coarseMeshDiam hl hJ₀ ^ 2 + τ⁻¹) := by
      refine (hpmCell_sub_s hJ₀ hτ hb hθ1 h (r i) qi).trans ?_
      rw [hqi_eq]; have := zpow_nonneg hθpos.le (-(s + 4 : ℤ)); gcongr
    have hDv : (∑ q ∈ Finset.range (h + 1), |vA q - vB q|) ≤
        C_20 * ((l' i : ℝ) + 1) ^ (s + 5) * ((qs 3 : ℝ) + 1) ^ 3 * (τ * b) ^ (-(4 : ℤ)) *
          (coarseMeshDiam hl hJ₀ ^ 2 + τ⁻¹) := by
      have h0 : (∑ q ∈ Finset.range (h + 1), |vA q - vB q|) ≤
          C_20 * ((r' i : ℝ) + 1) ^ 2 * ((qs 3 : ℝ) + 1) ^ 3 * (τ * b) ^ (-(4 : ℤ)) *
            (coarseMeshDiam hl hJ₀ ^ 2 + τ⁻¹) := by
        simpa [vA, vB] using hpmCell_sub_0 hJ₀ hτ hb hθ1 h (r' i) (qs 3)
      refine h0.trans ?_
      have := zpow_nonneg hθpos.le (-(4 : ℤ)); gcongr
    have hM_prod : (M_r1s * ((l i : ℝ) + 1) ^ (s + 6) * ((qs 1 : ℝ) + 1) ^ (s + 1) * (τ * b) ^ (-(s + 2 : ℤ))) *
        (M_r10 * ((l' i : ℝ) + 1) ^ (s + 5) * ((qs 3 : ℝ) + 1) * (τ * b) ^ (-(2 : ℤ))) ≤ bi_M := by
      have hMc_ge : M_r1s * M_r10 ≤ M_c := le_max_right M_pair M_r1
      have hz : (τ * b) ^ (-(s + 2 : ℤ)) * (τ * b) ^ (-(2 : ℤ)) = (τ * b) ^ (-(s + 4 : ℤ)) := by
        rw [← zpow_add₀ hθpos.ne', show -(s + 2 : ℤ) + -(2 : ℤ) = -(s + 4 : ℤ) by omega]
      dsimp only [bi_M]; rw [if_pos hi]
      have hmul_r1 : ∀ (a b c d e f g k : ℝ), (a * b * c * d) * (e * f * g * k) = (a * e) * b * f * (c * g) * (d * k) := by
        intros; ring
      calc _ = (M_r1s * M_r10) * ((l i : ℝ) + 1) ^ (s + 6) * ((l' i : ℝ) + 1) ^ (s + 5) *
            (((qs 1 : ℝ) + 1) ^ (s + 1) * ((qs 3 : ℝ) + 1)) * ((τ * b) ^ (-(s + 2 : ℤ)) * (τ * b) ^ (-(2 : ℤ))) :=
            hmul_r1 _ _ _ _ _ _ _ _
        _ = (M_r1s * M_r10) * ((l i : ℝ) + 1) ^ (s + 6) * ((l' i : ℝ) + 1) ^ (s + 5) *
            (((qs 1 : ℝ) + 1) ^ (s + 1) * ((qs 3 : ℝ) + 1)) * (τ * b) ^ (-(s + 4 : ℤ)) := by rw [hz]
        _ ≤ _ := by
            have hre : ∀ a b c d e : ℝ, a * b * c * d * e = a * (b * c * d * e) := by intros; ring
            rw [hre, hre]
            exact mul_le_mul_of_nonneg_right hMc_ge (by
              have := zpow_nonneg hθpos.le (-(s + 4 : ℤ)); positivity)
    have hD_prod : (C_2s * ((l i : ℝ) + 1) ^ (s + 6) * ((qs 1 : ℝ) + 1) ^ 3 * (τ * b) ^ (-(s + 4 : ℤ)) *
            (coarseMeshDiam hl hJ₀ ^ 2 + τ⁻¹)) *
          (M_r10 * ((l' i : ℝ) + 1) ^ (s + 5) * ((qs 3 : ℝ) + 1) * (τ * b) ^ (-(2 : ℤ))) +
        (M_r1s * ((l i : ℝ) + 1) ^ (s + 6) * ((qs 1 : ℝ) + 1) ^ (s + 1) * (τ * b) ^ (-(s + 2 : ℤ))) *
          (C_20 * ((l' i : ℝ) + 1) ^ (s + 5) * ((qs 3 : ℝ) + 1) ^ 3 * (τ * b) ^ (-(4 : ℤ)) *
            (coarseMeshDiam hl hJ₀ ^ 2 + τ⁻¹)) ≤ bi_D := by
      have hz1 : (τ * b) ^ (-(s + 4 : ℤ)) * (τ * b) ^ (-(2 : ℤ)) = (τ * b) ^ (-(s + 6 : ℤ)) := by
        rw [← zpow_add₀ hθpos.ne', show -(s + 4 : ℤ) + -(2 : ℤ) = -(s + 6 : ℤ) by omega]
      have hz2 : (τ * b) ^ (-(s + 2 : ℤ)) * (τ * b) ^ (-(4 : ℤ)) = (τ * b) ^ (-(s + 6 : ℤ)) := by
        rw [← zpow_add₀ hθpos.ne', show -(s + 2 : ℤ) + -(4 : ℤ) = -(s + 6 : ℤ) by omega]
      have hq1a : ((qs 1 : ℝ) + 1) ^ 3 ≤ ((qs 1 : ℝ) + 1) ^ (s + 3) := pow_le_pow_right₀ hq1_1 (by omega)
      have hq1b : ((qs 1 : ℝ) + 1) ^ (s + 1) ≤ ((qs 1 : ℝ) + 1) ^ (s + 3) := pow_le_pow_right₀ hq1_1 (by omega)
      have hq3a : ((qs 3 : ℝ) + 1) ≤ ((qs 3 : ℝ) + 1) ^ 3 := le_self_pow₀ hq3_1 (by omega)
      have hDc_ge : C_2s * M_r10 + M_r1s * C_20 ≤ D_c := by
        have : C_2s * M_r10 + M_r1s * C_20 ≤ D_r1 := by dsimp only [D_r1]; linarith
        exact this.trans (le_max_right D_pair D_r1)
      have hθnn := zpow_nonneg hθpos.le (-(s + 6 : ℤ))
      have hMr1s_nn : 0 ≤ M_r1s := by dsimp only [M_r1s]; linarith [le_max_left C_c1s (2 * qHermiteConst lam)]
      have hMr10_nn : 0 ≤ M_r10 := by dsimp only [M_r10]; linarith [le_max_left C_c10 (2 * qHermiteConst lam)]
      have hL_nn : 0 ≤ ((l i : ℝ) + 1) ^ (s + 6) := pow_nonneg (zero_le_one.trans hl1) _
      have hR_nn : 0 ≤ ((l' i : ℝ) + 1) ^ (s + 5) := pow_nonneg (zero_le_one.trans hl'1) _
      have hLR_nn : 0 ≤ ((l i : ℝ) + 1) ^ (s + 6) * ((l' i : ℝ) + 1) ^ (s + 5) := mul_nonneg hL_nn hR_nn
      have hq1_nn : 0 ≤ (qs 1 : ℝ) + 1 := zero_le_one.trans hq1_1
      have hq3_nn : 0 ≤ (qs 3 : ℝ) + 1 := zero_le_one.trans hq3_1
      have htail_nn : 0 ≤ coarseMeshDiam hl hJ₀ ^ 2 + τ⁻¹ :=
        add_nonneg (sq_nonneg _) (inv_nonneg.mpr (by linarith))
      let W : ℝ := ((l i : ℝ) + 1) ^ (s + 6) * ((l' i : ℝ) + 1) ^ (s + 5) *
        (((qs 1 : ℝ) + 1) ^ (s + 3) * ((qs 3 : ℝ) + 1) ^ 3) * (τ * b) ^ (-(s + 6 : ℤ)) *
        (coarseMeshDiam hl hJ₀ ^ 2 + τ⁻¹)
      have hW_nn : 0 ≤ W :=
        mul_nonneg (mul_nonneg (mul_nonneg hLR_nn (mul_nonneg (pow_nonneg hq1_nn _) (pow_nonneg hq3_nn 3))) hθnn) htail_nn
      have hmul_d1 : ∀ (a b c d e f g k t : ℝ), (a * b * c * d * t) * (e * f * g * k) = (a * e) * (b * f * (c * g) * (d * k) * t) := by
        intros; ring
      have hmul_d2 : ∀ (a b c d e f g k t : ℝ), (a * b * c * d) * (e * f * g * k * t) = (a * e) * (b * f * (c * g) * (d * k) * t) := by
        intros; ring
      dsimp only [bi_D]; rw [if_pos hi]
      have hterm1 : (C_2s * ((l i : ℝ) + 1) ^ (s + 6) * ((qs 1 : ℝ) + 1) ^ 3 * (τ * b) ^ (-(s + 4 : ℤ)) *
              (coarseMeshDiam hl hJ₀ ^ 2 + τ⁻¹)) *
            (M_r10 * ((l' i : ℝ) + 1) ^ (s + 5) * ((qs 3 : ℝ) + 1) * (τ * b) ^ (-(2 : ℤ))) ≤
          (C_2s * M_r10) * W := by
        rw [hmul_d1, hz1]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (mul_le_mul hq1a hq3a hq3_nn (pow_nonneg hq1_nn _)) hLR_nn)
          hθnn) htail_nn) (mul_nonneg hC2s_pos.le hMr10_nn)
      have hterm2 : (M_r1s * ((l i : ℝ) + 1) ^ (s + 6) * ((qs 1 : ℝ) + 1) ^ (s + 1) * (τ * b) ^ (-(s + 2 : ℤ))) *
            (C_20 * ((l' i : ℝ) + 1) ^ (s + 5) * ((qs 3 : ℝ) + 1) ^ 3 * (τ * b) ^ (-(4 : ℤ)) *
              (coarseMeshDiam hl hJ₀ ^ 2 + τ⁻¹)) ≤
          (M_r1s * C_20) * W := by
        rw [hmul_d2, hz2]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hq1b (pow_nonneg hq3_nn 3)) hLR_nn)
          hθnn) htail_nn) (mul_nonneg hMr1s_nn hC20_pos.le)
      have hsum12 := (add_le_add hterm1 hterm2).trans_eq (add_mul _ _ _).symm
      have hstep := hsum12.trans (mul_le_mul_of_nonneg_right hDc_ge hW_nn)
      have hW_eq : D_c * W = D_c * ((l i : ℝ) + 1) ^ (s + 6) * ((l' i : ℝ) + 1) ^ (s + 5) *
          (((qs 1 : ℝ) + 1) ^ (s + 3) * ((qs 3 : ℝ) + 1) ^ 3) * (τ * b) ^ (-(s + 6 : ℤ)) *
          (coarseMeshDiam hl hJ₀ ^ 2 + τ⁻¹) := by
        dsimp only [W]; simp only [mul_assoc]
      exact hstep.trans_eq hW_eq
    have hrA := rank1_fin_weighted_schur s h uA vA hMuA hMvA
    have hrB := rank1_fin_weighted_schur s h uB vB hMuB hMvB
    have hrD := rank1_sub_fin_weighted_schur s h uA vA uB vB hDu hDv hMuB hMvA
    refine ⟨⟨fun j => by simpa only [hpm_eq] using (hrA.1 j).trans hM_prod,
             fun q => by simpa only [hpm_eq] using (hrA.2 q).trans hM_prod⟩,
            ⟨fun j => by simpa only [hnat_eq] using (hrB.1 j).trans hM_prod,
             fun q => by simpa only [hnat_eq] using (hrB.2 q).trans hM_prod⟩,
            ⟨fun j => by simpa only [hpm_eq, hnat_eq, ← Complex.ofReal_sub] using (hrD.1 j).trans hD_prod,
             fun q => by simpa only [hpm_eq, hnat_eq, ← Complex.ofReal_sub] using (hrD.2 q).trans hD_prod⟩⟩
  · -- Paired coordinate `i ≠ aOutSlot isA2`:
    have hrl_i : ((r i : ℝ) + 1) ≤ (l i : ℝ) + 1 := by
      exact_mod_cast Nat.add_le_add_right (Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp hr i))) 1
    have hr'l_i : ((r' i : ℝ) + 1) ≤ (l' i : ℝ) + 1 := by
      exact_mod_cast Nat.add_le_add_right (Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp hr' i))) 1
    have hl1_i : (1 : ℝ) ≤ (l i : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
    have hcard : ((r i + r' i + 1 : ℕ) : ℝ) ≤ ((l i : ℝ) + 1) * ((l' i : ℝ) + 1) :=
      (nat_add_succ_le_mul_succ (r i) (r' i)).trans
        (mul_le_mul hrl_i hr'l_i (add_nonneg (Nat.cast_nonneg _) zero_le_one) (zero_le_one.trans hl1_i))
    have hp_bound : ∀ (p : ℕ), p ∈ Finset.range (r i + r' i + 1) →
        |tripleQH hl (r i) (r' i) p| * ((p : ℝ) + 1) ^ (s + 4) ≤
          qHermiteConst lam * ((l i : ℝ) + 1) ^ (s + 5) * ((l' i : ℝ) + 1) ^ (s + 4) := fun p hp => by
      have hple := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
      have hpprod : ((p : ℝ) + 1) ≤ ((l i : ℝ) + 1) * ((l' i : ℝ) + 1) :=
        (nat_succ_le_mul_succ_of_le hple).trans
          (mul_le_mul hrl_i hr'l_i (add_nonneg (Nat.cast_nonneg _) zero_le_one) (zero_le_one.trans hl1_i))
      have hpp : ((p : ℝ) + 1) ^ (s + 4) ≤ ((l i : ℝ) + 1) ^ (s + 4) * ((l' i : ℝ) + 1) ^ (s + 4) := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (add_nonneg (Nat.cast_nonneg _) zero_le_one) hpprod (s + 4)
      calc |tripleQH hl (r i) (r' i) p| * ((p : ℝ) + 1) ^ (s + 4)
          ≤ (qHermiteConst lam * ((l i : ℝ) + 1)) * (((l i : ℝ) + 1) ^ (s + 4) * ((l' i : ℝ) + 1) ^ (s + 4)) :=
            mul_le_mul ((tripleQH_abs_le hl (r i) (r' i) p).trans (by gcongr)) hpp (by positivity) (by positivity)
        _ = qHermiteConst lam * ((l i : ℝ) + 1) ^ (s + 5) * ((l' i : ℝ) + 1) ^ (s + 4) := by
            rw [show s + 5 = (s + 4) + 1 by omega, pow_succ]; ring
    have hpair_lift : ∀ (K1 : ℕ → ℕ → ℕ → ℂ) (B1 : ℝ), 0 ≤ B1 →
        (∀ p, (∀ j : Fin (h + 1), ∑ q : Fin (h + 1), (((j.val : ℝ) + 1) ^ s / ((q.val : ℝ) + 1) ^ s) * ‖K1 p j.val q.val‖ ≤
                ((p : ℝ) + 1) ^ (s + 4) * B1) ∧
              (∀ q : Fin (h + 1), ∑ j : Fin (h + 1), (((j.val : ℝ) + 1) ^ s / ((q.val : ℝ) + 1) ^ s) * ‖K1 p j.val q.val‖ ≤
                ((p : ℝ) + 1) ^ (s + 4) * B1)) →
        let Ksum (j q : ℕ) : ℂ := ∑ p ∈ Finset.range (r i + r' i + 1), (tripleQH hl (r i) (r' i) p : ℂ) * K1 p j q
        (∀ j : Fin (h + 1), ∑ q : Fin (h + 1), (((j.val : ℝ) + 1) ^ s / ((q.val : ℝ) + 1) ^ s) * ‖Ksum j.val q.val‖ ≤
            qHermiteConst lam * ((l i : ℝ) + 1) ^ (s + 6) * ((l' i : ℝ) + 1) ^ (s + 5) * B1) ∧
        (∀ q : Fin (h + 1), ∑ j : Fin (h + 1), (((j.val : ℝ) + 1) ^ s / ((q.val : ℝ) + 1) ^ s) * ‖Ksum j.val q.val‖ ≤
            qHermiteConst lam * ((l i : ℝ) + 1) ^ (s + 6) * ((l' i : ℝ) + 1) ^ (s + 5) * B1) := by
      intro K1 B1 hB1 hK1 Ksum
      have hpt : ∀ j q : ℕ, ‖Ksum j q‖ ≤ ∑ p ∈ Finset.range (r i + r' i + 1), |tripleQH hl (r i) (r' i) p| * ‖K1 p j q‖ := fun j q =>
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs])
      constructor
      · intro j
        calc ∑ q : Fin (h + 1), (((j.val : ℝ) + 1) ^ s / ((q.val : ℝ) + 1) ^ s) * ‖Ksum j.val q.val‖
            ≤ ∑ p ∈ Finset.range (r i + r' i + 1), |tripleQH hl (r i) (r' i) p| *
                ∑ q : Fin (h + 1), (((j.val : ℝ) + 1) ^ s / ((q.val : ℝ) + 1) ^ s) * ‖K1 p j.val q.val‖ := by
              refine (Finset.sum_le_sum fun q _ => mul_le_mul_of_nonneg_left (hpt j.val q.val) (by positivity)).trans_eq ?_
              simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
          _ ≤ ∑ _p ∈ Finset.range (r i + r' i + 1), (qHermiteConst lam * ((l i : ℝ) + 1) ^ (s + 5) * ((l' i : ℝ) + 1) ^ (s + 4) * B1) :=
              Finset.sum_le_sum fun p hp =>
                (mul_le_mul_of_nonneg_left ((hK1 p).1 j) (abs_nonneg _)).trans
                  (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (hp_bound p hp) hB1)
          _ ≤ _ := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
              calc _ ≤ (((l i : ℝ) + 1) * ((l' i : ℝ) + 1)) * _ := mul_le_mul_of_nonneg_right hcard (by positivity)
                _ = _ := by rw [show s + 6 = (s + 5) + 1 by omega, show s + 5 = (s + 4) + 1 by omega, pow_succ, pow_succ]; ring
      · intro q
        calc ∑ j : Fin (h + 1), (((j.val : ℝ) + 1) ^ s / ((q.val : ℝ) + 1) ^ s) * ‖Ksum j.val q.val‖
            ≤ ∑ p ∈ Finset.range (r i + r' i + 1), |tripleQH hl (r i) (r' i) p| *
                ∑ j : Fin (h + 1), (((j.val : ℝ) + 1) ^ s / ((q.val : ℝ) + 1) ^ s) * ‖K1 p j.val q.val‖ := by
              refine (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hpt j.val q.val) (by positivity)).trans_eq ?_
              simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun j _ => by ring
          _ ≤ ∑ _p ∈ Finset.range (r i + r' i + 1), (qHermiteConst lam * ((l i : ℝ) + 1) ^ (s + 5) * ((l' i : ℝ) + 1) ^ (s + 4) * B1) :=
              Finset.sum_le_sum fun p hp =>
                (mul_le_mul_of_nonneg_left ((hK1 p).2 q) (abs_nonneg _)).trans
                  (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (hp_bound p hp) hB1)
          _ ≤ _ := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
              calc _ ≤ (((l i : ℝ) + 1) * ((l' i : ℝ) + 1)) * _ := mul_le_mul_of_nonneg_right hcard (by positivity)
                _ = _ := by rw [show s + 6 = (s + 5) + 1 by omega, show s + 5 = (s + 4) + 1 by omega, pow_succ, pow_succ]; ring
    have hqi1 : (1 : ℝ) ≤ (qi : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
    refine ⟨?_, ?_, ?_⟩
    · have hB1_nn : 0 ≤ C_d1 * ((qi : ℝ) + 1) * (τ * b) ^ (-(s + 4 : ℤ)) := by
        have := zpow_nonneg hθpos.le (-(s + 4 : ℤ)); positivity
      have hlift := hpair_lift (fun p j q => ((∑ α : Fin J₀, pmPairKernel hl hJ₀ τ b α p j q *
          cellProbAvg hl hJ₀ α (orthoQHermite lam qi) : ℝ) : ℂ)) _ hB1_nn (fun p => by
        have h1 := hpmPair_d1 hJ₀ hτ hb hθ1 h p qi
        exact ⟨fun j => (h1.1 j).trans_eq (by ring), fun q => (h1.2 q).trans_eq (by ring)⟩)
      have hle : qHermiteConst lam * ((l i : ℝ) + 1) ^ (s + 6) * ((l' i : ℝ) + 1) ^ (s + 5) *
            (C_d1 * ((qi : ℝ) + 1) * (τ * b) ^ (-(s + 4 : ℤ))) ≤ bi_M := by
        dsimp only [bi_M]; rw [if_neg hi]
        have h1 : C_d1 * qHermiteConst lam ≤ M_c :=
          (show C_d1 * qHermiteConst lam ≤ M_pair by
            dsimp only [M_pair]; nlinarith [le_max_left C_d1 (4 * (qHermiteConst lam) ^ 2)]).trans (le_max_left _ _)
        have h2 : ((qi : ℝ) + 1) ≤ ((qi : ℝ) + 1) ^ (s + 2) := le_self_pow₀ hqi1 (by omega)
        have := zpow_nonneg hθpos.le (-(s + 4 : ℤ))
        calc _ = (C_d1 * qHermiteConst lam) * ((l i : ℝ) + 1) ^ (s + 6) * ((l' i : ℝ) + 1) ^ (s + 5) *
              ((qi : ℝ) + 1) * (τ * b) ^ (-(s + 4 : ℤ)) := by ring
          _ ≤ _ := by gcongr
      have heq : ∀ j q, (pmAFactor hl hJ₀ τ b isA2 r r' qs i j q : ℂ) =
          ∑ p ∈ Finset.range (r i + r' i + 1), (tripleQH hl (r i) (r' i) p : ℂ) *
            ((∑ α : Fin J₀, pmPairKernel hl hJ₀ τ b α p j q * cellProbAvg hl hJ₀ α (orthoQHermite lam qi) : ℝ) : ℂ) := fun j q => by
        unfold pmAFactor; rw [if_neg hi, Complex.ofReal_sum]; exact Finset.sum_congr rfl fun _ _ => Complex.ofReal_mul _ _
      exact ⟨fun j => by simpa only [heq] using (hlift.1 j).trans hle,
             fun q => by simpa only [heq] using (hlift.2 q).trans hle⟩
    · have hB1_nn : 0 ≤ 4 * (qHermiteConst lam) ^ 2 * ((qi : ℝ) + 1) ^ (s + 2) := by positivity
      have hlift := hpair_lift (fun p j q => ((nativePairKernel hl (τ * b) p qi j q : ℝ) : ℂ)) _ hB1_nn (fun p => by
        have h1 := nativePairKernel_weighted_schur hl s h p qi hθpos.le
        exact ⟨fun j => (h1.1 j).trans_eq (by ring), fun q => (h1.2 q).trans_eq (by ring)⟩)
      have hle : qHermiteConst lam * ((l i : ℝ) + 1) ^ (s + 6) * ((l' i : ℝ) + 1) ^ (s + 5) *
            (4 * (qHermiteConst lam) ^ 2 * ((qi : ℝ) + 1) ^ (s + 2)) ≤ bi_M := by
        dsimp only [bi_M]; rw [if_neg hi]
        have h1 : 4 * (qHermiteConst lam) ^ 2 * qHermiteConst lam ≤ M_c :=
          (show 4 * (qHermiteConst lam) ^ 2 * qHermiteConst lam ≤ M_pair by
            dsimp only [M_pair]; nlinarith [le_max_right C_d1 (4 * (qHermiteConst lam) ^ 2)]).trans (le_max_left _ _)
        have h2 : (1 : ℝ) ≤ (τ * b) ^ (-(s + 4 : ℤ)) := hθinv (s + 4)
        calc _ = ((4 * (qHermiteConst lam) ^ 2 * qHermiteConst lam) * ((l i : ℝ) + 1) ^ (s + 6) *
              ((l' i : ℝ) + 1) ^ (s + 5) * ((qi : ℝ) + 1) ^ (s + 2)) * 1 := by ring
          _ ≤ _ := mul_le_mul (by gcongr) h2 zero_le_one (by positivity)
      have heq : ∀ j q, (nativeAFactor hl (τ * b) isA2 r r' qs i j q : ℂ) =
          ∑ p ∈ Finset.range (r i + r' i + 1), (tripleQH hl (r i) (r' i) p : ℂ) *
            ((nativePairKernel hl (τ * b) p qi j q : ℝ) : ℂ) := fun j q => by
        unfold nativeAFactor; rw [if_neg hi, Complex.ofReal_sum]; exact Finset.sum_congr rfl fun _ _ => Complex.ofReal_mul _ _
      exact ⟨fun j => by simpa only [heq] using (hlift.1 j).trans hle,
             fun q => by simpa only [heq] using (hlift.2 q).trans hle⟩
    · have hB1_nn : 0 ≤ C_p2 * ((qi : ℝ) + 1) ^ 3 * (τ * b) ^ (-(s + 6 : ℤ)) * (coarseMeshDiam hl hJ₀ ^ 2 + τ⁻¹) := by
        have := zpow_nonneg hθpos.le (-(s + 6 : ℤ)); positivity
      have hlift := hpair_lift (fun p j q =>
          (((∑ α : Fin J₀, pmPairKernel hl hJ₀ τ b α p j q * cellProbAvg hl hJ₀ α (orthoQHermite lam qi)) -
            nativePairKernel hl (τ * b) p qi j q : ℝ) : ℂ)) _ hB1_nn (fun p => by
        have h1 := hpmPair_sub hJ₀ hτ hb hθ1 h p qi
        exact ⟨fun j => (h1.1 j).trans_eq (by ring), fun q => (h1.2 q).trans_eq (by ring)⟩)
      have hle : qHermiteConst lam * ((l i : ℝ) + 1) ^ (s + 6) * ((l' i : ℝ) + 1) ^ (s + 5) *
            (C_p2 * ((qi : ℝ) + 1) ^ 3 * (τ * b) ^ (-(s + 6 : ℤ)) * (coarseMeshDiam hl hJ₀ ^ 2 + τ⁻¹)) ≤ bi_D := by
        dsimp only [bi_D]; rw [if_neg hi]
        have h1 : C_p2 * qHermiteConst lam ≤ D_c :=
          (show C_p2 * qHermiteConst lam ≤ D_pair by dsimp only [D_pair]; linarith).trans (le_max_left _ _)
        have := zpow_nonneg hθpos.le (-(s + 6 : ℤ))
        calc _ = (C_p2 * qHermiteConst lam) * ((l i : ℝ) + 1) ^ (s + 6) * ((l' i : ℝ) + 1) ^ (s + 5) *
              ((qi : ℝ) + 1) ^ 3 * (τ * b) ^ (-(s + 6 : ℤ)) * (coarseMeshDiam hl hJ₀ ^ 2 + τ⁻¹) := by ring
          _ ≤ _ := by gcongr
      have heq : ∀ j q, (pmAFactor hl hJ₀ τ b isA2 r r' qs i j q : ℂ) -
            (nativeAFactor hl (τ * b) isA2 r r' qs i j q : ℂ) =
          ∑ p ∈ Finset.range (r i + r' i + 1), (tripleQH hl (r i) (r' i) p : ℂ) *
            (((∑ α : Fin J₀, pmPairKernel hl hJ₀ τ b α p j q * cellProbAvg hl hJ₀ α (orthoQHermite lam qi)) -
              nativePairKernel hl (τ * b) p qi j q : ℝ) : ℂ) := fun j q => by
        unfold pmAFactor nativeAFactor
        rw [if_neg hi, if_neg hi, ← Complex.ofReal_sub, ← Finset.sum_sub_distrib, Complex.ofReal_sum]
        exact Finset.sum_congr rfl fun p _ => by rw [← mul_sub, Complex.ofReal_mul]
      exact ⟨fun j => by simpa only [heq] using (hlift.1 j).trans hle,
             fun q => by simpa only [heq] using (hlift.2 q).trans hle⟩

set_option maxHeartbeats 1600000 in
/-- **Unified Zero-`h`-Loss, Zero-`J₀`-Loss `H^s → H^s` Comparison of Native-`κ₄` `A1`/`A2` Matrix vs `nativeMatA1`/`nativeMatA2`:**
bounds `hsNorm s ((M5_nat - nativeMatA) ξ)` with ZERO `h` loss on `d₀ + τ⁻¹`! -/
theorem fiveVarId_nativeK4_sub_integral_hs_le {lam : ℝ} (hl : 0 < lam) (s : ℕ) (isA2 : Bool) :
    ∃ C_A : ℝ, 0 < C_A ∧ ∀ {J₀ J : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J) {τ b : ℝ},
      1 ≤ τ → 0 < b → τ * b ≤ 1 → ∀ (h : ℕ) (ξ : HeadIdx4 h → ℂ),
        let M5_nat (m n : HeadIdx4 h) : ℂ :=
          16 * ∑ α : Fin 5 → Fin J₀,
            nativeCumulantCellAvg hl hJ₀ 4 (fun j => α (aKapSlot isA2 j)) *
            ((∑ a : Fin 5 → Fin J,
                fullDressedBasis4 lam m.val (newCellRep hl hJ (a 0)) (newCellRep hl hJ (a 1))
                  (newCellRep hl hJ (a 2)) (newCellRep hl hJ (a 3)) *
                fullDressedBasis4 lam n.val (newCellRep hl hJ (a (aSlotN isA2 0))) (newCellRep hl hJ (a (aSlotN isA2 1)))
                  (newCellRep hl hJ (a (aSlotN isA2 2))) (newCellRep hl hJ (a (aSlotN isA2 3))) *
                ∏ k : Fin 5, wtPM_pos hl hJ₀ hJ τ b (α k, a k) : ℝ) : ℂ)
        let M_nat (m n : HeadIdx4 h) : ℂ :=
          if isA2 then (nativeMatA2 hl h (τ * b) m n : ℂ) else (nativeMatA1 hl h (τ * b) m n : ℂ)
        hsNorm s (fun m : HeadIdx4 h => ∑ n : HeadIdx4 h, (M5_nat m n - M_nat m n) * ξ n) ≤
          C_A * ((τ * b) ^ (-(4 * s + 18 : ℤ)) * (coarseMeshDiam hl hJ₀ ^ 2 + τ⁻¹) +
                 ((h : ℝ) + 1) ^ (4 * s + 37) * coarseMeshDiam hl hJ) * hsNorm s ξ := by
  obtain ⟨K_5d, hK5d_pos, hdisc⟩ := fiveVarId_disc_sub_cont_entry_le hl isA2
  obtain ⟨M_c, D_c, hMc_pos, hDc_pos, h1d_schur_raw⟩ := fiveVar_h1d_schur hl s isA2
  have hBq : 0 < qHermiteConst lam := qHermiteConst_pos hl
  have hBq1 : 1 ≤ qHermiteConst lam := by
    have h1 := orthoQHermite_abs_le hl 0 (show (0 : ℝ) ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) from
      ⟨by linarith [(bohr_raw_radius_lt_wall hl).1], (bohr_raw_radius_lt_wall hl).1.le⟩)
    simpa [orthoQHermite_zero] using h1
  let cG4 := nativeG4_chebRep hl
  let cK4 := nativeQCumulant_chebRep hl 4
  have hcK4_nn : 0 ≤ cK4.norm := cK4.norm_nonneg (by linarith [chebR_gt_one hl])
  let P_deg : ℕ := s + 8
  have hsumG : Summable (fun l : Fin 4 → ℕ => |cG4.coeff l| * ∏ i : Fin 4, ((l i : ℝ) + 1) ^ P_deg) :=
    chebRep_summable_poly hl cG4 P_deg
  have hsumK : Summable (fun ps : Fin 4 → ℕ => |cK4.coeff ps| * ∏ j : Fin 4, ((ps j : ℝ) + 1) ^ (s + 4)) :=
    chebRep_summable_poly hl cK4 (s + 4)
  let S_G : ℝ := ∑' l : Fin 4 → ℕ, |cG4.coeff l| * ∏ i : Fin 4, ((l i : ℝ) + 1) ^ P_deg
  let S_K : ℝ := ∑' ps : Fin 4 → ℕ, |cK4.coeff ps| * ∏ j : Fin 4, ((ps j : ℝ) + 1) ^ (s + 4)
  have hSG_nn : 0 ≤ S_G := tsum_nonneg fun _ => by positivity
  have hSK_nn : 0 ≤ S_K := tsum_nonneg fun _ => by positivity
  let K_slow : ℝ := 16 * (4 * D_c * M_c ^ 3) * S_G ^ 2 * S_K
  let K_fast : ℝ := 16 * cK4.norm * K_5d
  let C_A : ℝ := K_slow + K_fast + 1
  refine ⟨C_A, by dsimp only [C_A, K_slow, K_fast]; positivity, fun {J₀ J} hJ₀ hJ {τ b} hτ hb hθ1 h ξ => ?_⟩
  intro M5_nat M_nat
  have hτ0 : 0 ≤ τ := by linarith
  have hθpos : 0 < τ * b := mul_pos (by linarith) hb
  have hJ₀pos : (0 : ℝ) < J₀ := Nat.cast_pos.mpr hJ₀
  have hJ₀ne : (J₀ : ℝ) ≠ 0 := hJ₀pos.ne'
  let box (q : Fin 4 → ℕ) : Finset (Fin 4 → ℕ) := Fintype.piFinset fun i => Finset.range (q i + 1)
  let tCont (α : Fin 5 → Fin J₀) (m n : HeadIdx4 h) (p : (Fin 4 → ℕ) × (Fin 4 → ℕ)) : ℝ :=
    cG4.coeff p.1 * cG4.coeff p.2 *
      ∑ r ∈ box p.1, ∑ r' ∈ box p.2,
        (∏ i : Fin 4, chebToQHCoeff hl (p.1 i) (r i)) *
        (∏ j : Fin 4, chebToQHCoeff hl (p.2 j) (r' j)) *
        ∏ k : Fin 5, fiveVarIdContFactor hl hJ₀ τ b isA2 α r r' m n k
  let M5_cont (m n : HeadIdx4 h) : ℂ :=
    16 * ∑ α : Fin 5 → Fin J₀,
      nativeCumulantCellAvg hl hJ₀ 4 (fun j => α (aKapSlot isA2 j)) * ((∑' p, tCont α m n p : ℝ) : ℂ)
  -- Step 1: Fine-grid discretization error `M5_nat - M5_cont`:
  have hdiff_entry : ∀ m n : HeadIdx4 h,
      ‖M5_nat m n - M5_cont m n‖ ≤ K_fast * ((h : ℝ) + 1) ^ 29 * coarseMeshDiam hl hJ := by
    intro m n
    dsimp only [M5_nat, M5_cont]; rw [← mul_sub, ← Finset.sum_sub_distrib, norm_mul, show ‖(16 : ℂ)‖ = 16 by norm_num]
    have hcard5 : (Fintype.card (Fin 5 → Fin J₀) : ℝ) = (J₀ : ℝ) ^ 5 := by simp
    have hsum_bd : ‖∑ α : Fin 5 → Fin J₀,
        (nativeCumulantCellAvg hl hJ₀ 4 (fun j => α (aKapSlot isA2 j)) *
          ((∑ a : Fin 5 → Fin J,
              fullDressedBasis4 lam m.val (newCellRep hl hJ (a 0)) (newCellRep hl hJ (a 1))
                (newCellRep hl hJ (a 2)) (newCellRep hl hJ (a 3)) *
              fullDressedBasis4 lam n.val (newCellRep hl hJ (a (aSlotN isA2 0))) (newCellRep hl hJ (a (aSlotN isA2 1)))
                (newCellRep hl hJ (a (aSlotN isA2 2))) (newCellRep hl hJ (a (aSlotN isA2 3))) *
              ∏ k : Fin 5, wtPM_pos hl hJ₀ hJ τ b (α k, a k) : ℝ) : ℂ) -
         nativeCumulantCellAvg hl hJ₀ 4 (fun j => α (aKapSlot isA2 j)) * ((∑' p, tCont α m n p : ℝ) : ℂ))‖ ≤
        (J₀ : ℝ) ^ 5 * (cK4.norm * (K_5d * ((h : ℝ) + 1) ^ 29 * coarseMeshDiam hl hJ * (J₀ : ℝ)⁻¹ ^ 5)) := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ α : Fin 5 → Fin J₀, ‖nativeCumulantCellAvg hl hJ₀ 4 _ * _ - nativeCumulantCellAvg hl hJ₀ 4 _ * _‖
          ≤ ∑ _α : Fin 5 → Fin J₀, (cK4.norm * (K_5d * ((h : ℝ) + 1) ^ 29 * coarseMeshDiam hl hJ * (J₀ : ℝ)⁻¹ ^ 5)) := by
            refine Finset.sum_le_sum fun α _ => ?_
            rw [← mul_sub, ← Complex.ofReal_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
            have hk_le : ‖nativeCumulantCellAvg hl hJ₀ 4 (fun j => α (aKapSlot isA2 j))‖ ≤ cK4.norm :=
              nativeCumulantCellAvg_norm_le hl hJ₀ (by decide : 1 ≤ 4) _
            exact mul_le_mul hk_le (hdisc hJ₀ hJ hτ0 hb h α m n).2 (abs_nonneg _) hcK4_nn
        _ = (J₀ : ℝ) ^ 5 * (cK4.norm * (K_5d * ((h : ℝ) + 1) ^ 29 * coarseMeshDiam hl hJ * (J₀ : ℝ)⁻¹ ^ 5)) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard5]
    exact (mul_le_mul_of_nonneg_left hsum_bd (by norm_num : (0 : ℝ) ≤ 16)).trans_eq (by
      dsimp only [K_fast]; generalize ((h : ℝ) + 1) = H1; field_simp [hJ₀ne])
  have hdiff_op : hsNorm s (fun m : HeadIdx4 h => ∑ n : HeadIdx4 h, (M5_nat m n - M5_cont m n) * ξ n) ≤
      K_fast * ((h : ℝ) + 1) ^ (4 * s + 37) * coarseMeshDiam hl hJ * hsNorm s ξ := by
    refine (op_hsNorm_le_of_entry_bound s h (fun m n => M5_nat m n - M5_cont m n)
      (by have := coarseMeshDiam_nonneg hl hJ; positivity) hdiff_entry ξ).trans_eq ?_
    rw [show 4 * s + 37 = 29 + (4 * s + 8) by omega, pow_add]; generalize ((h : ℝ) + 1) = H1; ring
  -- Step 2: Expand `M5_cont m n - M_nat m n` as a single triple `tsum` over `(l, l', ps)`:
  let coeff3 (t : (Fin 4 → ℕ) × (Fin 4 → ℕ) × (Fin 4 → ℕ)) : ℝ :=
    cG4.coeff t.1 * cG4.coeff t.2.1 * cK4.coeff t.2.2
  let termDiff (t : (Fin 4 → ℕ) × (Fin 4 → ℕ) × (Fin 4 → ℕ)) (m n : HeadIdx4 h) : ℝ :=
    16 * coeff3 t * ∑ r ∈ box t.1, ∑ r' ∈ box t.2.1, ∑ qs ∈ box t.2.2,
      (∏ i : Fin 4, chebToQHCoeff hl (t.1 i) (r i)) *
      (∏ j : Fin 4, chebToQHCoeff hl (t.2.1 j) (r' j)) *
      (∏ k : Fin 4, chebToQHCoeff hl (t.2.2 k) (qs k)) *
      ((∏ i : Fin 4, pmAFactor hl hJ₀ τ b isA2 r r' qs i (m.val i) (n.val i)) -
       (∏ i : Fin 4, nativeAFactor hl (τ * b) isA2 r r' qs i (m.val i) (n.val i)))
  let maj3 (t : (Fin 4 → ℕ) × (Fin 4 → ℕ) × (Fin 4 → ℕ)) : ℝ :=
    (|cG4.coeff t.1| * ∏ i : Fin 4, ((t.1 i : ℝ) + 1) ^ P_deg) *
    ((|cG4.coeff t.2.1| * ∏ j : Fin 4, ((t.2.1 j : ℝ) + 1) ^ P_deg) *
     (|cK4.coeff t.2.2| * ∏ k : Fin 4, ((t.2.2 k : ℝ) + 1) ^ (s + 4)))
  have hG_nn : ∀ l : Fin 4 → ℕ, 0 ≤ |cG4.coeff l| * ∏ i : Fin 4, ((l i : ℝ) + 1) ^ P_deg := fun l =>
    mul_nonneg (abs_nonneg _) (Finset.prod_nonneg fun _ _ => pow_nonneg (add_nonneg (Nat.cast_nonneg _) zero_le_one) _)
  have hK_nn : ∀ ps : Fin 4 → ℕ, 0 ≤ |cK4.coeff ps| * ∏ k : Fin 4, ((ps k : ℝ) + 1) ^ (s + 4) := fun ps =>
    mul_nonneg (abs_nonneg _) (Finset.prod_nonneg fun _ _ => pow_nonneg (add_nonneg (Nat.cast_nonneg _) zero_le_one) _)
  have hsum_maj3 : Summable maj3 :=
    hsumG.mul_of_nonneg (hsumG.mul_of_nonneg hsumK hG_nn hK_nn) hG_nn (fun p => mul_nonneg (hG_nn p.1) (hK_nn p.2))
  have htsum_maj3 : (∑' t, maj3 t) = S_G ^ 2 * S_K := by
    have hgn : Summable (fun l : Fin 4 → ℕ => ‖|cG4.coeff l| * ∏ i : Fin 4, ((l i : ℝ) + 1) ^ P_deg‖) :=
      hsumG.congr fun l => (Real.norm_of_nonneg (hG_nn l)).symm
    have hkn : Summable (fun ps : Fin 4 → ℕ => ‖|cK4.coeff ps| * ∏ k : Fin 4, ((ps k : ℝ) + 1) ^ (s + 4)‖) :=
      hsumK.congr fun ps => (Real.norm_of_nonneg (hK_nn ps)).symm
    have hgk : Summable (fun p : (Fin 4 → ℕ) × (Fin 4 → ℕ) =>
        ‖(|cG4.coeff p.1| * ∏ j : Fin 4, ((p.1 j : ℝ) + 1) ^ P_deg) *
         (|cK4.coeff p.2| * ∏ k : Fin 4, ((p.2 k : ℝ) + 1) ^ (s + 4))‖) := by
      simpa [norm_mul] using hgn.mul_of_nonneg hkn (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    dsimp only [maj3, S_G, S_K]
    rw [← tsum_mul_tsum_of_summable_norm hgn hgk, ← tsum_mul_tsum_of_summable_norm hgn hkn]; ring
  have h1d_schur := h1d_schur_raw hJ₀ hτ hb hθ1 h
  -- Assemble the 4D operator bound for each triple `t = (l, l', ps)` using `tensor4_sub_hs_op_bound`!
  let B_t (t : (Fin 4 → ℕ) × (Fin 4 → ℕ) × (Fin 4 → ℕ)) : ℝ :=
    (16 * (4 * D_c * M_c ^ 3) * (τ * b) ^ (-(4 * s + 18 : ℤ)) * (coarseMeshDiam hl hJ₀ ^ 2 + τ⁻¹) * hsNorm s ξ) * maj3 t
  have hB_t_nn : ∀ t, 0 ≤ B_t t := fun t => by
    dsimp only [B_t, maj3]
    have := zpow_nonneg hθpos.le (-(4 * s + 18 : ℤ)); have := hsNorm_nonneg s ξ; positivity
  have htermDiff_op : ∀ t : (Fin 4 → ℕ) × (Fin 4 → ℕ) × (Fin 4 → ℕ),
      hsNorm s (fun m : HeadIdx4 h => ∑ n : HeadIdx4 h, (termDiff t m n : ℂ) * ξ n) ≤ B_t t := by
    rintro ⟨l, l', ps⟩
    have hpull : (fun m : HeadIdx4 h => ∑ n : HeadIdx4 h, (termDiff (l, l', ps) m n : ℂ) * ξ n) =
        fun m => ((16 * coeff3 (l, l', ps) : ℝ) : ℂ) *
          ∑ r ∈ box l, ∑ r' ∈ box l', ∑ qs ∈ box ps,
            (((∏ i : Fin 4, chebToQHCoeff hl (l i) (r i)) * (∏ j : Fin 4, chebToQHCoeff hl (l' j) (r' j)) *
              (∏ k : Fin 4, chebToQHCoeff hl (ps k) (qs k)) : ℝ) : ℂ) *
            ∑ n : HeadIdx4 h,
              ((∏ i : Fin 4, (pmAFactor hl hJ₀ τ b isA2 r r' qs i (m.val i) (n.val i) : ℂ)) -
               (∏ i : Fin 4, (nativeAFactor hl (τ * b) isA2 r r' qs i (m.val i) (n.val i) : ℂ))) * ξ n := by
      funext m; dsimp only [termDiff]
      simp only [Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_sub, Complex.ofReal_prod,
        Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r' _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun qs _ => ?_
      exact Finset.sum_congr rfl fun n _ => by ring
    rw [hpull, hsNorm_smul_complex, Complex.norm_real, Real.norm_eq_abs]
    have hbox_op : ∀ r ∈ box l, ∀ r' ∈ box l', ∀ qs ∈ box ps,
        hsNorm s (fun m : HeadIdx4 h =>
          (((∏ i : Fin 4, chebToQHCoeff hl (l i) (r i)) * (∏ j : Fin 4, chebToQHCoeff hl (l' j) (r' j)) *
            (∏ k : Fin 4, chebToQHCoeff hl (ps k) (qs k)) : ℝ) : ℂ) *
          ∑ n : HeadIdx4 h,
            ((∏ i : Fin 4, (pmAFactor hl hJ₀ τ b isA2 r r' qs i (m.val i) (n.val i) : ℂ)) -
             (∏ i : Fin 4, (nativeAFactor hl (τ * b) isA2 r r' qs i (m.val i) (n.val i) : ℂ))) * ξ n) ≤
        (4 * D_c * M_c ^ 3) * (τ * b) ^ (-(4 * s + 18 : ℤ)) * (coarseMeshDiam hl hJ₀ ^ 2 + τ⁻¹) *
          (∏ i : Fin 4, ((l i : ℝ) + 1) ^ (s + 6)) * (∏ j : Fin 4, ((l' j : ℝ) + 1) ^ (s + 5)) *
          (∏ k : Fin 4, ((ps k : ℝ) + 1) ^ (s + 3)) * hsNorm s ξ := by
      intro r hr r' hr' qs hqs
      rw [hsNorm_smul_complex, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul]
      have hc1 : |∏ i : Fin 4, chebToQHCoeff hl (l i) (r i)| ≤ 1 := by
        rw [Finset.abs_prod]; exact Finset.prod_le_one (fun _ _ => abs_nonneg _) fun i _ => chebToQHCoeff_abs_le_one hl (l i) (r i)
      have hc2 : |∏ j : Fin 4, chebToQHCoeff hl (l' j) (r' j)| ≤ 1 := by
        rw [Finset.abs_prod]; exact Finset.prod_le_one (fun _ _ => abs_nonneg _) fun j _ => chebToQHCoeff_abs_le_one hl (l' j) (r' j)
      have hc3 : |∏ k : Fin 4, chebToQHCoeff hl (ps k) (qs k)| ≤ 1 := by
        rw [Finset.abs_prod]; exact Finset.prod_le_one (fun _ _ => abs_nonneg _) fun k _ => chebToQHCoeff_abs_le_one hl (ps k) (qs k)
      let M4 (i : Fin 4) : ℝ := M_c * ((l i : ℝ) + 1) ^ (s + 6) * ((l' i : ℝ) + 1) ^ (s + 5) *
        (if i = aOutSlot isA2 then ((qs 1 : ℝ) + 1) ^ (s + 1) * ((qs 3 : ℝ) + 1) else ((aQMode isA2 qs i : ℝ) + 1) ^ (s + 2)) *
        (τ * b) ^ (-(s + 4 : ℤ))
      let D4 (i : Fin 4) : ℝ := D_c * ((l i : ℝ) + 1) ^ (s + 6) * ((l' i : ℝ) + 1) ^ (s + 5) *
        (if i = aOutSlot isA2 then ((qs 1 : ℝ) + 1) ^ (s + 3) * ((qs 3 : ℝ) + 1) ^ 3 else ((aQMode isA2 qs i : ℝ) + 1) ^ 3) *
        (τ * b) ^ (-(s + 6 : ℤ)) * (coarseMeshDiam hl hJ₀ ^ 2 + τ⁻¹)
      have hM4_nn : ∀ i, 0 ≤ M4 i := fun i => by
        dsimp only [M4]; have := zpow_nonneg hθpos.le (-(s + 4 : ℤ)); split_ifs <;> positivity
      have hD4_nn : ∀ i, 0 ≤ D4 i := fun i => by
        dsimp only [D4]; have := zpow_nonneg hθpos.le (-(s + 6 : ℤ)); split_ifs <;> positivity
      have hten := tensor4_sub_hs_op_bound s h
        (fun i j q => (pmAFactor hl hJ₀ τ b isA2 r r' qs i j q : ℂ))
        (fun i j q => (nativeAFactor hl (τ * b) isA2 r r' qs i j q : ℂ))
        M4 D4 hM4_nn hD4_nn
        (fun i => (h1d_schur l l' ps r r' qs hr hr' hqs i).1)
        (fun i => (h1d_schur l l' ps r r' qs hr hr' hqs i).2.1)
        (fun i => (h1d_schur l l' ps r r' qs hr hr' hqs i).2.2) ξ
      have hqle : ∀ k : Fin 4, ((qs k : ℝ) + 1) ≤ (ps k : ℝ) + 1 := fun k => by
        exact_mod_cast Nat.add_le_add_right (Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp hqs k))) 1
      have hsum4 := fiveVar_hsum4_le isA2 s l l' qs ps D_c M_c (τ * b) (coarseMeshDiam hl hJ₀ ^ 2 + τ⁻¹)
        hDc_pos.le hMc_pos.le hθpos (by positivity) hqle
      calc |∏ i, chebToQHCoeff hl (l i) (r i)| * |∏ j, chebToQHCoeff hl (l' j) (r' j)| *
            |∏ k, chebToQHCoeff hl (ps k) (qs k)| * hsNorm s _
          ≤ 1 * 1 * 1 * ((D4 0 * M4 1 * M4 2 * M4 3 + M4 0 * D4 1 * M4 2 * M4 3 +
              M4 0 * M4 1 * D4 2 * M4 3 + M4 0 * M4 1 * M4 2 * D4 3) * hsNorm s ξ) :=
            mul_le_mul (mul_le_mul (mul_le_mul hc1 hc2 (abs_nonneg _) zero_le_one) hc3 (abs_nonneg _) (by norm_num))
              hten (hsNorm_nonneg s _) (by norm_num)
        _ ≤ _ := by rw [one_mul, one_mul, one_mul]; exact mul_le_mul_of_nonneg_right hsum4 (hsNorm_nonneg s ξ)
    refine (mul_le_mul_of_nonneg_left ((hsNorm_sum_le s (box l) _).trans (Finset.sum_le_sum fun r hr =>
      (hsNorm_sum_le s (box l') _).trans (Finset.sum_le_sum fun r' hr' =>
        (hsNorm_sum_le s (box ps) _).trans (Finset.sum_le_sum fun qs hqs => hbox_op r hr r' hr' qs hqs)))) (abs_nonneg _)).trans ?_
    have hcard_box : ∀ q : Fin 4 → ℕ, ((box q).card : ℝ) = ∏ i : Fin 4, ((q i : ℝ) + 1) := fun q => by
      dsimp only [box]; rw [Fintype.card_piFinset]; push_cast
      exact Finset.prod_congr rfl fun i _ => by simp
    simp only [Finset.sum_const, nsmul_eq_mul, hcard_box]
    have hpl : (∏ i : Fin 4, ((l i : ℝ) + 1)) * (∏ i : Fin 4, ((l i : ℝ) + 1) ^ (s + 6)) ≤ ∏ i : Fin 4, ((l i : ℝ) + 1) ^ P_deg := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_le_prod (fun i _ => mul_nonneg (add_nonneg (Nat.cast_nonneg _) zero_le_one)
        (pow_nonneg (add_nonneg (Nat.cast_nonneg _) zero_le_one) _)) fun i _ => ?_
      rw [show ((l i : ℝ) + 1) * ((l i : ℝ) + 1) ^ (s + 6) = ((l i : ℝ) + 1) ^ (s + 7) by rw [mul_comm, ← pow_succ]]
      exact pow_le_pow_right₀ (le_add_of_nonneg_left (Nat.cast_nonneg _)) (by dsimp only [P_deg]; omega)
    have hpl' : (∏ j : Fin 4, ((l' j : ℝ) + 1)) * (∏ j : Fin 4, ((l' j : ℝ) + 1) ^ (s + 5)) ≤ ∏ j : Fin 4, ((l' j : ℝ) + 1) ^ P_deg := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_le_prod (fun j _ => mul_nonneg (add_nonneg (Nat.cast_nonneg _) zero_le_one)
        (pow_nonneg (add_nonneg (Nat.cast_nonneg _) zero_le_one) _)) fun j _ => ?_
      rw [show ((l' j : ℝ) + 1) * ((l' j : ℝ) + 1) ^ (s + 5) = ((l' j : ℝ) + 1) ^ (s + 6) by rw [mul_comm, ← pow_succ]]
      exact pow_le_pow_right₀ (le_add_of_nonneg_left (Nat.cast_nonneg _)) (by dsimp only [P_deg]; omega)
    have hps : (∏ k : Fin 4, ((ps k : ℝ) + 1)) * (∏ k : Fin 4, ((ps k : ℝ) + 1) ^ (s + 3)) = ∏ k : Fin 4, ((ps k : ℝ) + 1) ^ (s + 4) := by
      rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun k _ => by rw [mul_comm, ← pow_succ]
    have hθnn := zpow_nonneg hθpos.le (-(4 * s + 18 : ℤ)); have hξnn := hsNorm_nonneg s ξ
    have htail_nn : 0 ≤ coarseMeshDiam hl hJ₀ ^ 2 + τ⁻¹ := by positivity
    dsimp only [coeff3, B_t, maj3]; rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 16)]
    have hrearr1 : ∀ (c1 c2 c3 p1 p2 p3 A q1 q2 q3 x : ℝ),
        16 * (c1 * c2 * c3) * (p1 * (p2 * (p3 * (A * q1 * q2 * q3 * x)))) =
        (16 * A * x) * ((c1 * (p1 * q1)) * ((c2 * (p2 * q2)) * (c3 * (p3 * q3)))) := by intros; ring
    have hA_nn : 0 ≤ 16 * ((4 * D_c * M_c ^ 3) * (τ * b) ^ (-(4 * s + 18 : ℤ)) * (coarseMeshDiam hl hJ₀ ^ 2 + τ⁻¹)) * hsNorm s ξ :=
      mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hDc_pos.le) (pow_nonneg hMc_pos.le 3)) hθnn) htail_nn)) hξnn
    calc 16 * (|cG4.coeff l| * |cG4.coeff l'| * |cK4.coeff ps|) *
          ((∏ i, ((l i : ℝ) + 1)) * ((∏ j, ((l' j : ℝ) + 1)) * ((∏ k, ((ps k : ℝ) + 1)) *
            ((4 * D_c * M_c ^ 3) * (τ * b) ^ (-(4 * s + 18 : ℤ)) * (coarseMeshDiam hl hJ₀ ^ 2 + τ⁻¹) *
              (∏ i, ((l i : ℝ) + 1) ^ (s + 6)) * (∏ j, ((l' j : ℝ) + 1) ^ (s + 5)) *
              (∏ k, ((ps k : ℝ) + 1) ^ (s + 3)) * hsNorm s ξ))))
        = (16 * ((4 * D_c * M_c ^ 3) * (τ * b) ^ (-(4 * s + 18 : ℤ)) * (coarseMeshDiam hl hJ₀ ^ 2 + τ⁻¹)) * hsNorm s ξ) *
            ((|cG4.coeff l| * ((∏ i, ((l i : ℝ) + 1)) * (∏ i, ((l i : ℝ) + 1) ^ (s + 6)))) *
             ((|cG4.coeff l'| * ((∏ j, ((l' j : ℝ) + 1)) * (∏ j, ((l' j : ℝ) + 1) ^ (s + 5)))) *
              (|cK4.coeff ps| * ((∏ k, ((ps k : ℝ) + 1)) * (∏ k, ((ps k : ℝ) + 1) ^ (s + 3)))))) :=
          hrearr1 _ _ _ _ _ _
            ((4 * D_c * M_c ^ 3) * (τ * b) ^ (-(4 * s + 18 : ℤ)) * (coarseMeshDiam hl hJ₀ ^ 2 + τ⁻¹)) _ _ _ _
      _ ≤ (16 * (4 * D_c * M_c ^ 3) * (τ * b) ^ (-(4 * s + 18 : ℤ)) * (coarseMeshDiam hl hJ₀ ^ 2 + τ⁻¹) * hsNorm s ξ) *
            ((|cG4.coeff l| * ∏ i, ((l i : ℝ) + 1) ^ P_deg) *
             ((|cG4.coeff l'| * ∏ j, ((l' j : ℝ) + 1) ^ P_deg) *
              (|cK4.coeff ps| * ∏ k, ((ps k : ℝ) + 1) ^ (s + 4)))) := by
          rw [hps]
          have h1 : |cG4.coeff l| * ((∏ i, ((l i : ℝ) + 1)) * ∏ i, ((l i : ℝ) + 1) ^ (s + 6)) ≤
              |cG4.coeff l| * ∏ i, ((l i : ℝ) + 1) ^ P_deg := mul_le_mul_of_nonneg_left hpl (abs_nonneg _)
          have h2 : |cG4.coeff l'| * ((∏ j, ((l' j : ℝ) + 1)) * ∏ j, ((l' j : ℝ) + 1) ^ (s + 5)) ≤
              |cG4.coeff l'| * ∏ j, ((l' j : ℝ) + 1) ^ P_deg := mul_le_mul_of_nonneg_left hpl' (abs_nonneg _)
          have h3_nn : 0 ≤ |cK4.coeff ps| * ∏ k, ((ps k : ℝ) + 1) ^ (s + 4) :=
            mul_nonneg (abs_nonneg _) (Finset.prod_nonneg fun _ _ => pow_nonneg (add_nonneg (Nat.cast_nonneg _) zero_le_one) _)
          have h23 := mul_le_mul_of_nonneg_right h2 h3_nn
          have h23_nn : 0 ≤ (|cG4.coeff l'| * ((∏ j, ((l' j : ℝ) + 1)) * ∏ j, ((l' j : ℝ) + 1) ^ (s + 5))) *
              (|cK4.coeff ps| * ∏ k, ((ps k : ℝ) + 1) ^ (s + 4)) :=
            mul_nonneg (mul_nonneg (abs_nonneg _) (mul_nonneg
              (Finset.prod_nonneg fun _ _ => add_nonneg (Nat.cast_nonneg _) zero_le_one)
              (Finset.prod_nonneg fun _ _ => pow_nonneg (add_nonneg (Nat.cast_nonneg _) zero_le_one) _))) h3_nn
          have h1_nn : 0 ≤ |cG4.coeff l| * ∏ i, ((l i : ℝ) + 1) ^ P_deg :=
            mul_nonneg (abs_nonneg _) (Finset.prod_nonneg fun _ _ => pow_nonneg (add_nonneg (Nat.cast_nonneg _) zero_le_one) _)
          have hstep := mul_le_mul_of_nonneg_left (mul_le_mul h1 h23 h23_nn h1_nn) hA_nn
          simpa only [mul_assoc] using hstep
  -- Show entrywise `M5_cont m n - M_nat m n = ∑' t, (termDiff t m n : ℂ)` and `Summable (fun t => (termDiff t m n : ℂ))`!
  have htermDiff_entry_le : ∀ m n : HeadIdx4 h,
      let C_ent := 16 * (4 * D_c * M_c ^ 3) * (τ * b) ^ (-(4 * s + 18 : ℤ)) * (coarseMeshDiam hl hJ₀ ^ 2 + τ⁻¹) *
        stdWeight s n.val
      ∀ t, ‖(termDiff t m n : ℂ)‖ ≤ C_ent * maj3 t := by
    intro m n C_ent t
    -- Test `htermDiff_op t` on `ξ_n = Pi.single n 1`? Better: direct entry bound from `h1d_schur`!
    -- Even faster: just test `termDiff t m n` directly via `h1d_schur`? No, we only need `Summable` of `termDiff t m n`!
    -- Wait: `(termDiff t m n : ℂ)` is the `m`-th coordinate of `∑ n', (termDiff t m n' : ℂ) * Pi.single n 1 n'`!
    -- Wait: `htermDiff_op` used `ξ`, not `Pi.single n 1`! Let's bound `|termDiff t m n|` directly in 10 lines from `h1d_schur`!
    rcases t with ⟨l, l', ps⟩
    have h1d_pt : ∀ (r r' qs : Fin 4 → ℕ), r ∈ box l → r' ∈ box l' → qs ∈ box ps → ∀ i : Fin 4,
        let qi := aQMode isA2 qs i
        let bi_M : ℝ := M_c * ((l i : ℝ) + 1) ^ (s + 6) * ((l' i : ℝ) + 1) ^ (s + 5) *
          (if i = aOutSlot isA2 then ((qs 1 : ℝ) + 1) ^ (s + 1) * ((qs 3 : ℝ) + 1) else ((qi : ℝ) + 1) ^ (s + 2)) *
          (τ * b) ^ (-(s + 4 : ℤ))
        let bi_D : ℝ := D_c * ((l i : ℝ) + 1) ^ (s + 6) * ((l' i : ℝ) + 1) ^ (s + 5) *
          (if i = aOutSlot isA2 then ((qs 1 : ℝ) + 1) ^ (s + 3) * ((qs 3 : ℝ) + 1) ^ 3 else ((qi : ℝ) + 1) ^ 3) *
          (τ * b) ^ (-(s + 6 : ℤ)) * (coarseMeshDiam hl hJ₀ ^ 2 + τ⁻¹)
        |pmAFactor hl hJ₀ τ b isA2 r r' qs i (m.val i) (n.val i)| ≤ ((n.val i : ℝ) + 1) ^ s * bi_M ∧
        |nativeAFactor hl (τ * b) isA2 r r' qs i (m.val i) (n.val i)| ≤ ((n.val i : ℝ) + 1) ^ s * bi_M ∧
        |pmAFactor hl hJ₀ τ b isA2 r r' qs i (m.val i) (n.val i) -
         nativeAFactor hl (τ * b) isA2 r r' qs i (m.val i) (n.val i)| ≤ ((n.val i : ℝ) + 1) ^ s * bi_D := by
      intro r r' qs hr hr' hqs i qi bi_M bi_D
      have hs_i := h1d_schur l l' ps r r' qs hr hr' hqs i
      have hm_lt : m.val i < h + 1 := Nat.lt_succ_of_le ((Finset.single_le_sum (f := fun j => m.val j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans (by simpa [Fin.sum_univ_four] using mem_headIdx4Finset_iff.mp m.property))
      have hn_lt : n.val i < h + 1 := Nat.lt_succ_of_le ((Finset.single_le_sum (f := fun j => n.val j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans (by simpa [Fin.sum_univ_four] using mem_headIdx4Finset_iff.mp n.property))
      let jm : Fin (h + 1) := ⟨m.val i, hm_lt⟩
      let qn : Fin (h + 1) := ⟨n.val i, hn_lt⟩
      have hsingle : ∀ (f : ℕ → ℕ → ℂ) (B : ℝ),
          (∑ q : Fin (h + 1), (((jm.val : ℝ) + 1) ^ s / ((q.val : ℝ) + 1) ^ s) * ‖f jm.val q.val‖ ≤ B) →
          ‖f (m.val i) (n.val i)‖ ≤ ((n.val i : ℝ) + 1) ^ s * B := fun f B hB => by
        have h1 : (((jm.val : ℝ) + 1) ^ s / ((qn.val : ℝ) + 1) ^ s) * ‖f jm.val qn.val‖ ≤ B :=
          (Finset.single_le_sum (fun q _ => by positivity) (Finset.mem_univ qn)).trans hB
        have hjm1 : (1 : ℝ) ≤ ((m.val i : ℝ) + 1) ^ s := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) (m.val i)])
        have hqn_pos : (0 : ℝ) < ((n.val i : ℝ) + 1) ^ s := by positivity
        have h2 : (1 / ((n.val i : ℝ) + 1) ^ s) * ‖f (m.val i) (n.val i)‖ ≤ B :=
          (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hjm1 hqn_pos.le) (norm_nonneg _)).trans h1
        rw [one_div, inv_mul_le_iff₀ hqn_pos] at h2; exact h2
      refine ⟨?_, ?_, ?_⟩
      · have h := hsingle (fun j q => (pmAFactor hl hJ₀ τ b isA2 r r' qs i j q : ℂ)) _ (hs_i.1.1 jm)
        dsimp only at h; rw [Complex.norm_real, Real.norm_eq_abs] at h; exact h
      · have h := hsingle (fun j q => (nativeAFactor hl (τ * b) isA2 r r' qs i j q : ℂ)) _ (hs_i.2.1.1 jm)
        dsimp only at h; rw [Complex.norm_real, Real.norm_eq_abs] at h; exact h
      · have h := hsingle (fun j q => (pmAFactor hl hJ₀ τ b isA2 r r' qs i j q : ℂ) -
            (nativeAFactor hl (τ * b) isA2 r r' qs i j q : ℂ)) _ (hs_i.2.2.1 jm)
        dsimp only at h; rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h; exact h
    rw [Complex.norm_real, Real.norm_eq_abs]; dsimp only [termDiff]
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 16)]
    have hbox_pt : |∑ r ∈ box l, ∑ r' ∈ box l', ∑ qs ∈ box ps,
        (∏ i : Fin 4, chebToQHCoeff hl (l i) (r i)) * (∏ j : Fin 4, chebToQHCoeff hl (l' j) (r' j)) *
        (∏ k : Fin 4, chebToQHCoeff hl (ps k) (qs k)) *
        ((∏ i : Fin 4, pmAFactor hl hJ₀ τ b isA2 r r' qs i (m.val i) (n.val i)) -
         (∏ i : Fin 4, nativeAFactor hl (τ * b) isA2 r r' qs i (m.val i) (n.val i)))| ≤
        (∏ i : Fin 4, ((l i : ℝ) + 1)) * (∏ j : Fin 4, ((l' j : ℝ) + 1)) * (∏ k : Fin 4, ((ps k : ℝ) + 1)) *
        ((4 * D_c * M_c ^ 3) * (τ * b) ^ (-(4 * s + 18 : ℤ)) * (coarseMeshDiam hl hJ₀ ^ 2 + τ⁻¹) * stdWeight s n.val *
          (∏ i : Fin 4, ((l i : ℝ) + 1) ^ (s + 6)) * (∏ j : Fin 4, ((l' j : ℝ) + 1) ^ (s + 5)) *
          (∏ k : Fin 4, ((ps k : ℝ) + 1) ^ (s + 3))) := by
      have hcard_box : ∀ q : Fin 4 → ℕ, ((box q).card : ℝ) = ∏ i : Fin 4, ((q i : ℝ) + 1) := fun q => by
        dsimp only [box]; rw [Fintype.card_piFinset]; push_cast; exact Finset.prod_congr rfl fun i _ => by simp
      let B_pt : ℝ := (4 * D_c * M_c ^ 3) * (τ * b) ^ (-(4 * s + 18 : ℤ)) * (coarseMeshDiam hl hJ₀ ^ 2 + τ⁻¹) *
        stdWeight s n.val * (∏ i : Fin 4, ((l i : ℝ) + 1) ^ (s + 6)) *
        (∏ j : Fin 4, ((l' j : ℝ) + 1) ^ (s + 5)) * (∏ k : Fin 4, ((ps k : ℝ) + 1) ^ (s + 3))
      have hpt : ∀ r ∈ box l, ∀ r' ∈ box l', ∀ qs ∈ box ps,
          |(∏ i : Fin 4, chebToQHCoeff hl (l i) (r i)) * (∏ j : Fin 4, chebToQHCoeff hl (l' j) (r' j)) *
            (∏ k : Fin 4, chebToQHCoeff hl (ps k) (qs k)) *
            ((∏ i : Fin 4, pmAFactor hl hJ₀ τ b isA2 r r' qs i (m.val i) (n.val i)) -
             (∏ i : Fin 4, nativeAFactor hl (τ * b) isA2 r r' qs i (m.val i) (n.val i)))| ≤ B_pt := by
        intro r hr r' hr' qs hqs
        rw [abs_mul, abs_mul, abs_mul]
        have hc1 : |∏ i : Fin 4, chebToQHCoeff hl (l i) (r i)| ≤ 1 := by
          rw [Finset.abs_prod]; exact Finset.prod_le_one (fun _ _ => abs_nonneg _) fun i _ => chebToQHCoeff_abs_le_one hl (l i) (r i)
        have hc2 : |∏ j : Fin 4, chebToQHCoeff hl (l' j) (r' j)| ≤ 1 := by
          rw [Finset.abs_prod]; exact Finset.prod_le_one (fun _ _ => abs_nonneg _) fun j _ => chebToQHCoeff_abs_le_one hl (l' j) (r' j)
        have hc3 : |∏ k : Fin 4, chebToQHCoeff hl (ps k) (qs k)| ≤ 1 := by
          rw [Finset.abs_prod]; exact Finset.prod_le_one (fun _ _ => abs_nonneg _) fun k _ => chebToQHCoeff_abs_le_one hl (ps k) (qs k)
        let A4 (i : Fin 4) : ℝ := pmAFactor hl hJ₀ τ b isA2 r r' qs i (m.val i) (n.val i)
        let B4 (i : Fin 4) : ℝ := nativeAFactor hl (τ * b) isA2 r r' qs i (m.val i) (n.val i)
        let M4 (i : Fin 4) : ℝ := M_c * ((l i : ℝ) + 1) ^ (s + 6) * ((l' i : ℝ) + 1) ^ (s + 5) *
          (if i = aOutSlot isA2 then ((qs 1 : ℝ) + 1) ^ (s + 1) * ((qs 3 : ℝ) + 1) else ((aQMode isA2 qs i : ℝ) + 1) ^ (s + 2)) *
          (τ * b) ^ (-(s + 4 : ℤ))
        let D4 (i : Fin 4) : ℝ := D_c * ((l i : ℝ) + 1) ^ (s + 6) * ((l' i : ℝ) + 1) ^ (s + 5) *
          (if i = aOutSlot isA2 then ((qs 1 : ℝ) + 1) ^ (s + 3) * ((qs 3 : ℝ) + 1) ^ 3 else ((aQMode isA2 qs i : ℝ) + 1) ^ 3) *
          (τ * b) ^ (-(s + 6 : ℤ)) * (coarseMeshDiam hl hJ₀ ^ 2 + τ⁻¹)
        have htel4 : |(∏ i : Fin 4, A4 i) - (∏ i : Fin 4, B4 i)| ≤
            stdWeight s n.val * (D4 0 * M4 1 * M4 2 * M4 3 + M4 0 * D4 1 * M4 2 * M4 3 +
              M4 0 * M4 1 * D4 2 * M4 3 + M4 0 * M4 1 * M4 2 * D4 3) := by
          rw [Fin.prod_univ_four, Fin.prod_univ_four]
          have heq : A4 0 * A4 1 * A4 2 * A4 3 - B4 0 * B4 1 * B4 2 * B4 3 =
              (A4 0 - B4 0) * A4 1 * A4 2 * A4 3 + B4 0 * (A4 1 - B4 1) * A4 2 * A4 3 +
              B4 0 * B4 1 * (A4 2 - B4 2) * A4 3 + B4 0 * B4 1 * B4 2 * (A4 3 - B4 3) := by ring
          rw [heq]
          have htri : ∀ x₁ x₂ x₃ x₄ : ℝ, |x₁ + x₂ + x₃ + x₄| ≤ |x₁| + |x₂| + |x₃| + |x₄| := fun x₁ x₂ x₃ x₄ =>
            (abs_add_le _ _).trans (by linarith [abs_add_le (x₁ + x₂) x₃, abs_add_le x₁ x₂])
          have h0 := h1d_pt r r' qs hr hr' hqs 0; have h1 := h1d_pt r r' qs hr hr' hqs 1
          have h2 := h1d_pt r r' qs hr hr' hqs 2; have h3 := h1d_pt r r' qs hr hr' hqs 3
          have hw : stdWeight s n.val = ((n.val 0 : ℝ) + 1) ^ s * ((n.val 1 : ℝ) + 1) ^ s *
              ((n.val 2 : ℝ) + 1) ^ s * ((n.val 3 : ℝ) + 1) ^ s := by
            unfold stdWeight; rw [Fin.prod_univ_four]
          have hm4 : ∀ a b c d a' b' c' d' : ℝ, |a| ≤ a' → |b| ≤ b' → |c| ≤ c' → |d| ≤ d' →
              |a * b * c * d| ≤ a' * b' * c' * d' := fun a b c d a' b' c' d' ha hb hc hd => by
            have ha' := (abs_nonneg a).trans ha; have hb' := (abs_nonneg b).trans hb; have hc' := (abs_nonneg c).trans hc
            simp only [abs_mul]
            exact mul_le_mul (mul_le_mul (mul_le_mul ha hb (abs_nonneg _) ha') hc (abs_nonneg _) (mul_nonneg ha' hb'))
              hd (abs_nonneg _) (mul_nonneg (mul_nonneg ha' hb') hc')
          have hfac4 : ∀ (w0 w1 w2 w3 x0 x1 x2 x3 : ℝ),
              (w0 * x0) * (w1 * x1) * (w2 * x2) * (w3 * x3) =
              (w0 * w1 * w2 * w3) * (x0 * x1 * x2 * x3) := by intros; ring
          have t0 := (hm4 _ _ _ _ _ _ _ _ h0.2.2 h1.1 h2.1 h3.1).trans_eq (hfac4 _ _ _ _ _ _ _ _)
          have t1 := (hm4 _ _ _ _ _ _ _ _ h0.2.1 h1.2.2 h2.1 h3.1).trans_eq (hfac4 _ _ _ _ _ _ _ _)
          have t2 := (hm4 _ _ _ _ _ _ _ _ h0.2.1 h1.2.1 h2.2.2 h3.1).trans_eq (hfac4 _ _ _ _ _ _ _ _)
          have t3 := (hm4 _ _ _ _ _ _ _ _ h0.2.1 h1.2.1 h2.2.1 h3.2.2).trans_eq (hfac4 _ _ _ _ _ _ _ _)
          refine (htri _ _ _ _).trans ?_
          rw [hw]
          have hadd4 := add_le_add (add_le_add (add_le_add t0 t1) t2) t3
          dsimp only [D4, M4]
          exact hadd4.trans_eq (by simp only [← mul_add])
        have hqle : ∀ k : Fin 4, ((qs k : ℝ) + 1) ≤ (ps k : ℝ) + 1 := fun k => by
          exact_mod_cast Nat.add_le_add_right (Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp hqs k))) 1
        have hsum4 := fiveVar_hsum4_le isA2 s l l' qs ps D_c M_c (τ * b) (coarseMeshDiam hl hJ₀ ^ 2 + τ⁻¹)
          hDc_pos.le hMc_pos.le hθpos (by positivity) hqle
        have h123 : |∏ i : Fin 4, chebToQHCoeff hl (l i) (r i)| * |∏ j : Fin 4, chebToQHCoeff hl (l' j) (r' j)| *
            |∏ k : Fin 4, chebToQHCoeff hl (ps k) (qs k)| ≤ 1 :=
          (mul_le_mul (mul_le_mul hc1 hc2 (abs_nonneg _) zero_le_one) hc3 (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
        have hstep1 := (mul_le_mul h123 htel4 (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
        have hre_pt : ∀ (w A p1 p2 p3 : ℝ), w * (A * p1 * p2 * p3) = A * w * p1 * p2 * p3 := by intros; ring
        exact hstep1.trans ((mul_le_mul_of_nonneg_left hsum4 (stdWeight_pos s n.val).le).trans_eq
          (hre_pt _ _ _ _ _))
      have hsum_le : |∑ r ∈ box l, ∑ r' ∈ box l', ∑ qs ∈ box ps,
          (∏ i : Fin 4, chebToQHCoeff hl (l i) (r i)) * (∏ j : Fin 4, chebToQHCoeff hl (l' j) (r' j)) *
          (∏ k : Fin 4, chebToQHCoeff hl (ps k) (qs k)) *
          ((∏ i : Fin 4, pmAFactor hl hJ₀ τ b isA2 r r' qs i (m.val i) (n.val i)) -
           (∏ i : Fin 4, nativeAFactor hl (τ * b) isA2 r r' qs i (m.val i) (n.val i)))| ≤
          ∑ _r ∈ box l, ∑ _r' ∈ box l', ∑ _qs ∈ box ps, B_pt :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r hr =>
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r' hr' =>
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun qs hqs => hpt r hr r' hr' qs hqs)))
      exact hsum_le.trans_eq (by simp only [Finset.sum_const, nsmul_eq_mul, hcard_box]; dsimp only [B_pt]; simp only [mul_assoc])
    have hpl : (∏ i : Fin 4, ((l i : ℝ) + 1)) * (∏ i : Fin 4, ((l i : ℝ) + 1) ^ (s + 6)) ≤ ∏ i : Fin 4, ((l i : ℝ) + 1) ^ P_deg := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_le_prod (fun i _ => mul_nonneg (add_nonneg (Nat.cast_nonneg _) zero_le_one)
        (pow_nonneg (add_nonneg (Nat.cast_nonneg _) zero_le_one) _)) fun i _ => ?_
      rw [show ((l i : ℝ) + 1) * ((l i : ℝ) + 1) ^ (s + 6) = ((l i : ℝ) + 1) ^ (s + 7) by rw [mul_comm, ← pow_succ]]
      exact pow_le_pow_right₀ (le_add_of_nonneg_left (Nat.cast_nonneg _)) (by dsimp only [P_deg]; omega)
    have hpl' : (∏ j : Fin 4, ((l' j : ℝ) + 1)) * (∏ j : Fin 4, ((l' j : ℝ) + 1) ^ (s + 5)) ≤ ∏ j : Fin 4, ((l' j : ℝ) + 1) ^ P_deg := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_le_prod (fun j _ => mul_nonneg (add_nonneg (Nat.cast_nonneg _) zero_le_one)
        (pow_nonneg (add_nonneg (Nat.cast_nonneg _) zero_le_one) _)) fun j _ => ?_
      rw [show ((l' j : ℝ) + 1) * ((l' j : ℝ) + 1) ^ (s + 5) = ((l' j : ℝ) + 1) ^ (s + 6) by rw [mul_comm, ← pow_succ]]
      exact pow_le_pow_right₀ (le_add_of_nonneg_left (Nat.cast_nonneg _)) (by dsimp only [P_deg]; omega)
    have hps : (∏ k : Fin 4, ((ps k : ℝ) + 1)) * (∏ k : Fin 4, ((ps k : ℝ) + 1) ^ (s + 3)) = ∏ k : Fin 4, ((ps k : ℝ) + 1) ^ (s + 4) := by
      rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun k _ => by rw [mul_comm, ← pow_succ]
    have hθnn := zpow_nonneg hθpos.le (-(4 * s + 18 : ℤ))
    have htail_nn : 0 ≤ coarseMeshDiam hl hJ₀ ^ 2 + τ⁻¹ := by positivity
    have hwnn : 0 ≤ stdWeight s n.val := (stdWeight_pos s n.val).le
    have hA2_nn : 0 ≤ 16 * ((4 * D_c * M_c ^ 3) * (τ * b) ^ (-(4 * s + 18 : ℤ)) * (coarseMeshDiam hl hJ₀ ^ 2 + τ⁻¹) * stdWeight s n.val) :=
      mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hDc_pos.le) (pow_nonneg hMc_pos.le 3)) hθnn) htail_nn) hwnn)
    refine (mul_le_mul_of_nonneg_left hbox_pt (mul_nonneg (by norm_num) (abs_nonneg _))).trans ?_
    dsimp only [coeff3, C_ent, maj3]; rw [abs_mul, abs_mul]
    have hrearr2 : ∀ (c1 c2 c3 p1 p2 p3 A q1 q2 q3 : ℝ),
        16 * (c1 * c2 * c3) * (p1 * p2 * p3 * (A * q1 * q2 * q3)) =
        (16 * A) * ((c1 * (p1 * q1)) * ((c2 * (p2 * q2)) * (c3 * (p3 * q3)))) := by intros; ring
    have heq2 := hrearr2 |cG4.coeff l| |cG4.coeff l'| |cK4.coeff ps|
      (∏ i : Fin 4, ((l i : ℝ) + 1)) (∏ j : Fin 4, ((l' j : ℝ) + 1)) (∏ k : Fin 4, ((ps k : ℝ) + 1))
      ((4 * D_c * M_c ^ 3) * (τ * b) ^ (-(4 * s + 18 : ℤ)) * (coarseMeshDiam hl hJ₀ ^ 2 + τ⁻¹) * stdWeight s n.val)
      (∏ i : Fin 4, ((l i : ℝ) + 1) ^ (s + 6)) (∏ j : Fin 4, ((l' j : ℝ) + 1) ^ (s + 5))
      (∏ k : Fin 4, ((ps k : ℝ) + 1) ^ (s + 3))
    rw [heq2, hps]
    have h1 := mul_le_mul_of_nonneg_left hpl (abs_nonneg (cG4.coeff l))
    have h2 := mul_le_mul_of_nonneg_left hpl' (abs_nonneg (cG4.coeff l'))
    have h3_nn : 0 ≤ |cK4.coeff ps| * ∏ k : Fin 4, ((ps k : ℝ) + 1) ^ (s + 4) :=
      mul_nonneg (abs_nonneg _) (Finset.prod_nonneg fun _ _ => pow_nonneg (add_nonneg (Nat.cast_nonneg _) zero_le_one) _)
    have h23 := mul_le_mul_of_nonneg_right h2 h3_nn
    have h23_nn : 0 ≤ (|cG4.coeff l'| * ((∏ j : Fin 4, ((l' j : ℝ) + 1)) * ∏ j : Fin 4, ((l' j : ℝ) + 1) ^ (s + 5))) *
        (|cK4.coeff ps| * ∏ k : Fin 4, ((ps k : ℝ) + 1) ^ (s + 4)) :=
      mul_nonneg (mul_nonneg (abs_nonneg _) (mul_nonneg
        (Finset.prod_nonneg fun _ _ => add_nonneg (Nat.cast_nonneg _) zero_le_one)
        (Finset.prod_nonneg fun _ _ => pow_nonneg (add_nonneg (Nat.cast_nonneg _) zero_le_one) _))) h3_nn
    have h1_nn : 0 ≤ |cG4.coeff l| * ∏ i : Fin 4, ((l i : ℝ) + 1) ^ P_deg :=
      mul_nonneg (abs_nonneg _) (Finset.prod_nonneg fun _ _ => pow_nonneg (add_nonneg (Nat.cast_nonneg _) zero_le_one) _)
    exact (mul_le_mul_of_nonneg_left (mul_le_mul h1 h23 h23_nn h1_nn) hA2_nn).trans_eq (by simp only [mul_assoc])
  -- Entrywise exact identity `M5_cont m n - M_nat m n = ∑' t, (termDiff t m n : ℂ)`!
  have hentry_eq : ∀ m n : HeadIdx4 h,
      M5_cont m n - M_nat m n = ∑' t : (Fin 4 → ℕ) × (Fin 4 → ℕ) × (Fin 4 → ℕ), (termDiff t m n : ℂ) := by
    intro m n
    let termPM (t : (Fin 4 → ℕ) × (Fin 4 → ℕ) × (Fin 4 → ℕ)) : ℝ :=
      16 * coeff3 t * ∑ r ∈ box t.1, ∑ r' ∈ box t.2.1, ∑ qs ∈ box t.2.2,
        (∏ i : Fin 4, chebToQHCoeff hl (t.1 i) (r i)) *
        (∏ j : Fin 4, chebToQHCoeff hl (t.2.1 j) (r' j)) *
        (∏ k : Fin 4, chebToQHCoeff hl (t.2.2 k) (qs k)) *
        ∏ i : Fin 4, pmAFactor hl hJ₀ τ b isA2 r r' qs i (m.val i) (n.val i)
    let termNat (t : (Fin 4 → ℕ) × (Fin 4 → ℕ) × (Fin 4 → ℕ)) : ℝ :=
      16 * coeff3 t * ∑ r ∈ box t.1, ∑ r' ∈ box t.2.1, ∑ qs ∈ box t.2.2,
        (∏ i : Fin 4, chebToQHCoeff hl (t.1 i) (r i)) *
        (∏ j : Fin 4, chebToQHCoeff hl (t.2.1 j) (r' j)) *
        (∏ k : Fin 4, chebToQHCoeff hl (t.2.2 k) (qs k)) *
        ∏ i : Fin 4, nativeAFactor hl (τ * b) isA2 r r' qs i (m.val i) (n.val i)
    have hMnat_eq : M_nat m n = ((∑' t, termNat t : ℝ) : ℂ) := by
      have h0 := nativeMatA_eq_tsum hl isA2 hθpos.le h m n
      dsimp only [M_nat]
      have h16 : (if isA2 then nativeMatA2 hl h (τ * b) m n else nativeMatA1 hl h (τ * b) m n) =
          16 * ∫ x₀, ∫ x₁, ∫ x₂, ∫ x₃, ∫ y,
            fullDressedBasis4 lam m.val x₀ x₁ x₂ x₃ *
            fullDressedBasis4 lam n.val x₀ (if isA2 then x₁ else y) (if isA2 then y else x₂) x₃ *
            nativeK4Theta hl (τ * b) (if isA2 then ![x₁, x₂, x₃, y] else ![x₀, x₁, x₂, y])
            ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ) := by
        cases isA2 <;> simp [nativeMatA1, nativeMatA2]
      rw [show (if isA2 then (nativeMatA2 hl h (τ * b) m n : ℂ) else (nativeMatA1 hl h (τ * b) m n : ℂ)) =
            ((if isA2 then nativeMatA2 hl h (τ * b) m n else nativeMatA1 hl h (τ * b) m n : ℝ) : ℂ) by cases isA2 <;> rfl,
          h16, h0, ← tsum_mul_left]
      congr 1; exact tsum_congr fun ⟨l, l', ps⟩ => by dsimp only [termNat, coeff3]; ring
    have hsum_tNat : Summable termNat := by
      -- Bounded by `16 * M_c^4 * (τ*b)^{-(4*s+16)} * stdWeight s n.val * maj3 t` via `h1d_schur`!
      refine Summable.of_norm_bounded (hsum_maj3.mul_left
        (16 * M_c ^ 4 * (τ * b) ^ (-(4 * s + 16 : ℤ)) * stdWeight s n.val)) fun ⟨l, l', ps⟩ => ?_
      rw [Real.norm_eq_abs]; dsimp only [termNat]; rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 16)]
      have hcard_box : ∀ q : Fin 4 → ℕ, ((box q).card : ℝ) = ∏ i : Fin 4, ((q i : ℝ) + 1) := fun q => by
        dsimp only [box]; rw [Fintype.card_piFinset]; push_cast; exact Finset.prod_congr rfl fun i _ => by simp
      have hbox_nat : |∑ r ∈ box l, ∑ r' ∈ box l', ∑ qs ∈ box ps,
          (∏ i : Fin 4, chebToQHCoeff hl (l i) (r i)) * (∏ j : Fin 4, chebToQHCoeff hl (l' j) (r' j)) *
          (∏ k : Fin 4, chebToQHCoeff hl (ps k) (qs k)) *
          ∏ i : Fin 4, nativeAFactor hl (τ * b) isA2 r r' qs i (m.val i) (n.val i)| ≤
          (∏ i : Fin 4, ((l i : ℝ) + 1)) * (∏ j : Fin 4, ((l' j : ℝ) + 1)) * (∏ k : Fin 4, ((ps k : ℝ) + 1)) *
          (M_c ^ 4 * (τ * b) ^ (-(4 * s + 16 : ℤ)) * stdWeight s n.val *
            (∏ i : Fin 4, ((l i : ℝ) + 1) ^ (s + 6)) * (∏ j : Fin 4, ((l' j : ℝ) + 1) ^ (s + 5)) *
            (∏ k : Fin 4, ((ps k : ℝ) + 1) ^ (s + 3))) := by
        let B_nat : ℝ := M_c ^ 4 * (τ * b) ^ (-(4 * s + 16 : ℤ)) * stdWeight s n.val *
          (∏ i : Fin 4, ((l i : ℝ) + 1) ^ (s + 6)) * (∏ j : Fin 4, ((l' j : ℝ) + 1) ^ (s + 5)) *
          (∏ k : Fin 4, ((ps k : ℝ) + 1) ^ (s + 3))
        have hpt : ∀ r ∈ box l, ∀ r' ∈ box l', ∀ qs ∈ box ps,
            |(∏ i : Fin 4, chebToQHCoeff hl (l i) (r i)) * (∏ j : Fin 4, chebToQHCoeff hl (l' j) (r' j)) *
              (∏ k : Fin 4, chebToQHCoeff hl (ps k) (qs k)) *
              ∏ i : Fin 4, nativeAFactor hl (τ * b) isA2 r r' qs i (m.val i) (n.val i)| ≤ B_nat := by
          intro r hr r' hr' qs hqs
          rw [abs_mul, abs_mul, abs_mul]
          have hc1 : |∏ i : Fin 4, chebToQHCoeff hl (l i) (r i)| ≤ 1 := by
            rw [Finset.abs_prod]; exact Finset.prod_le_one (fun _ _ => abs_nonneg _) fun i _ => chebToQHCoeff_abs_le_one hl (l i) (r i)
          have hc2 : |∏ j : Fin 4, chebToQHCoeff hl (l' j) (r' j)| ≤ 1 := by
            rw [Finset.abs_prod]; exact Finset.prod_le_one (fun _ _ => abs_nonneg _) fun j _ => chebToQHCoeff_abs_le_one hl (l' j) (r' j)
          have hc3 : |∏ k : Fin 4, chebToQHCoeff hl (ps k) (qs k)| ≤ 1 := by
            rw [Finset.abs_prod]; exact Finset.prod_le_one (fun _ _ => abs_nonneg _) fun k _ => chebToQHCoeff_abs_le_one hl (ps k) (qs k)
          let M4 (i : Fin 4) : ℝ := M_c * ((l i : ℝ) + 1) ^ (s + 6) * ((l' i : ℝ) + 1) ^ (s + 5) *
            (if i = aOutSlot isA2 then ((qs 1 : ℝ) + 1) ^ (s + 1) * ((qs 3 : ℝ) + 1) else ((aQMode isA2 qs i : ℝ) + 1) ^ (s + 2)) *
            (τ * b) ^ (-(s + 4 : ℤ))
          have hfac : (∏ i : Fin 4, |nativeAFactor hl (τ * b) isA2 r r' qs i (m.val i) (n.val i)|) ≤
              stdWeight s n.val * ∏ i : Fin 4, M4 i := by
            unfold stdWeight; rw [← Finset.prod_mul_distrib]
            refine Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun i _ => ?_
            have hs_i := (h1d_schur l l' ps r r' qs hr hr' hqs i).2.1.1
            have hm_lt : m.val i < h + 1 := Nat.lt_succ_of_le ((Finset.single_le_sum (f := fun j => m.val j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans (by simpa [Fin.sum_univ_four] using mem_headIdx4Finset_iff.mp m.property))
            have hn_lt : n.val i < h + 1 := Nat.lt_succ_of_le ((Finset.single_le_sum (f := fun j => n.val j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans (by simpa [Fin.sum_univ_four] using mem_headIdx4Finset_iff.mp n.property))
            have h1 : ((((m.val i : ℝ) + 1) ^ s / ((n.val i : ℝ) + 1) ^ s) *
                |nativeAFactor hl (τ * b) isA2 r r' qs i (m.val i) (n.val i)|) ≤ M4 i := by
              have h0 := (Finset.single_le_sum (fun q _ => by positivity) (Finset.mem_univ ⟨n.val i, hn_lt⟩)).trans (hs_i ⟨m.val i, hm_lt⟩)
              dsimp only at h0; rw [Complex.norm_real, Real.norm_eq_abs] at h0; exact h0
            have hjm1 : (1 : ℝ) ≤ ((m.val i : ℝ) + 1) ^ s := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) (m.val i)])
            have hqn_pos : (0 : ℝ) < ((n.val i : ℝ) + 1) ^ s := by positivity
            have h2 : (1 / ((n.val i : ℝ) + 1) ^ s) * |nativeAFactor hl (τ * b) isA2 r r' qs i (m.val i) (n.val i)| ≤ M4 i :=
              (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hjm1 hqn_pos.le) (abs_nonneg _)).trans h1
            rw [one_div, inv_mul_le_iff₀ hqn_pos] at h2; exact h2
          have hM4_prod := fiveVar_hM4_prod_le isA2 s l l' qs ps M_c (τ * b) hMc_pos.le hθpos fun k => by
            exact_mod_cast Nat.add_le_add_right (Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp hqs k))) 1
          have h123 : |∏ i : Fin 4, chebToQHCoeff hl (l i) (r i)| * |∏ j : Fin 4, chebToQHCoeff hl (l' j) (r' j)| *
              |∏ k : Fin 4, chebToQHCoeff hl (ps k) (qs k)| ≤ 1 :=
            (mul_le_mul (mul_le_mul hc1 hc2 (abs_nonneg _) zero_le_one) hc3 (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
          have hfac' : |∏ i : Fin 4, nativeAFactor hl (τ * b) isA2 r r' qs i (m.val i) (n.val i)| ≤
              stdWeight s n.val * ∏ i : Fin 4, M4 i := by rwa [Finset.abs_prod]
          have hstep1 := (mul_le_mul h123 hfac' (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
          have hre_nat : ∀ (w A p1 p2 p3 : ℝ), w * (A * p1 * p2 * p3) = A * w * p1 * p2 * p3 := by intros; ring
          exact hstep1.trans ((mul_le_mul_of_nonneg_left hM4_prod (stdWeight_pos s n.val).le).trans_eq (hre_nat _ _ _ _ _))
        have hsum_le : |∑ r ∈ box l, ∑ r' ∈ box l', ∑ qs ∈ box ps,
            (∏ i : Fin 4, chebToQHCoeff hl (l i) (r i)) * (∏ j : Fin 4, chebToQHCoeff hl (l' j) (r' j)) *
            (∏ k : Fin 4, chebToQHCoeff hl (ps k) (qs k)) *
            ∏ i : Fin 4, nativeAFactor hl (τ * b) isA2 r r' qs i (m.val i) (n.val i)| ≤
            ∑ _r ∈ box l, ∑ _r' ∈ box l', ∑ _qs ∈ box ps, B_nat :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r hr =>
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r' hr' =>
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun qs hqs => hpt r hr r' hr' qs hqs)))
        exact hsum_le.trans_eq (by simp only [Finset.sum_const, nsmul_eq_mul, hcard_box]; dsimp only [B_nat]; simp only [mul_assoc])
      have hpl : (∏ i : Fin 4, ((l i : ℝ) + 1)) * (∏ i : Fin 4, ((l i : ℝ) + 1) ^ (s + 6)) ≤ ∏ i : Fin 4, ((l i : ℝ) + 1) ^ P_deg := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_le_prod (fun i _ => mul_nonneg (add_nonneg (Nat.cast_nonneg _) zero_le_one)
          (pow_nonneg (add_nonneg (Nat.cast_nonneg _) zero_le_one) _)) fun i _ => ?_
        rw [show ((l i : ℝ) + 1) * ((l i : ℝ) + 1) ^ (s + 6) = ((l i : ℝ) + 1) ^ (s + 7) by rw [mul_comm, ← pow_succ]]
        exact pow_le_pow_right₀ (le_add_of_nonneg_left (Nat.cast_nonneg _)) (by dsimp only [P_deg]; omega)
      have hpl' : (∏ j : Fin 4, ((l' j : ℝ) + 1)) * (∏ j : Fin 4, ((l' j : ℝ) + 1) ^ (s + 5)) ≤ ∏ j : Fin 4, ((l' j : ℝ) + 1) ^ P_deg := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_le_prod (fun j _ => mul_nonneg (add_nonneg (Nat.cast_nonneg _) zero_le_one)
          (pow_nonneg (add_nonneg (Nat.cast_nonneg _) zero_le_one) _)) fun j _ => ?_
        rw [show ((l' j : ℝ) + 1) * ((l' j : ℝ) + 1) ^ (s + 5) = ((l' j : ℝ) + 1) ^ (s + 6) by rw [mul_comm, ← pow_succ]]
        exact pow_le_pow_right₀ (le_add_of_nonneg_left (Nat.cast_nonneg _)) (by dsimp only [P_deg]; omega)
      have hps : (∏ k : Fin 4, ((ps k : ℝ) + 1)) * (∏ k : Fin 4, ((ps k : ℝ) + 1) ^ (s + 3)) = ∏ k : Fin 4, ((ps k : ℝ) + 1) ^ (s + 4) := by
        rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun k _ => by rw [mul_comm, ← pow_succ]
      have hθnn := zpow_nonneg hθpos.le (-(4 * s + 16 : ℤ)); have hwnn := (stdWeight_pos s n.val).le
      have hA3_nn : 0 ≤ 16 * (M_c ^ 4 * (τ * b) ^ (-(4 * s + 16 : ℤ)) * stdWeight s n.val) :=
        mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (pow_nonneg hMc_pos.le 4) hθnn) hwnn)
      refine (mul_le_mul_of_nonneg_left hbox_nat (mul_nonneg (by norm_num) (abs_nonneg _))).trans ?_
      dsimp only [coeff3, maj3]; rw [abs_mul, abs_mul]
      have hrearr3 : ∀ (c1 c2 c3 p1 p2 p3 A q1 q2 q3 : ℝ),
          16 * (c1 * c2 * c3) * (p1 * p2 * p3 * (A * q1 * q2 * q3)) =
          (16 * A) * ((c1 * (p1 * q1)) * ((c2 * (p2 * q2)) * (c3 * (p3 * q3)))) := by intros; ring
      have heq3 := hrearr3 |cG4.coeff l| |cG4.coeff l'| |cK4.coeff ps|
        (∏ i : Fin 4, ((l i : ℝ) + 1)) (∏ j : Fin 4, ((l' j : ℝ) + 1)) (∏ k : Fin 4, ((ps k : ℝ) + 1))
        (M_c ^ 4 * (τ * b) ^ (-(4 * s + 16 : ℤ)) * stdWeight s n.val)
        (∏ i : Fin 4, ((l i : ℝ) + 1) ^ (s + 6)) (∏ j : Fin 4, ((l' j : ℝ) + 1) ^ (s + 5))
        (∏ k : Fin 4, ((ps k : ℝ) + 1) ^ (s + 3))
      rw [heq3, hps]
      have h1 := mul_le_mul_of_nonneg_left hpl (abs_nonneg (cG4.coeff l))
      have h2 := mul_le_mul_of_nonneg_left hpl' (abs_nonneg (cG4.coeff l'))
      have h3_nn : 0 ≤ |cK4.coeff ps| * ∏ k : Fin 4, ((ps k : ℝ) + 1) ^ (s + 4) :=
        mul_nonneg (abs_nonneg _) (Finset.prod_nonneg fun _ _ => pow_nonneg (add_nonneg (Nat.cast_nonneg _) zero_le_one) _)
      have h23 := mul_le_mul_of_nonneg_right h2 h3_nn
      have h23_nn : 0 ≤ (|cG4.coeff l'| * ((∏ j : Fin 4, ((l' j : ℝ) + 1)) * ∏ j : Fin 4, ((l' j : ℝ) + 1) ^ (s + 5))) *
          (|cK4.coeff ps| * ∏ k : Fin 4, ((ps k : ℝ) + 1) ^ (s + 4)) :=
        mul_nonneg (mul_nonneg (abs_nonneg _) (mul_nonneg
          (Finset.prod_nonneg fun _ _ => add_nonneg (Nat.cast_nonneg _) zero_le_one)
          (Finset.prod_nonneg fun _ _ => pow_nonneg (add_nonneg (Nat.cast_nonneg _) zero_le_one) _))) h3_nn
      have h1_nn : 0 ≤ |cG4.coeff l| * ∏ i : Fin 4, ((l i : ℝ) + 1) ^ P_deg :=
        mul_nonneg (abs_nonneg _) (Finset.prod_nonneg fun _ _ => pow_nonneg (add_nonneg (Nat.cast_nonneg _) zero_le_one) _)
      exact (mul_le_mul_of_nonneg_left (mul_le_mul h1 h23 h23_nn h1_nn) hA3_nn).trans_eq (by simp only [mul_assoc])
    have hM5cont_eq : M5_cont m n = ((∑' t, termPM t : ℝ) : ℂ) := by
      -- For each `α : Fin 5 → Fin J₀`, expand `nativeCumulantCellAvg` via `nativeCumulantCellAvg_eq_tsum_cheb`,
      -- multiply by `∑' p, tCont α m n p` using `tsum_mul_tsum_of_summable_norm`, sum over `α`, and factor!
      let tK (α : Fin 5 → Fin J₀) (ps : Fin 4 → ℕ) : ℝ :=
        cK4.coeff ps * ∑ qs ∈ box ps, (∏ k : Fin 4, chebToQHCoeff hl (ps k) (qs k)) *
          ∏ k : Fin 4, cellProbAvg hl hJ₀ (α (aKapSlot isA2 k)) (orthoQHermite lam (qs k))
      have htK_abs : ∀ (α : Fin 5 → Fin J₀) (ps : Fin 4 → ℕ),
          ‖tK α ps‖ ≤ (qHermiteConst lam) ^ 4 * (|cK4.coeff ps| * ∏ k : Fin 4, ((ps k : ℝ) + 1) ^ 2) := fun α ps => by
        rw [Real.norm_eq_abs]; dsimp only [tK]; rw [abs_mul]
        have hcard : ((box ps).card : ℝ) = ∏ k : Fin 4, ((ps k : ℝ) + 1) := by
          dsimp only [box]; rw [Fintype.card_piFinset]; push_cast; exact Finset.prod_congr rfl fun _ _ => by simp
        have havg : ∀ (β : Fin J₀) (q : ℕ), |cellProbAvg hl hJ₀ β (orthoQHermite lam q)| ≤ qHermiteConst lam * ((q : ℝ) + 1) :=
          fun β q => cellProbAvg_abs_le hl hJ₀ β (by positivity) (orthoQHermite_continuous lam q).aestronglyMeasurable
            fun x hx => orthoQHermite_abs_le hl q (coarseCellSet_subset_Icc hl hJ₀ β hx)
        have hsum : |∑ qs ∈ box ps, (∏ k : Fin 4, chebToQHCoeff hl (ps k) (qs k)) *
            ∏ k : Fin 4, cellProbAvg hl hJ₀ (α (aKapSlot isA2 k)) (orthoQHermite lam (qs k))| ≤
            (qHermiteConst lam) ^ 4 * ∏ k : Fin 4, ((ps k : ℝ) + 1) ^ 2 := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          calc _ ≤ ∑ _qs ∈ box ps, ((qHermiteConst lam) ^ 4 * ∏ k : Fin 4, ((ps k : ℝ) + 1)) := by
                refine Finset.sum_le_sum fun qs hqs => ?_
                rw [abs_mul, Finset.abs_prod, Finset.abs_prod]
                have hc1 : (∏ k : Fin 4, |chebToQHCoeff hl (ps k) (qs k)|) ≤ 1 :=
                  Finset.prod_le_one (fun _ _ => abs_nonneg _) fun k _ => chebToQHCoeff_abs_le_one hl (ps k) (qs k)
                have hc2 : (∏ k : Fin 4, |cellProbAvg hl hJ₀ (α (aKapSlot isA2 k)) (orthoQHermite lam (qs k))|) ≤
                    (qHermiteConst lam) ^ 4 * ∏ k : Fin 4, ((ps k : ℝ) + 1) := by
                  calc _ ≤ ∏ k : Fin 4, (qHermiteConst lam * ((ps k : ℝ) + 1)) := by
                        refine Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun k _ => (havg _ _).trans ?_
                        have hle : ((qs k : ℝ) + 1) ≤ (ps k : ℝ) + 1 := by
                          exact_mod_cast Nat.add_le_add_right (Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp hqs k))) 1
                        gcongr
                    _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
                exact (mul_le_mul hc1 hc2 (Finset.prod_nonneg fun _ _ => abs_nonneg _) zero_le_one).trans_eq (one_mul _)
            _ = (∏ k : Fin 4, ((ps k : ℝ) + 1)) * ((qHermiteConst lam) ^ 4 * ∏ k : Fin 4, ((ps k : ℝ) + 1)) := by
                rw [Finset.sum_const, nsmul_eq_mul, hcard]
            _ = (qHermiteConst lam) ^ 4 * ∏ k : Fin 4, ((ps k : ℝ) + 1) ^ 2 := by
                have hsq : (∏ k : Fin 4, ((ps k : ℝ) + 1)) * (∏ k : Fin 4, ((ps k : ℝ) + 1)) = ∏ k : Fin 4, ((ps k : ℝ) + 1) ^ 2 := by
                  rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun _ _ => (sq _).symm
                calc _ = (qHermiteConst lam) ^ 4 * ((∏ k, ((ps k : ℝ) + 1)) * (∏ k, ((ps k : ℝ) + 1))) := by ring
                  _ = _ := by rw [hsq]
        exact (mul_le_mul_of_nonneg_left hsum (abs_nonneg _)).trans_eq (by ring)
      have hsum_tK : ∀ α, Summable (fun ps => ‖tK α ps‖) := fun α =>
        ((chebRep_summable_poly hl cK4 2).mul_left ((qHermiteConst lam) ^ 4)).of_nonneg_of_le
          (fun _ => norm_nonneg _) (htK_abs α)
      have hsum_tC_norm : ∀ α, Summable (fun p : (Fin 4 → ℕ) × (Fin 4 → ℕ) => ‖tCont α m n p‖) := fun α => by
        -- `tCont α m n p` is bounded by `M * maj p` from `fiveVarId_disc_sub_cont_entry_le`! Even simpler: `abs_le` from `pmCellCoeff_abs_le` & `pmPairKernel_abs_le`,
        -- or notice `hdisc` gives `Summable (tCont α m n)`? Wait: `tsum_mul_tsum_of_summable_norm` needs `Summable (‖tCont‖)`.
        -- Let's bound `|tCont α m n p|` directly in 10 lines!
        let M_fac : ℝ := 2 * (qHermiteConst lam) ^ 4 + 1
        have hMfac_pos : 0 < M_fac := by positivity
        have hhi_m : ∀ (idx : HeadIdx4 h) (i : Fin 4), ((idx.val i : ℝ) + 1) ≤ (h : ℝ) + 1 := fun idx i => by
          have hi : idx.val i ≤ h := (Finset.single_le_sum (f := fun t => idx.val t) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans
            (by simpa [Fin.sum_univ_four] using mem_headIdx4Finset_iff.mp idx.property)
          exact_mod_cast Nat.add_le_add_right hi 1
        have hsum8 := chebRep_summable_poly hl cG4 8
        refine (hsum8.mul_of_nonneg hsum8 (fun _ => by positivity) (fun _ => by positivity) |>.mul_left
          (M_fac ^ 5 * ((h : ℝ) + 1) ^ 25 * (J₀ : ℝ)⁻¹ ^ 5)).of_nonneg_of_le (fun _ => norm_nonneg _) fun ⟨l, l'⟩ => ?_
        rw [Real.norm_eq_abs]; dsimp only [tCont]; rw [abs_mul, abs_mul]
        have hcard : ∀ q : Fin 4 → ℕ, ((box q).card : ℝ) = ∏ i : Fin 4, ((q i : ℝ) + 1) := fun q => by
          dsimp only [box]; rw [Fintype.card_piFinset]; push_cast; exact Finset.prod_congr rfl fun _ _ => by simp
        have hfac_le : ∀ r ∈ box l, ∀ r' ∈ box l', |∏ k : Fin 5, fiveVarIdContFactor hl hJ₀ τ b isA2 α r r' m n k| ≤
            M_fac ^ 5 * ((h : ℝ) + 1) ^ 25 * (J₀ : ℝ)⁻¹ ^ 5 * (∏ i : Fin 4, ((l i : ℝ) + 1) ^ 7) * (∏ j : Fin 4, ((l' j : ℝ) + 1) ^ 7) := fun r hr r' hr' => by
          rw [Finset.abs_prod]
          have hrl : ∀ i : Fin 4, ((r i : ℝ) + 1) ≤ (l i : ℝ) + 1 := fun i => by
            exact_mod_cast Nat.add_le_add_right (Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp hr i))) 1
          have hr'l : ∀ j : Fin 4, ((r' j : ℝ) + 1) ≤ (l' j : ℝ) + 1 := fun j => by
            exact_mod_cast Nat.add_le_add_right (Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp hr' j))) 1
          have hl1 : ∀ i : Fin 4, (1 : ℝ) ≤ (l i : ℝ) + 1 := fun i => by linarith [Nat.cast_nonneg (α := ℝ) (l i)]
          have hl'1 : ∀ j : Fin 4, (1 : ℝ) ≤ (l' j : ℝ) + 1 := fun j => by linarith [Nat.cast_nonneg (α := ℝ) (l' j)]
          let Mk : Fin 5 → ℝ := fun k =>
            if hk : k.val < 4 then
              let i : Fin 4 := ⟨k.val, hk⟩
              if i = aOutSlot isA2 then M_fac * ((l i : ℝ) + 1) ^ 5 * ((h : ℝ) + 1) ^ 2 * (J₀ : ℝ)⁻¹
              else M_fac * ((l i : ℝ) + 1) ^ 5 * ((l' i : ℝ) + 1) ^ 4 * ((h : ℝ) + 1) ^ 7 * (J₀ : ℝ)⁻¹
            else M_fac * ((l' (aOutSlot isA2) : ℝ) + 1) ^ 4 * ((h : ℝ) + 1) ^ 2 * (J₀ : ℝ)⁻¹
          have hk_le : ∀ k : Fin 5, |fiveVarIdContFactor hl hJ₀ τ b isA2 α r r' m n k| ≤ Mk k := fun k => by
            unfold fiveVarIdContFactor; dsimp only [Mk]
            split_ifs with hk hi
            · have h1 := pmCellCoeff_abs_le hl hJ₀ hτ0 hb (α k) (r ⟨k.val, hk⟩) (m.val ⟨k.val, hk⟩)
              have h2 : 2 * (qHermiteConst lam) ^ 2 ≤ M_fac := by
                have : (qHermiteConst lam) ^ 2 ≤ (qHermiteConst lam) ^ 4 := pow_le_pow_right₀ hBq1 (by omega)
                dsimp only [M_fac]; linarith
              have h3 : ((r ⟨k.val, hk⟩ : ℝ) + 1) ^ 3 ≤ ((l ⟨k.val, hk⟩ : ℝ) + 1) ^ 5 :=
                (pow_le_pow_left₀ (by positivity) (hrl _) 3).trans (pow_le_pow_right₀ (hl1 _) (by omega))
              have h4 : ((m.val ⟨k.val, hk⟩ : ℝ) + 1) ^ 2 ≤ ((h : ℝ) + 1) ^ 2 := pow_le_pow_left₀ (by positivity) (hhi_m m _) 2
              exact h1.trans (by gcongr)
            · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
              have h2 : 2 * (qHermiteConst lam) ^ 4 ≤ M_fac := by dsimp only [M_fac]; linarith
              calc ∑ p ∈ Finset.range (r ⟨k.val, hk⟩ + r' ⟨k.val, hk⟩ + 1), |tripleQH hl _ _ p * pmPairKernel hl hJ₀ τ b (α k) p _ _|
                  ≤ ∑ _p ∈ Finset.range (r ⟨k.val, hk⟩ + r' ⟨k.val, hk⟩ + 1),
                      (2 * (qHermiteConst lam) ^ 4 * ((l ⟨k.val, hk⟩ : ℝ) + 1) ^ 4 * ((l' ⟨k.val, hk⟩ : ℝ) + 1) ^ 3 *
                        ((h : ℝ) + 1) ^ 7 * (J₀ : ℝ)⁻¹) := by
                    refine Finset.sum_le_sum fun p hp => ?_
                    rw [abs_mul]
                    have hple := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
                    have hpprod : ((p : ℝ) + 1) ≤ ((l ⟨k.val, hk⟩ : ℝ) + 1) * ((l' ⟨k.val, hk⟩ : ℝ) + 1) :=
                      (nat_succ_le_mul_succ_of_le hple).trans
                        (mul_le_mul (hrl ⟨k.val, hk⟩) (hr'l ⟨k.val, hk⟩)
                          (add_nonneg (Nat.cast_nonneg _) zero_le_one) (zero_le_one.trans (hl1 ⟨k.val, hk⟩)))
                    have hp3 : ((p : ℝ) + 1) ^ 3 ≤ ((l ⟨k.val, hk⟩ : ℝ) + 1) ^ 3 * ((l' ⟨k.val, hk⟩ : ℝ) + 1) ^ 3 := by
                      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hpprod 3
                    have hm4 := pow_le_pow_left₀ (by positivity) (hhi_m m ⟨k.val, hk⟩) 4
                    have hn3 := pow_le_pow_left₀ (by positivity) (hhi_m n ⟨k.val, hk⟩) 3
                    have h1a : |tripleQH hl (r ⟨k.val, hk⟩) (r' ⟨k.val, hk⟩) p| ≤
                        qHermiteConst lam * ((l ⟨k.val, hk⟩ : ℝ) + 1) :=
                      (tripleQH_abs_le hl (r ⟨k.val, hk⟩) (r' ⟨k.val, hk⟩) p).trans
                        (mul_le_mul_of_nonneg_left (hrl ⟨k.val, hk⟩) (qHermiteConst_pos hl).le)
                    have h1b := (pmPairKernel_abs_le hl hJ₀ hτ0 hb (α k) p (m.val ⟨k.val, hk⟩) (n.val ⟨k.val, hk⟩)).trans
                      (by gcongr : _ ≤ 2 * (qHermiteConst lam) ^ 3 * (((l ⟨k.val, hk⟩ : ℝ) + 1) ^ 3 * ((l' ⟨k.val, hk⟩ : ℝ) + 1) ^ 3) *
                        ((h : ℝ) + 1) ^ 4 * ((h : ℝ) + 1) ^ 3 * (J₀ : ℝ)⁻¹)
                    exact (mul_le_mul h1a h1b (abs_nonneg _) (by positivity)).trans_eq (by
                      generalize ((l ⟨k.val, hk⟩ : ℝ) + 1) = L; generalize ((l' ⟨k.val, hk⟩ : ℝ) + 1) = R
                      generalize ((h : ℝ) + 1) = H1; ring)
                _ = ((r ⟨k.val, hk⟩ + r' ⟨k.val, hk⟩ + 1 : ℕ) : ℝ) * _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
                _ ≤ (((l ⟨k.val, hk⟩ : ℝ) + 1) * ((l' ⟨k.val, hk⟩ : ℝ) + 1)) *
                      (M_fac * ((l ⟨k.val, hk⟩ : ℝ) + 1) ^ 4 * ((l' ⟨k.val, hk⟩ : ℝ) + 1) ^ 3 * ((h : ℝ) + 1) ^ 7 * (J₀ : ℝ)⁻¹) := by
                    have hc : ((r ⟨k.val, hk⟩ + r' ⟨k.val, hk⟩ + 1 : ℕ) : ℝ) ≤ ((l ⟨k.val, hk⟩ : ℝ) + 1) * ((l' ⟨k.val, hk⟩ : ℝ) + 1) :=
                      (nat_add_succ_le_mul_succ (r ⟨k.val, hk⟩) (r' ⟨k.val, hk⟩)).trans
                        (mul_le_mul (hrl ⟨k.val, hk⟩) (hr'l ⟨k.val, hk⟩)
                          (add_nonneg (Nat.cast_nonneg _) zero_le_one) (zero_le_one.trans (hl1 ⟨k.val, hk⟩)))
                    gcongr
                _ = _ := by
                    generalize ((l ⟨k.val, hk⟩ : ℝ) + 1) = L; generalize ((l' ⟨k.val, hk⟩ : ℝ) + 1) = R
                    generalize ((h : ℝ) + 1) = H1; ring
            · have h1 := pmCellCoeff_abs_le hl hJ₀ hτ0 hb (α 4) (r' (aOutSlot isA2)) (n.val (aOutSlot isA2))
              have h2 : 2 * (qHermiteConst lam) ^ 2 ≤ M_fac := by
                have : (qHermiteConst lam) ^ 2 ≤ (qHermiteConst lam) ^ 4 := pow_le_pow_right₀ hBq1 (by omega)
                dsimp only [M_fac]; linarith
              have h3 : ((r' (aOutSlot isA2) : ℝ) + 1) ^ 3 ≤ ((l' (aOutSlot isA2) : ℝ) + 1) ^ 4 :=
                (pow_le_pow_left₀ (by positivity) (hr'l _) 3).trans (pow_le_pow_right₀ (hl'1 _) (by omega))
              have h4 : ((n.val (aOutSlot isA2) : ℝ) + 1) ^ 2 ≤ ((h : ℝ) + 1) ^ 2 := pow_le_pow_left₀ (by positivity) (hhi_m n _) 2
              exact h1.trans (by gcongr)
          refine (Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun k _ => hk_le k).trans ?_
          have hMeq : (∏ k : Fin 5, Mk k) = M_fac ^ 5 * ((h : ℝ) + 1) ^ 25 * (J₀ : ℝ)⁻¹ ^ 5 *
              (∏ i : Fin 4, ((l i : ℝ) + 1) ^ 5) * (∏ j : Fin 4, ((l' j : ℝ) + 1) ^ 4) := by
            have hmk0 : (⟨0, by decide⟩ : Fin 4) = 0 := rfl
            have hmk1 : (⟨1, by decide⟩ : Fin 4) = 1 := rfl
            have hmk2 : (⟨2, by decide⟩ : Fin 4) = 2 := rfl
            have hmk3 : (⟨3, by decide⟩ : Fin 4) = 3 := rfl
            cases isA2 <;>
              · simp only [Fin.prod_univ_five, Fin.prod_univ_four, Mk, aOutSlot, Fin.val_zero, Fin.val_one, Fin.val_two,
                  show (3 : Fin 5).val = 3 from rfl, show (4 : Fin 5).val = 4 from rfl,
                  show (0 : ℕ) < 4 by decide, show (1 : ℕ) < 4 by decide, show (2 : ℕ) < 4 by decide,
                  show (3 : ℕ) < 4 by decide, show ¬((4 : ℕ) < 4) by decide, ↓reduceDIte,
                  Bool.false_eq_true, ↓reduceIte, hmk0, hmk1, hmk2, hmk3, Fin.reduceEq]
                generalize ((l 0 : ℝ) + 1) = L0; generalize ((l 1 : ℝ) + 1) = L1
                generalize ((l 2 : ℝ) + 1) = L2; generalize ((l 3 : ℝ) + 1) = L3
                generalize ((l' 0 : ℝ) + 1) = R0; generalize ((l' 1 : ℝ) + 1) = R1
                generalize ((l' 2 : ℝ) + 1) = R2; generalize ((l' 3 : ℝ) + 1) = R3
                generalize ((h : ℝ) + 1) = H1; ring
          rw [hMeq]
          have h1 : (∏ i : Fin 4, ((l i : ℝ) + 1) ^ 5) ≤ ∏ i : Fin 4, ((l i : ℝ) + 1) ^ 7 :=
            Finset.prod_le_prod (fun _ _ => by positivity) fun i _ => pow_le_pow_right₀ (hl1 i) (by omega)
          have h2 : (∏ j : Fin 4, ((l' j : ℝ) + 1) ^ 4) ≤ ∏ j : Fin 4, ((l' j : ℝ) + 1) ^ 7 :=
            Finset.prod_le_prod (fun _ _ => by positivity) fun j _ => pow_le_pow_right₀ (hl'1 j) (by omega)
          gcongr
        have hb : |∑ r ∈ box l, ∑ r' ∈ box l', (∏ i, chebToQHCoeff hl (l i) (r i)) * (∏ j, chebToQHCoeff hl (l' j) (r' j)) *
            ∏ k : Fin 5, fiveVarIdContFactor hl hJ₀ τ b isA2 α r r' m n k| ≤
            (∏ i : Fin 4, ((l i : ℝ) + 1)) * (∏ j : Fin 4, ((l' j : ℝ) + 1)) *
            (M_fac ^ 5 * ((h : ℝ) + 1) ^ 25 * (J₀ : ℝ)⁻¹ ^ 5 * (∏ i : Fin 4, ((l i : ℝ) + 1) ^ 7) * (∏ j : Fin 4, ((l' j : ℝ) + 1) ^ 7)) := by
          let B_c : ℝ := M_fac ^ 5 * ((h : ℝ) + 1) ^ 25 * (J₀ : ℝ)⁻¹ ^ 5 *
            (∏ i : Fin 4, ((l i : ℝ) + 1) ^ 7) * (∏ j : Fin 4, ((l' j : ℝ) + 1) ^ 7)
          have hpt : ∀ r ∈ box l, ∀ r' ∈ box l',
              |(∏ i, chebToQHCoeff hl (l i) (r i)) * (∏ j, chebToQHCoeff hl (l' j) (r' j)) *
                ∏ k : Fin 5, fiveVarIdContFactor hl hJ₀ τ b isA2 α r r' m n k| ≤ B_c := by
            intro r hr r' hr'
            rw [abs_mul, abs_mul]
            have hc1 : |∏ i : Fin 4, chebToQHCoeff hl (l i) (r i)| ≤ 1 := by
              rw [Finset.abs_prod]; exact Finset.prod_le_one (fun _ _ => abs_nonneg _) fun i _ => chebToQHCoeff_abs_le_one hl (l i) (r i)
            have hc2 : |∏ j : Fin 4, chebToQHCoeff hl (l' j) (r' j)| ≤ 1 := by
              rw [Finset.abs_prod]; exact Finset.prod_le_one (fun _ _ => abs_nonneg _) fun j _ => chebToQHCoeff_abs_le_one hl (l' j) (r' j)
            exact (mul_le_mul (mul_le_mul hc1 hc2 (abs_nonneg _) zero_le_one) (hfac_le r hr r' hr') (abs_nonneg _) (by norm_num)).trans_eq (by rw [one_mul, one_mul])
          have hsum_le : |∑ r ∈ box l, ∑ r' ∈ box l', (∏ i, chebToQHCoeff hl (l i) (r i)) * (∏ j, chebToQHCoeff hl (l' j) (r' j)) *
              ∏ k : Fin 5, fiveVarIdContFactor hl hJ₀ τ b isA2 α r r' m n k| ≤
              ∑ _r ∈ box l, ∑ _r' ∈ box l', B_c :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r hr =>
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r' hr' => hpt r hr r' hr'))
          exact hsum_le.trans_eq (by simp only [Finset.sum_const, nsmul_eq_mul, hcard]; dsimp only [B_c]; simp only [mul_assoc])
        have hpow8 : ∀ q : Fin 4 → ℕ, (∏ i : Fin 4, ((q i : ℝ) + 1)) * (∏ i : Fin 4, ((q i : ℝ) + 1) ^ 7) = ∏ i : Fin 4, ((q i : ℝ) + 1) ^ 8 :=
          fun q => by rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun _ _ => by ring
        refine (mul_le_mul_of_nonneg_left hb (mul_nonneg (abs_nonneg _) (abs_nonneg _))).trans_eq ?_
        have hre_c : ∀ (c1 c2 p1 p2 A q1 q2 : ℝ),
            c1 * c2 * (p1 * p2 * (A * q1 * q2)) = A * ((c1 * (p1 * q1)) * (c2 * (p2 * q2))) := by intros; ring
        rw [hre_c, hpow8 l, hpow8 l']
      -- Now multiply `∑' ps, tK α ps` and `∑' p, tCont α m n p`, reindex `(p, ps) ≃ (l, l', ps)`, and sum over `α`:
      let e3 : ((Fin 4 → ℕ) × (Fin 4 → ℕ)) × (Fin 4 → ℕ) ≃ (Fin 4 → ℕ) × (Fin 4 → ℕ) × (Fin 4 → ℕ) :=
        Equiv.prodAssoc _ _ _
      have hprod_sum : ∀ α : Fin 5 → Fin J₀,
          Summable (fun t : (Fin 4 → ℕ) × (Fin 4 → ℕ) × (Fin 4 → ℕ) => tCont α m n (t.1, t.2.1) * tK α t.2.2) := fun α => by
        have hp_norm : Summable (fun q : ((Fin 4 → ℕ) × (Fin 4 → ℕ)) × (Fin 4 → ℕ) => ‖tCont α m n q.1‖ * ‖tK α q.2‖) :=
          (hsum_tC_norm α).mul_of_nonneg (hsum_tK α) (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
        have hp : Summable (fun q : ((Fin 4 → ℕ) × (Fin 4 → ℕ)) × (Fin 4 → ℕ) => tCont α m n q.1 * tK α q.2) :=
          Summable.of_norm (hp_norm.congr fun q => (norm_mul _ _).symm)
        exact (hp.comp_injective e3.symm.injective).congr fun ⟨l, l', ps⟩ => rfl
      have hnat_eq : ∀ α : Fin 5 → Fin J₀,
          nativeCumulantCellAvg hl hJ₀ 4 (fun j => α (aKapSlot isA2 j)) = ((∑' ps, tK α ps : ℝ) : ℂ) := fun α => by
        unfold nativeCumulantCellAvg
        rw [if_neg (by decide : (4 : ℕ) ≠ 0), ← Complex.ofReal_pow, ← Complex.ofReal_mul]
        congr 1; exact chebRep_cellAvg_eq_tsum hl cK4 hJ₀ (fun j => α (aKapSlot isA2 j))
      have hper_α : ∀ α : Fin 5 → Fin J₀,
          nativeCumulantCellAvg hl hJ₀ 4 (fun j => α (aKapSlot isA2 j)) * ((∑' p, tCont α m n p : ℝ) : ℂ) =
          ((∑' t : (Fin 4 → ℕ) × (Fin 4 → ℕ) × (Fin 4 → ℕ), tCont α m n (t.1, t.2.1) * tK α t.2.2 : ℝ) : ℂ) := fun α => by
        rw [hnat_eq α, ← Complex.ofReal_mul]
        congr 1; rw [mul_comm, tsum_mul_tsum_of_summable_norm (hsum_tC_norm α) (hsum_tK α)]
        exact (e3.tsum_eq (fun t => tCont α m n (t.1, t.2.1) * tK α t.2.2))
      dsimp only [M5_cont]; simp_rw [hper_α, ← Complex.ofReal_sum, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul]
      congr 1
      rw [← Summable.tsum_finsetSum (fun α _ => hprod_sum α), ← tsum_mul_left]
      refine tsum_congr fun ⟨l, l', ps⟩ => ?_
      dsimp only [tCont, tK, termPM, coeff3]
      have hexp_pm : ∀ (α : Fin 5 → Fin J₀),
          ((cG4.coeff l * cG4.coeff l') *
            ∑ r ∈ box l, ∑ r' ∈ box l',
              (∏ i : Fin 4, chebToQHCoeff hl (l i) (r i)) * (∏ j : Fin 4, chebToQHCoeff hl (l' j) (r' j)) *
                ∏ k : Fin 5, fiveVarIdContFactor hl hJ₀ τ b isA2 α r r' m n k) *
          (cK4.coeff ps *
            ∑ qs ∈ box ps,
              (∏ k : Fin 4, chebToQHCoeff hl (ps k) (qs k)) *
                ∏ k : Fin 4, cellProbAvg hl hJ₀ (α (aKapSlot isA2 k)) (orthoQHermite lam (qs k))) =
          ∑ r ∈ box l, ∑ r' ∈ box l', ∑ qs ∈ box ps,
            ((cG4.coeff l * cG4.coeff l') *
              ((∏ i : Fin 4, chebToQHCoeff hl (l i) (r i)) * (∏ j : Fin 4, chebToQHCoeff hl (l' j) (r' j)) *
                ∏ k : Fin 5, fiveVarIdContFactor hl hJ₀ τ b isA2 α r r' m n k)) *
            (cK4.coeff ps *
              ((∏ k : Fin 4, chebToQHCoeff hl (ps k) (qs k)) *
                ∏ k : Fin 4, cellProbAvg hl hJ₀ (α (aKapSlot isA2 k)) (orthoQHermite lam (qs k)))) := fun α => by
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun r' _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
      simp_rw [hexp_pm, Finset.mul_sum]
      have hpull_α : ∀ (f : (Fin 5 → Fin J₀) → (Fin 4 → ℕ) → (Fin 4 → ℕ) → (Fin 4 → ℕ) → ℝ),
          (∑ α : Fin 5 → Fin J₀, ∑ r ∈ box l, ∑ r' ∈ box l', ∑ qs ∈ box ps, f α r r' qs) =
          ∑ r ∈ box l, ∑ r' ∈ box l', ∑ qs ∈ box ps, ∑ α : Fin 5 → Fin J₀, f α r r' qs := fun f => by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r' _ => Finset.sum_comm
      rw [hpull_α]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun r' _ => Finset.sum_congr rfl fun qs _ => ?_
      -- Factor `∑ α : Fin 5 → Fin J₀` into `∏ i : Fin 4, pmAFactor ...`!
      have hfac_α : (∑ α : Fin 5 → Fin J₀,
            16 * ((cG4.coeff l * cG4.coeff l') * ((∏ i, chebToQHCoeff hl (l i) (r i)) * (∏ j, chebToQHCoeff hl (l' j) (r' j)) *
              ∏ k : Fin 5, fiveVarIdContFactor hl hJ₀ τ b isA2 α r r' m n k) *
              (cK4.coeff ps * ((∏ k, chebToQHCoeff hl (ps k) (qs k)) *
                ∏ k : Fin 4, cellProbAvg hl hJ₀ (α (aKapSlot isA2 k)) (orthoQHermite lam (qs k)))))) =
          16 * (cG4.coeff l * cG4.coeff l' * cK4.coeff ps) *
            ((∏ i, chebToQHCoeff hl (l i) (r i)) * (∏ j, chebToQHCoeff hl (l' j) (r' j)) *
              (∏ k, chebToQHCoeff hl (ps k) (qs k)) *
              ∑ α : Fin 5 → Fin J₀, (∏ k : Fin 5, fiveVarIdContFactor hl hJ₀ τ b isA2 α r r' m n k) *
                ∏ k : Fin 4, cellProbAvg hl hJ₀ (α (aKapSlot isA2 k)) (orthoQHermite lam (qs k))) := by
        rw [← mul_assoc, Finset.mul_sum]; refine Finset.sum_congr rfl fun α _ => by ring
      rw [hfac_α]; congr 1; congr 1
      have havg0 : ∀ β : Fin J₀, cellProbAvg hl hJ₀ β (orthoQHermite lam 0) = 1 := fun β => by
        have h0 : orthoQHermite lam 0 = fun _ => 1 := funext fun x => orthoQHermite_zero lam x
        rw [h0]; exact cellProbAvg_const hl hJ₀ β 1
      let g5 (k : Fin 5) (β : Fin J₀) : ℝ :=
        if hk : k.val < 4 then
          let i : Fin 4 := ⟨k.val, hk⟩
          (if i = aOutSlot isA2 then pmCellCoeff hl hJ₀ τ b β (r i) (m.val i)
           else ∑ p ∈ Finset.range (r i + r' i + 1), tripleQH hl (r i) (r' i) p * pmPairKernel hl hJ₀ τ b β p (m.val i) (n.val i)) *
          cellProbAvg hl hJ₀ β (orthoQHermite lam (aQMode isA2 qs i))
        else
          pmCellCoeff hl hJ₀ τ b β (r' (aOutSlot isA2)) (n.val (aOutSlot isA2)) *
          cellProbAvg hl hJ₀ β (orthoQHermite lam (qs 3))
      have h5eq : ∀ α : Fin 5 → Fin J₀,
          (∏ k : Fin 5, fiveVarIdContFactor hl hJ₀ τ b isA2 α r r' m n k) *
          (∏ k : Fin 4, cellProbAvg hl hJ₀ (α (aKapSlot isA2 k)) (orthoQHermite lam (qs k))) =
          ∏ k : Fin 5, g5 k (α k) := fun α => by
        have hmk0 : (⟨0, by decide⟩ : Fin 4) = 0 := rfl
        have hmk1 : (⟨1, by decide⟩ : Fin 4) = 1 := rfl
        have hmk2 : (⟨2, by decide⟩ : Fin 4) = 2 := rfl
        have hmk3 : (⟨3, by decide⟩ : Fin 4) = 3 := rfl
        cases isA2 <;>
          · simp only [Fin.prod_univ_five, Fin.prod_univ_four, fiveVarIdContFactor, g5, aKapSlot, aQMode, aOutSlot,
              Bool.false_eq_true, ↓reduceIte, Fin.val_zero, Fin.val_one, Fin.val_two,
              show (3 : Fin 5).val = 3 from rfl, show (4 : Fin 5).val = 4 from rfl,
              show (0 : ℕ) < 4 by decide, show (1 : ℕ) < 4 by decide, show (2 : ℕ) < 4 by decide,
              show (3 : ℕ) < 4 by decide, show ¬((4 : ℕ) < 4) by decide, ↓reduceDIte,
              Fin.reduceEq, hmk0, hmk1, hmk2, hmk3,
              Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
              Matrix.head_cons, Matrix.tail_cons, havg0]
            ring
      simp_rw [h5eq, ← Fintype.prod_sum]
      have hsum_pair : ∀ (i : Fin 4),
          (∑ β : Fin J₀, (∑ p ∈ Finset.range (r i + r' i + 1), tripleQH hl (r i) (r' i) p *
              pmPairKernel hl hJ₀ τ b β p (m.val i) (n.val i)) *
              cellProbAvg hl hJ₀ β (orthoQHermite lam (aQMode isA2 qs i))) =
          ∑ p ∈ Finset.range (r i + r' i + 1), tripleQH hl (r i) (r' i) p *
            ∑ β : Fin J₀, pmPairKernel hl hJ₀ τ b β p (m.val i) (n.val i) *
              cellProbAvg hl hJ₀ β (orthoQHermite lam (aQMode isA2 qs i)) := fun i => by
        simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => ?_; rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun β _ => by ring
      have hmk0 : (⟨0, by decide⟩ : Fin 4) = 0 := rfl
      have hmk1 : (⟨1, by decide⟩ : Fin 4) = 1 := rfl
      have hmk2 : (⟨2, by decide⟩ : Fin 4) = 2 := rfl
      have hmk3 : (⟨3, by decide⟩ : Fin 4) = 3 := rfl
      cases isA2 <;>
        · simp only [Fin.prod_univ_five, Fin.prod_univ_four, g5, pmAFactor, aOutSlot, Bool.false_eq_true, ↓reduceIte,
            Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 5).val = 3 from rfl, show (4 : Fin 5).val = 4 from rfl,
            show (0 : ℕ) < 4 by decide, show (1 : ℕ) < 4 by decide, show (2 : ℕ) < 4 by decide,
            show (3 : ℕ) < 4 by decide, show ¬((4 : ℕ) < 4) by decide, ↓reduceDIte,
            Fin.reduceEq, hmk0, hmk1, hmk2, hmk3]
          simp only [hsum_pair]; ring
    have hsum_tDiff : Summable (fun t => termDiff t m n) :=
      Summable.of_norm_bounded (hsum_maj3.mul_left _) fun t => by
        simpa [Complex.norm_real] using htermDiff_entry_le m n t
    have hsum_tPM : Summable termPM := by
      have hadd : termPM = fun t => termDiff t m n + termNat t := funext fun t => by
        dsimp only [termPM, termDiff, termNat]; rw [← mul_add, ← Finset.sum_add_distrib]
        congr 1; refine Finset.sum_congr rfl fun r _ => ?_; rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r' _ => ?_; rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun qs _ => by ring
      rw [hadd]; exact hsum_tDiff.add hsum_tNat
    rw [hM5cont_eq, hMnat_eq, ← Complex.ofReal_sub, ← hsum_tPM.tsum_sub hsum_tNat, Complex.ofReal_tsum]
    refine tsum_congr fun t => ?_
    congr 1; dsimp only [termPM, termNat, termDiff]
    rw [← mul_sub, ← Finset.sum_sub_distrib]; congr 1
    refine Finset.sum_congr rfl fun r _ => ?_; rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r' _ => ?_; rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun qs _ => by ring
  -- Step 3: Sum `htermDiff_op` over `t` via `hsNorm_tsum_le`:
  have hcont_op : hsNorm s (fun m : HeadIdx4 h => ∑ n : HeadIdx4 h, (M5_cont m n - M_nat m n) * ξ n) ≤
      K_slow * (τ * b) ^ (-(4 * s + 18 : ℤ)) * (coarseMeshDiam hl hJ₀ ^ 2 + τ⁻¹) * hsNorm s ξ := by
    have hrew : (fun m : HeadIdx4 h => ∑ n : HeadIdx4 h, (M5_cont m n - M_nat m n) * ξ n) =
        fun m => ∑' t : (Fin 4 → ℕ) × (Fin 4 → ℕ) × (Fin 4 → ℕ), ∑ n : HeadIdx4 h, (termDiff t m n : ℂ) * ξ n := by
      funext m; simp_rw [hentry_eq]
      have hsc : ∀ n : HeadIdx4 h, Summable (fun t => (termDiff t m n : ℂ) * ξ n) := fun n =>
        (Summable.of_norm_bounded (hsum_maj3.mul_left _) (htermDiff_entry_le m n)).mul_right (ξ n)
      rw [Summable.tsum_finsetSum (fun n _ => hsc n)]
      exact Finset.sum_congr rfl fun n _ => (tsum_mul_right).symm
    rw [hrew]
    have hf_sum : ∀ m : HeadIdx4 h, Summable (fun t => ∑ n : HeadIdx4 h, (termDiff t m n : ℂ) * ξ n) := fun m =>
      summable_sum fun n _ => (Summable.of_norm_bounded (hsum_maj3.mul_left _) (htermDiff_entry_le m n)).mul_right (ξ n)
    calc hsNorm s _ ≤ ∑' t, B_t t := hsNorm_tsum_le s _ B_t hf_sum (hsum_maj3.mul_left _) hB_t_nn htermDiff_op
      _ = K_slow * (τ * b) ^ (-(4 * s + 18 : ℤ)) * (coarseMeshDiam hl hJ₀ ^ 2 + τ⁻¹) * hsNorm s ξ := by
          dsimp only [B_t, K_slow]; rw [tsum_mul_left, htsum_maj3]; ring
  -- Combine Steps 1 and 3:
  have hsplit : (fun m : HeadIdx4 h => ∑ n : HeadIdx4 h, (M5_nat m n - M_nat m n) * ξ n) =
      fun m => (∑ n : HeadIdx4 h, (M5_cont m n - M_nat m n) * ξ n) +
               (∑ n : HeadIdx4 h, (M5_nat m n - M5_cont m n) * ξ n) := by
    funext m; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun n _ => by ring
  rw [hsplit]
  refine (hsNorm_add_le s _ _).trans ((add_le_add hcont_op hdiff_op).trans ?_)
  have hθnn := zpow_nonneg hθpos.le (-(4 * s + 18 : ℤ))
  have htail_nn : 0 ≤ coarseMeshDiam hl hJ₀ ^ 2 + τ⁻¹ := by positivity
  have hd_nn := coarseMeshDiam_nonneg hl hJ; have hξnn := hsNorm_nonneg s ξ
  have hH_nn : (0 : ℝ) ≤ ((h : ℝ) + 1) ^ (4 * s + 37) := by positivity
  have hKslow_nn : 0 ≤ K_slow := by dsimp only [K_slow]; positivity
  have hKfast_nn : 0 ≤ K_fast := by dsimp only [K_fast]; positivity
  have hK1_le : K_slow ≤ C_A := by dsimp only [C_A]; linarith [hKfast_nn]
  have hK2_le : K_fast ≤ C_A := by dsimp only [C_A]; linarith [hKslow_nn]
  have h1 : K_slow * (τ * b) ^ (-(4 * s + 18 : ℤ)) * (coarseMeshDiam hl hJ₀ ^ 2 + τ⁻¹) * hsNorm s ξ ≤
      C_A * ((τ * b) ^ (-(4 * s + 18 : ℤ)) * (coarseMeshDiam hl hJ₀ ^ 2 + τ⁻¹)) * hsNorm s ξ := by
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK1_le hθnn) htail_nn) hξnn
    linarith
  have h2 : K_fast * ((h : ℝ) + 1) ^ (4 * s + 37) * coarseMeshDiam hl hJ * hsNorm s ξ ≤
      C_A * (((h : ℝ) + 1) ^ (4 * s + 37) * coarseMeshDiam hl hJ) * hsNorm s ξ := by
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK2_le hH_nn) hd_nn) hξnn
    linarith
  linarith

/-- **Zero-`h`-Loss, Zero-`J₀`-Loss `H^s → H^s` Comparison of `sixTermMatA1` vs `nativeMatA1`:**
combines cumulant replacement (`fiveVar_wtPM_hs_op_le`) + native cell-average comparison (`fiveVarId_nativeK4_sub_integral_hs_le`). -/
theorem sixTerms_A1_sub_native_hs_le {lam : ℝ} (hl : 0 < lam) (s : ℕ) :
    ∃ C_A1 : ℝ, 0 < C_A1 ∧ ∀ {J₀ J : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J) {τ b : ℝ},
      1 ≤ τ → 0 < b → τ * b ≤ 1 →
      ∀ (m : List (Fin J₀) → ℂ) {ε_4 : ℝ} (hε4 : 0 ≤ ε_4)
        (hm4 : ∀ α : Fin 4 → Fin J₀, ‖normCumulantArray J₀ m 4 α - nativeCumulantCellAvg hl hJ₀ 4 α‖ ≤ ε_4)
        (h : ℕ) (ξ : HeadIdx4 h → ℂ),
        hsNorm s (fun idx₁ : HeadIdx4 h => ∑ idx₂ : HeadIdx4 h,
          (sixTermMatA1 hl hJ (wtPM_pos hl hJ₀ hJ τ b) m idx₁ idx₂ - (nativeMatA1 hl h (τ * b) idx₁ idx₂ : ℂ)) * ξ idx₂) ≤
          C_A1 * ((τ * b) ^ (-(4 * s + 18 : ℤ)) * (ε_4 + coarseMeshDiam hl hJ₀ ^ 2 + τ⁻¹) +
                  ((h : ℝ) + 1) ^ (4 * s + 37) * (1 + ε_4) * coarseMeshDiam hl hJ) * hsNorm s ξ := by
  obtain ⟨C5, hC5_pos, hfive⟩ := fiveVar_wtPM_hs_op_le hl s (Equiv.refl (Fin 4)) (1 : Fin 4)
  obtain ⟨CA, hCA_pos, hnat⟩ := fiveVarId_nativeK4_sub_integral_hs_le hl s false
  refine ⟨16 * C5 + CA + 1, by positivity, fun {J₀ J} hJ₀ hJ {τ b} hτ hb hθ1 m {ε_4} hε4 hm4 h ξ => ?_⟩
  have hθpos : 0 < τ * b := mul_pos (by linarith) hb
  let c (α : Fin 5 → Fin J₀) : ℂ :=
    16 * (normCumulantArray J₀ m 4 ![α 0, α 4, α 2, α 1] - nativeCumulantCellAvg hl hJ₀ 4 ![α 0, α 4, α 2, α 1])
  have hc : ∀ α, ‖c α‖ ≤ 16 * ε_4 := fun α => by
    dsimp only [c]; rw [norm_mul, show ‖(16 : ℂ)‖ = 16 by norm_num]
    exact mul_le_mul_of_nonneg_left (hm4 _) (by norm_num)
  have h5 := hfive hJ₀ hJ hτ hb hθ1 c (by positivity : 0 ≤ 16 * ε_4) hc h ξ
  have hA := hnat hJ₀ hJ hτ hb hθ1 h ξ
  -- Show `sixTermMatA1 - M5_nat = M5(c)` by reindexing `(u, v, w, t, w') ↦ z = ![u, w', t, v, w]` and `nativeCumulantCellAvg_four_A1`!
  let M5_nat (idx₁ idx₂ : HeadIdx4 h) : ℂ :=
    16 * ∑ α : Fin 5 → Fin J₀, nativeCumulantCellAvg hl hJ₀ 4 (fun j => α (aKapSlot false j)) *
      ((∑ a : Fin 5 → Fin J,
          fullDressedBasis4 lam idx₁.val (newCellRep hl hJ (a 0)) (newCellRep hl hJ (a 1))
            (newCellRep hl hJ (a 2)) (newCellRep hl hJ (a 3)) *
          fullDressedBasis4 lam idx₂.val (newCellRep hl hJ (a (aSlotN false 0))) (newCellRep hl hJ (a (aSlotN false 1)))
            (newCellRep hl hJ (a (aSlotN false 2))) (newCellRep hl hJ (a (aSlotN false 3))) *
          ∏ k : Fin 5, wtPM_pos hl hJ₀ hJ τ b (α k, a k) : ℝ) : ℂ)
  let M5_err (idx₁ idx₂ : HeadIdx4 h) : ℂ :=
    ∑ α : Fin 5 → Fin J₀, c α *
      ((∑ a : Fin 5 → Fin J,
          fullDressedBasis4 lam idx₁.val (newCellRep hl hJ (a ((0 : Fin 4).castSucc))) (newCellRep hl hJ (a ((1 : Fin 4).castSucc)))
            (newCellRep hl hJ (a ((2 : Fin 4).castSucc))) (newCellRep hl hJ (a ((3 : Fin 4).castSucc))) *
          fullDressedBasis4 lam idx₂.val
            (newCellRep hl hJ (a (if (0 : Fin 4) = (Equiv.refl (Fin 4)) 1 then (4 : Fin 5) else ((Equiv.refl (Fin 4)).symm 0).castSucc)))
            (newCellRep hl hJ (a (if (1 : Fin 4) = (Equiv.refl (Fin 4)) 1 then (4 : Fin 5) else ((Equiv.refl (Fin 4)).symm 1).castSucc)))
            (newCellRep hl hJ (a (if (2 : Fin 4) = (Equiv.refl (Fin 4)) 1 then (4 : Fin 5) else ((Equiv.refl (Fin 4)).symm 2).castSucc)))
            (newCellRep hl hJ (a (if (3 : Fin 4) = (Equiv.refl (Fin 4)) 1 then (4 : Fin 5) else ((Equiv.refl (Fin 4)).symm 3).castSucc))) *
          ∏ k : Fin 5, wtPM_pos hl hJ₀ hJ τ b (α k, a k) : ℝ) : ℂ)
  have hmat_split : ∀ idx₁ idx₂ : HeadIdx4 h,
      sixTermMatA1 hl hJ (wtPM_pos hl hJ₀ hJ τ b) m idx₁ idx₂ - M5_nat idx₁ idx₂ = M5_err idx₁ idx₂ := by
    intro idx₁ idx₂
    have hcs : (0 : Fin 4).castSucc = (0 : Fin 5) ∧ (1 : Fin 4).castSucc = (1 : Fin 5) ∧
        (2 : Fin 4).castSucc = (2 : Fin 5) ∧ (3 : Fin 4).castSucc = (3 : Fin 5) := by decide
    have hsn1 : aSlotN false 0 = 0 ∧ aSlotN false 1 = 4 ∧ aSlotN false 2 = 2 ∧ aSlotN false 3 = 3 := by decide
    have hsn2 : (if (0 : Fin 4) = (Equiv.refl (Fin 4)) 1 then (4 : Fin 5) else ((Equiv.refl (Fin 4)).symm 0).castSucc) = 0 ∧
        (if (1 : Fin 4) = (Equiv.refl (Fin 4)) 1 then (4 : Fin 5) else ((Equiv.refl (Fin 4)).symm 1).castSucc) = 4 ∧
        (if (2 : Fin 4) = (Equiv.refl (Fin 4)) 1 then (4 : Fin 5) else ((Equiv.refl (Fin 4)).symm 2).castSucc) = 2 ∧
        (if (3 : Fin 4) = (Equiv.refl (Fin 4)) 1 then (4 : Fin 5) else ((Equiv.refl (Fin 4)).symm 3).castSucc) = 3 := by decide
    have hkap : ∀ α : Fin 5 → Fin J₀,
        nativeCumulantCellAvg hl hJ₀ 4 (fun j => α (aKapSlot false j)) =
        nativeCumulantCellAvg hl hJ₀ 4 ![α 0, α 4, α 2, α 1] := fun α => by
      have h1 : (fun j : Fin 4 => α (aKapSlot false j)) = ![α 0, α 1, α 2, α 4] := by
        funext j; fin_cases j <;> rfl
      rw [h1, nativeCumulantCellAvg_four_A1 hl hJ₀ (α 0) (α 1) (α 2) (α 4)]
    have hMsum : M5_err idx₁ idx₂ + M5_nat idx₁ idx₂ = sixTermMatA1 hl hJ (wtPM_pos hl hJ₀ hJ τ b) m idx₁ idx₂ := by
      dsimp only [M5_err, M5_nat]
      rw [hcs.1, hcs.2.1, hcs.2.2.1, hcs.2.2.2, hsn1.1, hsn1.2.1, hsn1.2.2.1, hsn1.2.2.2,
        hsn2.1, hsn2.2.1, hsn2.2.2.1, hsn2.2.2.2, Finset.mul_sum, ← Finset.sum_add_distrib]
      let S_a (α : Fin 5 → Fin J₀) : ℂ :=
        ((∑ a : Fin 5 → Fin J,
            fullDressedBasis4 lam idx₁.val (newCellRep hl hJ (a 0)) (newCellRep hl hJ (a 1))
              (newCellRep hl hJ (a 2)) (newCellRep hl hJ (a 3)) *
            fullDressedBasis4 lam idx₂.val (newCellRep hl hJ (a 0)) (newCellRep hl hJ (a 4))
              (newCellRep hl hJ (a 2)) (newCellRep hl hJ (a 3)) *
            ∏ k : Fin 5, wtPM_pos hl hJ₀ hJ τ b (α k, a k) : ℝ) : ℂ)
      have hcomb : (∑ α : Fin 5 → Fin J₀,
            (c α * S_a α + 16 * (nativeCumulantCellAvg hl hJ₀ 4 (fun j => α (aKapSlot false j)) * S_a α))) =
          ∑ α : Fin 5 → Fin J₀, (16 * normCumulantArray J₀ m 4 ![α 0, α 4, α 2, α 1]) * S_a α :=
        Finset.sum_congr rfl fun α _ => by dsimp only [c]; rw [hkap α]; ring
      rw [hcomb]; dsimp only [S_a]
      let e5 : (Fin 5 → Fin J₀ × Fin J) ≃ ((Fin 5 → Fin J₀) × (Fin 5 → Fin J)) := Equiv.arrowProdEquivProdArrow _ _ _
      let eTuple : ((Fin J₀ × Fin J) × (Fin J₀ × Fin J) × (Fin J₀ × Fin J) × (Fin J₀ × Fin J) × (Fin J₀ × Fin J)) ≃
          (Fin 5 → Fin J₀ × Fin J) :=
        { toFun := fun p => ![p.1, p.2.2.2.2, p.2.2.2.1, p.2.1, p.2.2.1]
          invFun := fun z => (z 0, z 3, z 4, z 2, z 1)
          left_inv := fun ⟨u, v, w, t, w'⟩ => rfl
          right_inv := fun z => by funext k; fin_cases k <;> rfl }
      simp_rw [Complex.ofReal_sum, Finset.mul_sum]
      rw [← Fintype.sum_prod_type', ← e5.sum_comp, ← eTuple.sum_comp]
      unfold sixTermMatA1; simp_rw [Finset.mul_sum]
      have h5sum : ∀ g : ((Fin J₀ × Fin J) × (Fin J₀ × Fin J) × (Fin J₀ × Fin J) × (Fin J₀ × Fin J) × (Fin J₀ × Fin J)) → ℂ,
          (∑ p, g p) = ∑ u, ∑ v, ∑ w, ∑ t, ∑ w', g (u, v, w, t, w') := fun g => by
        rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun _ _ => by
          rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun _ _ => by
            rw [Fintype.sum_prod_type]; exact Finset.sum_congr rfl fun _ _ => Fintype.sum_prod_type _
      rw [h5sum]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
        Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun w' _ => ?_
      have h0 : (![u, w', t, v, w] : Fin 5 → Fin J₀ × Fin J) 0 = u := rfl
      have h1 : (![u, w', t, v, w] : Fin 5 → Fin J₀ × Fin J) 1 = w' := rfl
      have h2 : (![u, w', t, v, w] : Fin 5 → Fin J₀ × Fin J) 2 = t := rfl
      have h3 : (![u, w', t, v, w] : Fin 5 → Fin J₀ × Fin J) 3 = v := rfl
      have h4 : (![u, w', t, v, w] : Fin 5 → Fin J₀ × Fin J) 4 = w := rfl
      dsimp only [e5, eTuple, Equiv.coe_fn_mk, Equiv.arrowProdEquivProdArrow]
      rw [Fin.prod_univ_five]
      simp only [h0, h1, h2, h3, h4, Complex.ofReal_mul]; ring
    exact sub_eq_of_eq_add hMsum.symm
  have hvec : (fun idx₁ : HeadIdx4 h => ∑ idx₂ : HeadIdx4 h,
        (sixTermMatA1 hl hJ (wtPM_pos hl hJ₀ hJ τ b) m idx₁ idx₂ - (nativeMatA1 hl h (τ * b) idx₁ idx₂ : ℂ)) * ξ idx₂) =
      fun idx₁ => (∑ idx₂ : HeadIdx4 h, M5_err idx₁ idx₂ * ξ idx₂) +
        (∑ idx₂ : HeadIdx4 h, (M5_nat idx₁ idx₂ - (nativeMatA1 hl h (τ * b) idx₁ idx₂ : ℂ)) * ξ idx₂) := by
    funext idx₁; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun idx₂ _ => by rw [← hmat_split idx₁ idx₂]; ring
  rw [hvec]
  have hθle : (τ * b) ^ (-(4 * s + 16 : ℤ)) ≤ (τ * b) ^ (-(4 * s + 18 : ℤ)) := by
    rw [_root_.zpow_neg, _root_.zpow_neg]; exact inv_anti₀ (zpow_pos hθpos _) (by
      exact_mod_cast pow_le_pow_of_le_one hθpos.le hθ1 (by omega : 4 * s + 16 ≤ 4 * s + 18))
  have hθnn := zpow_nonneg hθpos.le (-(4 * s + 18 : ℤ))
  have hd_nn := coarseMeshDiam_nonneg hl hJ; have hξnn := hsNorm_nonneg s ξ
  have hH_nn : (0 : ℝ) ≤ ((h : ℝ) + 1) ^ (4 * s + 37) := by positivity
  have htail_nn : 0 ≤ coarseMeshDiam hl hJ₀ ^ 2 + τ⁻¹ := by positivity
  refine (hsNorm_add_le s _ _).trans ((add_le_add h5 hA).trans ?_)
  have h5' : C5 * (16 * ε_4) * ((τ * b) ^ (-(4 * s + 16 : ℤ)) + ((h : ℝ) + 1) ^ (4 * s + 37) * coarseMeshDiam hl hJ) * hsNorm s ξ ≤
      16 * C5 * ((τ * b) ^ (-(4 * s + 18 : ℤ)) * (ε_4 + coarseMeshDiam hl hJ₀ ^ 2 + τ⁻¹) +
        ((h : ℝ) + 1) ^ (4 * s + 37) * (1 + ε_4) * coarseMeshDiam hl hJ) * hsNorm s ξ := by
    have h1 : ε_4 * (τ * b) ^ (-(4 * s + 16 : ℤ)) ≤ (τ * b) ^ (-(4 * s + 18 : ℤ)) * (ε_4 + coarseMeshDiam hl hJ₀ ^ 2 + τ⁻¹) :=
      (mul_le_mul_of_nonneg_left hθle hε4).trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left (by linarith) hθnn)
    have h2 : ε_4 * (((h : ℝ) + 1) ^ (4 * s + 37) * coarseMeshDiam hl hJ) ≤
        ((h : ℝ) + 1) ^ (4 * s + 37) * (1 + ε_4) * coarseMeshDiam hl hJ := by
      have := mul_le_mul_of_nonneg_right (by linarith : ε_4 ≤ 1 + ε_4) (mul_nonneg hH_nn hd_nn)
      linarith
    have h12 := mul_le_mul_of_nonneg_left (add_le_add h1 h2) (mul_nonneg (by positivity : (0 : ℝ) ≤ 16 * C5) hξnn)
    linarith
  have hA' : CA * ((τ * b) ^ (-(4 * s + 18 : ℤ)) * (coarseMeshDiam hl hJ₀ ^ 2 + τ⁻¹) +
        ((h : ℝ) + 1) ^ (4 * s + 37) * coarseMeshDiam hl hJ) * hsNorm s ξ ≤
      CA * ((τ * b) ^ (-(4 * s + 18 : ℤ)) * (ε_4 + coarseMeshDiam hl hJ₀ ^ 2 + τ⁻¹) +
        ((h : ℝ) + 1) ^ (4 * s + 37) * (1 + ε_4) * coarseMeshDiam hl hJ) * hsNorm s ξ := by
    have h1 : (τ * b) ^ (-(4 * s + 18 : ℤ)) * (coarseMeshDiam hl hJ₀ ^ 2 + τ⁻¹) ≤
        (τ * b) ^ (-(4 * s + 18 : ℤ)) * (ε_4 + coarseMeshDiam hl hJ₀ ^ 2 + τ⁻¹) :=
      mul_le_mul_of_nonneg_left (by linarith) hθnn
    have h2 : ((h : ℝ) + 1) ^ (4 * s + 37) * coarseMeshDiam hl hJ ≤
        ((h : ℝ) + 1) ^ (4 * s + 37) * (1 + ε_4) * coarseMeshDiam hl hJ := by
      have := mul_le_mul_of_nonneg_right (by linarith : (1 : ℝ) ≤ 1 + ε_4) (mul_nonneg hH_nn hd_nn)
      linarith
    have h12 := mul_le_mul_of_nonneg_left (add_le_add h1 h2) (mul_nonneg hCA_pos.le hξnn)
    linarith
  have hpos_term : 0 ≤ ((τ * b) ^ (-(4 * s + 18 : ℤ)) * (ε_4 + coarseMeshDiam hl hJ₀ ^ 2 + τ⁻¹) +
      ((h : ℝ) + 1) ^ (4 * s + 37) * (1 + ε_4) * coarseMeshDiam hl hJ) * hsNorm s ξ :=
    mul_nonneg (add_nonneg (mul_nonneg hθnn (by linarith)) (mul_nonneg (mul_nonneg hH_nn (by linarith)) hd_nn)) hξnn
  linarith

/-- **Zero-`h`-Loss, Zero-`J₀`-Loss `H^s → H^s` Comparison of `sixTermMatA2` vs `nativeMatA2`:**
exact mirror of `sixTerms_A1_sub_native_hs_le` at `isA2 = true`. -/
theorem sixTerms_A2_sub_native_hs_le {lam : ℝ} (hl : 0 < lam) (s : ℕ) :
    ∃ C_A2 : ℝ, 0 < C_A2 ∧ ∀ {J₀ J : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J) {τ b : ℝ},
      1 ≤ τ → 0 < b → τ * b ≤ 1 →
      ∀ (m : List (Fin J₀) → ℂ) {ε_4 : ℝ} (hε4 : 0 ≤ ε_4)
        (hm4 : ∀ α : Fin 4 → Fin J₀, ‖normCumulantArray J₀ m 4 α - nativeCumulantCellAvg hl hJ₀ 4 α‖ ≤ ε_4)
        (h : ℕ) (ξ : HeadIdx4 h → ℂ),
        hsNorm s (fun idx₁ : HeadIdx4 h => ∑ idx₂ : HeadIdx4 h,
          (sixTermMatA2 hl hJ (wtPM_pos hl hJ₀ hJ τ b) m idx₁ idx₂ - (nativeMatA2 hl h (τ * b) idx₁ idx₂ : ℂ)) * ξ idx₂) ≤
          C_A2 * ((τ * b) ^ (-(4 * s + 18 : ℤ)) * (ε_4 + coarseMeshDiam hl hJ₀ ^ 2 + τ⁻¹) +
                  ((h : ℝ) + 1) ^ (4 * s + 37) * (1 + ε_4) * coarseMeshDiam hl hJ) * hsNorm s ξ := by
  obtain ⟨C5, hC5_pos, hfive⟩ := fiveVar_wtPM_hs_op_le hl s (Equiv.refl (Fin 4)) (2 : Fin 4)
  obtain ⟨CA, hCA_pos, hnat⟩ := fiveVarId_nativeK4_sub_integral_hs_le hl s true
  refine ⟨16 * C5 + CA + 1, by positivity, fun {J₀ J} hJ₀ hJ {τ b} hτ hb hθ1 m {ε_4} hε4 hm4 h ξ => ?_⟩
  have hθpos : 0 < τ * b := mul_pos (by linarith) hb
  let c (α : Fin 5 → Fin J₀) : ℂ :=
    16 * (normCumulantArray J₀ m 4 ![α 1, α 4, α 3, α 2] - nativeCumulantCellAvg hl hJ₀ 4 ![α 1, α 4, α 3, α 2])
  have hc : ∀ α, ‖c α‖ ≤ 16 * ε_4 := fun α => by
    dsimp only [c]; rw [norm_mul, show ‖(16 : ℂ)‖ = 16 by norm_num]
    exact mul_le_mul_of_nonneg_left (hm4 _) (by norm_num)
  have h5 := hfive hJ₀ hJ hτ hb hθ1 c (by positivity : 0 ≤ 16 * ε_4) hc h ξ
  have hA := hnat hJ₀ hJ hτ hb hθ1 h ξ
  let M5_nat (idx₁ idx₂ : HeadIdx4 h) : ℂ :=
    16 * ∑ α : Fin 5 → Fin J₀, nativeCumulantCellAvg hl hJ₀ 4 (fun j => α (aKapSlot true j)) *
      ((∑ a : Fin 5 → Fin J,
          fullDressedBasis4 lam idx₁.val (newCellRep hl hJ (a 0)) (newCellRep hl hJ (a 1))
            (newCellRep hl hJ (a 2)) (newCellRep hl hJ (a 3)) *
          fullDressedBasis4 lam idx₂.val (newCellRep hl hJ (a (aSlotN true 0))) (newCellRep hl hJ (a (aSlotN true 1)))
            (newCellRep hl hJ (a (aSlotN true 2))) (newCellRep hl hJ (a (aSlotN true 3))) *
          ∏ k : Fin 5, wtPM_pos hl hJ₀ hJ τ b (α k, a k) : ℝ) : ℂ)
  let M5_err (idx₁ idx₂ : HeadIdx4 h) : ℂ :=
    ∑ α : Fin 5 → Fin J₀, c α *
      ((∑ a : Fin 5 → Fin J,
          fullDressedBasis4 lam idx₁.val (newCellRep hl hJ (a ((0 : Fin 4).castSucc))) (newCellRep hl hJ (a ((1 : Fin 4).castSucc)))
            (newCellRep hl hJ (a ((2 : Fin 4).castSucc))) (newCellRep hl hJ (a ((3 : Fin 4).castSucc))) *
          fullDressedBasis4 lam idx₂.val
            (newCellRep hl hJ (a (if (0 : Fin 4) = (Equiv.refl (Fin 4)) 2 then (4 : Fin 5) else ((Equiv.refl (Fin 4)).symm 0).castSucc)))
            (newCellRep hl hJ (a (if (1 : Fin 4) = (Equiv.refl (Fin 4)) 2 then (4 : Fin 5) else ((Equiv.refl (Fin 4)).symm 1).castSucc)))
            (newCellRep hl hJ (a (if (2 : Fin 4) = (Equiv.refl (Fin 4)) 2 then (4 : Fin 5) else ((Equiv.refl (Fin 4)).symm 2).castSucc)))
            (newCellRep hl hJ (a (if (3 : Fin 4) = (Equiv.refl (Fin 4)) 2 then (4 : Fin 5) else ((Equiv.refl (Fin 4)).symm 3).castSucc))) *
          ∏ k : Fin 5, wtPM_pos hl hJ₀ hJ τ b (α k, a k) : ℝ) : ℂ)
  have hmat_split : ∀ idx₁ idx₂ : HeadIdx4 h,
      sixTermMatA2 hl hJ (wtPM_pos hl hJ₀ hJ τ b) m idx₁ idx₂ - M5_nat idx₁ idx₂ = M5_err idx₁ idx₂ := by
    intro idx₁ idx₂
    have hcs : (0 : Fin 4).castSucc = (0 : Fin 5) ∧ (1 : Fin 4).castSucc = (1 : Fin 5) ∧
        (2 : Fin 4).castSucc = (2 : Fin 5) ∧ (3 : Fin 4).castSucc = (3 : Fin 5) := by decide
    have hsn1 : aSlotN true 0 = 0 ∧ aSlotN true 1 = 1 ∧ aSlotN true 2 = 4 ∧ aSlotN true 3 = 3 := by decide
    have hsn2 : (if (0 : Fin 4) = (Equiv.refl (Fin 4)) 2 then (4 : Fin 5) else ((Equiv.refl (Fin 4)).symm 0).castSucc) = 0 ∧
        (if (1 : Fin 4) = (Equiv.refl (Fin 4)) 2 then (4 : Fin 5) else ((Equiv.refl (Fin 4)).symm 1).castSucc) = 1 ∧
        (if (2 : Fin 4) = (Equiv.refl (Fin 4)) 2 then (4 : Fin 5) else ((Equiv.refl (Fin 4)).symm 2).castSucc) = 4 ∧
        (if (3 : Fin 4) = (Equiv.refl (Fin 4)) 2 then (4 : Fin 5) else ((Equiv.refl (Fin 4)).symm 3).castSucc) = 3 := by decide
    have hkap : ∀ α : Fin 5 → Fin J₀,
        nativeCumulantCellAvg hl hJ₀ 4 (fun j => α (aKapSlot true j)) =
        nativeCumulantCellAvg hl hJ₀ 4 ![α 1, α 4, α 3, α 2] := fun α => by
      have h1 : (fun j : Fin 4 => α (aKapSlot true j)) = ![α 1, α 2, α 3, α 4] := by
        funext j; fin_cases j <;> rfl
      rw [h1, nativeCumulantCellAvg_four_A1 hl hJ₀ (α 1) (α 2) (α 3) (α 4)]
    have hMsum : M5_err idx₁ idx₂ + M5_nat idx₁ idx₂ = sixTermMatA2 hl hJ (wtPM_pos hl hJ₀ hJ τ b) m idx₁ idx₂ := by
      dsimp only [M5_err, M5_nat]
      rw [hcs.1, hcs.2.1, hcs.2.2.1, hcs.2.2.2, hsn1.1, hsn1.2.1, hsn1.2.2.1, hsn1.2.2.2,
        hsn2.1, hsn2.2.1, hsn2.2.2.1, hsn2.2.2.2, Finset.mul_sum, ← Finset.sum_add_distrib]
      let S_a (α : Fin 5 → Fin J₀) : ℂ :=
        ((∑ a : Fin 5 → Fin J,
            fullDressedBasis4 lam idx₁.val (newCellRep hl hJ (a 0)) (newCellRep hl hJ (a 1))
              (newCellRep hl hJ (a 2)) (newCellRep hl hJ (a 3)) *
            fullDressedBasis4 lam idx₂.val (newCellRep hl hJ (a 0)) (newCellRep hl hJ (a 1))
              (newCellRep hl hJ (a 4)) (newCellRep hl hJ (a 3)) *
            ∏ k : Fin 5, wtPM_pos hl hJ₀ hJ τ b (α k, a k) : ℝ) : ℂ)
      have hcomb : (∑ α : Fin 5 → Fin J₀,
            (c α * S_a α + 16 * (nativeCumulantCellAvg hl hJ₀ 4 (fun j => α (aKapSlot true j)) * S_a α))) =
          ∑ α : Fin 5 → Fin J₀, (16 * normCumulantArray J₀ m 4 ![α 1, α 4, α 3, α 2]) * S_a α :=
        Finset.sum_congr rfl fun α _ => by dsimp only [c]; rw [hkap α]; ring
      rw [hcomb]; dsimp only [S_a]
      let e5 : (Fin 5 → Fin J₀ × Fin J) ≃ ((Fin 5 → Fin J₀) × (Fin 5 → Fin J)) := Equiv.arrowProdEquivProdArrow _ _ _
      let eTuple : ((Fin J₀ × Fin J) × (Fin J₀ × Fin J) × (Fin J₀ × Fin J) × (Fin J₀ × Fin J) × (Fin J₀ × Fin J)) ≃
          (Fin 5 → Fin J₀ × Fin J) :=
        { toFun := fun p => ![p.1, p.2.2.1, p.2.2.2.2, p.2.1, p.2.2.2.1]
          invFun := fun z => (z 0, z 3, z 1, z 4, z 2)
          left_inv := fun ⟨u, v, w, t, t'⟩ => rfl
          right_inv := fun z => by funext k; fin_cases k <;> rfl }
      simp_rw [Complex.ofReal_sum, Finset.mul_sum]
      rw [← Fintype.sum_prod_type', ← e5.sum_comp, ← eTuple.sum_comp]
      unfold sixTermMatA2; simp_rw [Finset.mul_sum]
      have h5sum : ∀ g : ((Fin J₀ × Fin J) × (Fin J₀ × Fin J) × (Fin J₀ × Fin J) × (Fin J₀ × Fin J) × (Fin J₀ × Fin J)) → ℂ,
          (∑ p, g p) = ∑ u, ∑ v, ∑ w, ∑ t, ∑ t', g (u, v, w, t, t') := fun g => by
        rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun _ _ => by
          rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun _ _ => by
            rw [Fintype.sum_prod_type]; exact Finset.sum_congr rfl fun _ _ => Fintype.sum_prod_type _
      rw [h5sum]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
        Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun t' _ => ?_
      have h0 : (![u, w, t', v, t] : Fin 5 → Fin J₀ × Fin J) 0 = u := rfl
      have h1 : (![u, w, t', v, t] : Fin 5 → Fin J₀ × Fin J) 1 = w := rfl
      have h2 : (![u, w, t', v, t] : Fin 5 → Fin J₀ × Fin J) 2 = t' := rfl
      have h3 : (![u, w, t', v, t] : Fin 5 → Fin J₀ × Fin J) 3 = v := rfl
      have h4 : (![u, w, t', v, t] : Fin 5 → Fin J₀ × Fin J) 4 = t := rfl
      dsimp only [e5, eTuple, Equiv.coe_fn_mk, Equiv.arrowProdEquivProdArrow]
      rw [Fin.prod_univ_five]
      simp only [h0, h1, h2, h3, h4, Complex.ofReal_mul]; ring
    exact sub_eq_of_eq_add hMsum.symm
  have hvec : (fun idx₁ : HeadIdx4 h => ∑ idx₂ : HeadIdx4 h,
        (sixTermMatA2 hl hJ (wtPM_pos hl hJ₀ hJ τ b) m idx₁ idx₂ - (nativeMatA2 hl h (τ * b) idx₁ idx₂ : ℂ)) * ξ idx₂) =
      fun idx₁ => (∑ idx₂ : HeadIdx4 h, M5_err idx₁ idx₂ * ξ idx₂) +
        (∑ idx₂ : HeadIdx4 h, (M5_nat idx₁ idx₂ - (nativeMatA2 hl h (τ * b) idx₁ idx₂ : ℂ)) * ξ idx₂) := by
    funext idx₁; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun idx₂ _ => by rw [← hmat_split idx₁ idx₂]; ring
  rw [hvec]
  have hθle : (τ * b) ^ (-(4 * s + 16 : ℤ)) ≤ (τ * b) ^ (-(4 * s + 18 : ℤ)) := by
    rw [_root_.zpow_neg, _root_.zpow_neg]; exact inv_anti₀ (zpow_pos hθpos _) (by
      exact_mod_cast pow_le_pow_of_le_one hθpos.le hθ1 (by omega : 4 * s + 16 ≤ 4 * s + 18))
  have hθnn := zpow_nonneg hθpos.le (-(4 * s + 18 : ℤ))
  have hd_nn := coarseMeshDiam_nonneg hl hJ; have hξnn := hsNorm_nonneg s ξ
  have hH_nn : (0 : ℝ) ≤ ((h : ℝ) + 1) ^ (4 * s + 37) := by positivity
  have htail_nn : 0 ≤ coarseMeshDiam hl hJ₀ ^ 2 + τ⁻¹ := by positivity
  refine (hsNorm_add_le s _ _).trans ((add_le_add h5 hA).trans ?_)
  have h5' : C5 * (16 * ε_4) * ((τ * b) ^ (-(4 * s + 16 : ℤ)) + ((h : ℝ) + 1) ^ (4 * s + 37) * coarseMeshDiam hl hJ) * hsNorm s ξ ≤
      16 * C5 * ((τ * b) ^ (-(4 * s + 18 : ℤ)) * (ε_4 + coarseMeshDiam hl hJ₀ ^ 2 + τ⁻¹) +
        ((h : ℝ) + 1) ^ (4 * s + 37) * (1 + ε_4) * coarseMeshDiam hl hJ) * hsNorm s ξ := by
    have h1 : ε_4 * (τ * b) ^ (-(4 * s + 16 : ℤ)) ≤ (τ * b) ^ (-(4 * s + 18 : ℤ)) * (ε_4 + coarseMeshDiam hl hJ₀ ^ 2 + τ⁻¹) :=
      (mul_le_mul_of_nonneg_left hθle hε4).trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left (by linarith) hθnn)
    have h2 : ε_4 * (((h : ℝ) + 1) ^ (4 * s + 37) * coarseMeshDiam hl hJ) ≤
        ((h : ℝ) + 1) ^ (4 * s + 37) * (1 + ε_4) * coarseMeshDiam hl hJ := by
      have := mul_le_mul_of_nonneg_right (by linarith : ε_4 ≤ 1 + ε_4) (mul_nonneg hH_nn hd_nn)
      linarith
    have h12 := mul_le_mul_of_nonneg_left (add_le_add h1 h2) (mul_nonneg (by positivity : (0 : ℝ) ≤ 16 * C5) hξnn)
    linarith
  have hA' : CA * ((τ * b) ^ (-(4 * s + 18 : ℤ)) * (coarseMeshDiam hl hJ₀ ^ 2 + τ⁻¹) +
        ((h : ℝ) + 1) ^ (4 * s + 37) * coarseMeshDiam hl hJ) * hsNorm s ξ ≤
      CA * ((τ * b) ^ (-(4 * s + 18 : ℤ)) * (ε_4 + coarseMeshDiam hl hJ₀ ^ 2 + τ⁻¹) +
        ((h : ℝ) + 1) ^ (4 * s + 37) * (1 + ε_4) * coarseMeshDiam hl hJ) * hsNorm s ξ := by
    have h1 : (τ * b) ^ (-(4 * s + 18 : ℤ)) * (coarseMeshDiam hl hJ₀ ^ 2 + τ⁻¹) ≤
        (τ * b) ^ (-(4 * s + 18 : ℤ)) * (ε_4 + coarseMeshDiam hl hJ₀ ^ 2 + τ⁻¹) :=
      mul_le_mul_of_nonneg_left (by linarith) hθnn
    have h2 : ((h : ℝ) + 1) ^ (4 * s + 37) * coarseMeshDiam hl hJ ≤
        ((h : ℝ) + 1) ^ (4 * s + 37) * (1 + ε_4) * coarseMeshDiam hl hJ := by
      have := mul_le_mul_of_nonneg_right (by linarith : (1 : ℝ) ≤ 1 + ε_4) (mul_nonneg hH_nn hd_nn)
      linarith
    have h12 := mul_le_mul_of_nonneg_left (add_le_add h1 h2) (mul_nonneg hCA_pos.le hξnn)
    linarith
  have hpos_term : 0 ≤ ((τ * b) ^ (-(4 * s + 18 : ℤ)) * (ε_4 + coarseMeshDiam hl hJ₀ ^ 2 + τ⁻¹) +
      ((h : ℝ) + 1) ^ (4 * s + 37) * (1 + ε_4) * coarseMeshDiam hl hJ) * hsNorm s ξ :=
    mul_nonneg (add_nonneg (mul_nonneg hθnn (by linarith)) (mul_nonneg (mul_nonneg hH_nn (by linarith)) hd_nn)) hξnn
  linarith

end UnifiedA1A2

end SixBirdsBH.Replica.Gravitational.WallChart
