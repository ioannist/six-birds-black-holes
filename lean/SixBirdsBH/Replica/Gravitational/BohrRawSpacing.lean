import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Analysis.SpecialFunctions.Exp

/-! Separation and normalization bounds for the ordered raw spectral
variables. The gap slab is measured by a unit-determinant shear. -/
noncomputable section
open Matrix Finset MeasureTheory Set
open scoped Matrix BigOperators ENNReal

namespace SixBirdsBH.Replica.Gravitational

def bohrOrderedSpectrum (D : ℕ) (lo hi : ℝ) : Set (Fin D → ℝ) :=
  {x | StrictMono x ∧ ∀ i, x i ∈ Set.Icc lo hi}

def bohrRawGapEvent {D : ℕ} (width : ℝ) (i j : Fin D) : Set (Fin D → ℝ) :=
  {x | x j - x i ∈ Set.Ioo 0 width}

theorem bohrOrderedSpectrum_measurable (D : ℕ) (lo hi : ℝ) :
    MeasurableSet (bohrOrderedSpectrum D lo hi) := by
  have h₁ (i j : Fin D) : MeasurableSet {x : Fin D → ℝ | x i < x j} :=
    measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j)
  have h₂ (i : Fin D) : MeasurableSet {x : Fin D → ℝ | x i ∈ Set.Icc lo hi} :=
    measurableSet_Icc.preimage (measurable_pi_apply i)
  change MeasurableSet {x | StrictMono x ∧ ∀ i, x i ∈ Set.Icc lo hi}
  rw [show {x : Fin D → ℝ | StrictMono x ∧ ∀ i, x i ∈ Set.Icc lo hi} =
    (⋂ i : Fin D, ⋂ j : Fin D, ⋂ _h : i < j, {x | x i < x j}) ∩
      ⋂ i : Fin D, {x | x i ∈ Set.Icc lo hi} by
      ext x
      simp only [mem_setOf_eq, Set.mem_inter_iff, mem_iInter, StrictMono]]
  exact (MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
    MeasurableSet.iInter fun _ => h₁ i j).inter (MeasurableSet.iInter h₂)

theorem bohr_raw_pair_gap_volume {D : ℕ} {lo hi width : ℝ}
    {i j : Fin D} (hij : i ≠ j) :
    volume (bohrOrderedSpectrum D lo hi ∩ bohrRawGapEvent width i j) ≤
      ENNReal.ofReal width * ENNReal.ofReal (hi - lo) ^ (D - 1) := by
  let t : Matrix.TransvectionStruct (Fin D) ℝ := ⟨j, i, hij.symm, -1⟩
  let F := Matrix.toLin' t.toMatrix
  let p (k : Fin D) := if k = j then Set.Ioo 0 width else Set.Icc lo hi
  have hp : MeasurableSet (Set.univ.pi p) :=
    .pi (Set.countable_univ) (fun k _ => by by_cases h : k = j <;> simp [p, h])
  have hF (x : Fin D → ℝ) (k : Fin D) :
      F x k = if k = j then x j - x i else x k := by
    change (t.toMatrix *ᵥ x) k = _
    by_cases h : k = j
    · subst k
      simp [t, Matrix.TransvectionStruct.toMatrix, Matrix.transvection, Matrix.add_mulVec,
        Matrix.single_mulVec, sub_eq_add_neg, add_comm]
    · simp [t, Matrix.TransvectionStruct.toMatrix, Matrix.transvection, Matrix.add_mulVec,
        Matrix.single_mulVec, h]
  have hs : bohrOrderedSpectrum D lo hi ∩ bohrRawGapEvent width i j ⊆ F ⁻¹' (Set.univ.pi p) := by
    rintro x ⟨hx, hx'⟩ k _
    rw [hF]
    by_cases h : k = j
    · simpa only [p, if_pos h] using hx'
    · simpa only [p, if_neg h] using hx.2 k
  refine (measure_mono hs).trans_eq ?_
  rw [(Real.volume_preserving_transvectionStruct t).measure_preimage hp.nullMeasurableSet, volume_pi_pi]
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j)]
  have hprod :
      (∏ k ∈ (Finset.univ : Finset (Fin D)).erase j, volume (p k)) =
        ENNReal.ofReal (hi - lo) ^ (D - 1) := by
    calc
      _ = ∏ _k ∈ (Finset.univ : Finset (Fin D)).erase j, ENNReal.ofReal (hi - lo) :=
        Finset.prod_congr rfl fun k hk => by simp [p, Finset.mem_erase.mp hk, Real.volume_Icc]
      _ = _ := by simp
  rw [hprod]
  simp [p, Real.volume_Ioo, mul_comm]

/-- Product over both orientations of each distinct pair. This is the
squared Vandermonde on the ordered spectrum. -/
def bohrRawVandermonde {D : ℕ} (x : Fin D → ℝ) : ℝ :=
  ∏ p ∈ (Finset.univ : Finset (Fin D)).offDiag, |x p.2 - x p.1|

theorem bohr_raw_vandermonde_ordered {D : ℕ} (x : Fin D → ℝ) (hx : StrictMono x) :
    bohrRawVandermonde x =
      ∏ p ∈ (Finset.univ : Finset (Fin D × Fin D)).filter (fun p => p.1 < p.2),
        (x p.2 - x p.1) ^ 2 := by
  let a := (Finset.univ : Finset (Fin D × Fin D)).filter (fun p => p.1 < p.2)
  let b := (Finset.univ : Finset (Fin D × Fin D)).filter (fun p => p.2 < p.1)
  let v (p : Fin D × Fin D) := |x p.2 - x p.1|
  have hU : (Finset.univ : Finset (Fin D)).offDiag = a ∪ b := by
    ext p
    simp only [Finset.mem_offDiag, Finset.mem_union, a, b, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · exact lt_or_gt_of_ne
    · rintro (h | h)
      · exact ne_of_lt h
      · exact ne_of_gt h
  have hd : Disjoint a b := by
    rw [Finset.disjoint_left]
    intro p hp hq
    exact (not_lt_of_ge ((Finset.mem_filter.mp hp).2).le) (Finset.mem_filter.mp hq).2
  have hSwap : (∏ p ∈ b, v p) = ∏ p ∈ a, v p := by
    exact Finset.prod_bij' (fun p _ => p.swap) (fun p _ => p.swap)
      (fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩)
      (fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩)
      (fun _ _ => rfl) (fun _ _ => rfl) (fun p _ => abs_sub_comm (x p.2) (x p.1))
  change (∏ p ∈ (Finset.univ : Finset (Fin D)).offDiag, v p) = _
  rw [hU, Finset.prod_union hd, hSwap, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  have h := hx (Finset.mem_filter.mp hp).2
  simp [v, abs_of_nonneg (sub_nonneg.mpr h.le), pow_two]

def bohrRawDensityWeight {D : ℕ} (V : ℝ → ℝ) (x : Fin D → ℝ) : ℝ :=
  Real.exp (-(D : ℝ) * ∑ i, V (x i)) * bohrRawVandermonde x

def bohrRawPartition (D : ℕ) (V : ℝ → ℝ) (lo hi : ℝ) : ℝ≥0∞ :=
  ∫⁻ x in bohrOrderedSpectrum D lo hi, ENNReal.ofReal (bohrRawDensityWeight V x)

private theorem bohr_raw_vandermonde_lower {D : ℕ} (x : Fin D → ℝ) {a : ℝ}
    (ha : 0 ≤ a) (hx : ∀ i j, i ≠ j → a ≤ |x j - x i|) :
    a ^ (D * D - D) ≤ bohrRawVandermonde x := by
  calc
    _ = ∏ _p ∈ (Finset.univ : Finset (Fin D)).offDiag, a := by
      simp [Finset.offDiag_card]
    _ ≤ _ := Finset.prod_le_prod (fun _ _ => ha) (fun p hp => hx p.1 p.2 (Finset.mem_offDiag.mp hp).2.2)

/-- Integrating on the explicit product grid proves the denominator lower
bound for the ordered raw source. The grid is a subset of the continuous
ordered wedge. -/
theorem bohr_raw_partition_lower {D : ℕ} (hD : 0 < D) (V : ℝ → ℝ) {lo hi M : ℝ}
    (hseg : lo < hi) (hV : ∀ x ∈ Set.Icc lo hi, V x ≤ M) :
    ENNReal.ofReal (Real.exp (-(D : ℝ) ^ 2 * M) * ((hi - lo) / (2 * D)) ^ (D * D)) ≤
      bohrRawPartition D V lo hi := by
  let w := (hi - lo) / (2 * (D : ℝ))
  have hD' : 0 < (D : ℝ) := by exact_mod_cast hD
  have hw : 0 < w := div_pos (sub_pos.mpr hseg) (by positivity)
  let L (i : Fin D) := lo + (2 * (i.val : ℝ) + 1 / 2) * w
  let U (i : Fin D) := L i + w
  let grid : Set (Fin D → ℝ) := Set.Icc L U
  have hlen : 2 * D * w = hi - lo := by dsimp [w]; field_simp
  have hgridInside : grid ⊆ bohrOrderedSpectrum D lo hi := by
    intro x hx
    constructor
    · intro i j hij
      have h : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast (show i.val + 1 ≤ j.val from hij)
      have hsep : U i + w ≤ L j := by dsimp [U, L]; nlinarith only [mul_le_mul_of_nonneg_right h hw.le]
      exact (lt_add_of_pos_right (x i) hw).trans_le ((add_le_add_left (hx.2 i) w).trans (hsep.trans (hx.1 j)))
    · intro i
      have h0 : 0 ≤ (i.val : ℝ) := by positivity
      have hl : lo ≤ L i := by dsimp [L]; linarith [mul_nonneg (by positivity : 0 ≤ 2 * (i.val : ℝ) + 1 / 2) hw.le]
      have hiD : (i.val : ℝ) + 1 ≤ D := by exact_mod_cast i.isLt
      have hu : U i ≤ hi := by
        dsimp [U, L]
        nlinarith only [mul_le_mul_of_nonneg_right hiD hw.le, hw, hlen]
      exact ⟨hl.trans (hx.1 i), (hx.2 i).trans hu⟩
  have hgridMass : volume grid = ENNReal.ofReal w ^ D := by
    rw [show grid = Set.Icc L U from rfl, Real.volume_Icc_pi]
    simp [U]
  have hWeight {x : Fin D → ℝ} (hx : x ∈ grid) :
      Real.exp (-(D : ℝ) ^ 2 * M) * w ^ (D * D - D) ≤ bohrRawDensityWeight V x := by
    have hVsum : (∑ i, V (x i)) ≤ (D : ℝ) * M := by
      simpa using (Finset.sum_le_sum (s := (Finset.univ : Finset (Fin D)))
        fun i _ => hV (x i) ((hgridInside hx).2 i))
    have hpot : -(D : ℝ) ^ 2 * M ≤ -(D : ℝ) * ∑ i, V (x i) := by
      nlinarith only [mul_le_mul_of_nonneg_left hVsum hD'.le]
    have hdiff (i j : Fin D) (hne : i ≠ j) : w ≤ |x j - x i| := by
      have haux {a b : Fin D} (hab : a < b) : w ≤ x b - x a := by
        have h : (a.val : ℝ) + 1 ≤ b.val := by exact_mod_cast (show a.val + 1 ≤ b.val from hab)
        have hsep : U a + w ≤ L b := by dsimp [U, L]; nlinarith only [mul_le_mul_of_nonneg_right h hw.le]
        linarith [hx.2 a, hx.1 b, hsep]
      rcases lt_or_gt_of_ne hne with h | h
      · exact (haux h).trans (le_abs_self _)
      · have ht := (haux h).trans (le_abs_self _)
        simpa [abs_sub_comm] using ht
    exact mul_le_mul (Real.exp_le_exp.mpr hpot) (bohr_raw_vandermonde_lower x hw.le hdiff)
      (by positivity) (Real.exp_pos _).le
  let c := Real.exp (-(D : ℝ) ^ 2 * M) * w ^ (D * D - D)
  have hD2 : D ≤ D * D := by
    have h : 1 ≤ D := by omega
    simpa using Nat.mul_le_mul_right D h
  calc
    _ = ENNReal.ofReal c * ENNReal.ofReal w ^ D := by
      rw [← ENNReal.ofReal_pow hw.le, ← ENNReal.ofReal_mul (by dsimp [c]; positivity)]
      congr 1
      dsimp [c, w]
      rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hD2]
    _ = ∫⁻ _x in grid, ENNReal.ofReal c := by simp [hgridMass]
    _ ≤ ∫⁻ x in grid, ENNReal.ofReal (bohrRawDensityWeight V x) := by
      refine setLIntegral_mono' (measurableSet_Icc) ?_
      intro x hx
      exact ENNReal.ofReal_le_ofReal (hWeight hx)
    _ ≤ _ := lintegral_mono' (Measure.restrict_mono hgridInside le_rfl) le_rfl

def bohrAdjacentLower {D : ℕ} (i : Fin (D - 1)) : Fin D := ⟨i.val, by omega⟩

def bohrAdjacentUpper {D : ℕ} (i : Fin (D - 1)) : Fin D := ⟨i.val + 1, by omega⟩

def bohrRawAdjacentGaps (D : ℕ) (width : ℝ) : Set (Fin D → ℝ) :=
  ⋃ i : Fin (D - 1), bohrRawGapEvent width (bohrAdjacentLower i) (bohrAdjacentUpper i)

theorem bohrRawAdjacentGaps_measurable (D : ℕ) (width : ℝ) :
    MeasurableSet (bohrRawAdjacentGaps D width) :=
  MeasurableSet.iUnion fun j =>
    measurableSet_Ioo.preimage ((measurable_pi_apply (bohrAdjacentUpper j)).sub
      (measurable_pi_apply (bohrAdjacentLower j)))

private theorem bohr_raw_adjacent_volume {D : ℕ} (hD : 0 < D) {lo hi width : ℝ}
    (hseg : lo ≤ hi) (hwidth : 0 ≤ width) :
    volume (bohrOrderedSpectrum D lo hi ∩ bohrRawAdjacentGaps D width) ≤
      ENNReal.ofReal ((D - 1 : ℝ) * width * (hi - lo) ^ (D - 1)) := by
  let box := bohrOrderedSpectrum D lo hi
  let event (i : Fin (D - 1)) := box ∩ bohrRawGapEvent width (bohrAdjacentLower i) (bohrAdjacentUpper i)
  have hEq : box ∩ bohrRawAdjacentGaps D width = ⋃ i, event i := by
    simp only [bohrRawAdjacentGaps, inter_iUnion, event]
  change volume (box ∩ bohrRawAdjacentGaps D width) ≤ _
  rw [hEq]
  calc
    _ ≤ ∑ i, volume (event i) := measure_iUnion_fintype_le _ _
    _ ≤ ∑ _i : Fin (D - 1), ENNReal.ofReal width * ENNReal.ofReal (hi - lo) ^ (D - 1) :=
      Finset.sum_le_sum fun i _ => bohr_raw_pair_gap_volume
        (fun h => by have := congrArg Fin.val h; dsimp [bohrAdjacentLower, bohrAdjacentUpper] at this; omega)
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (sub_nonneg.mpr hseg),
        ← ENNReal.ofReal_mul hwidth, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [Nat.cast_sub hD, Nat.cast_one, mul_assoc]

private theorem bohr_raw_weight_upper {D : ℕ} (V : ℝ → ℝ) {lo hi M : ℝ}
    (hV : ∀ x ∈ Set.Icc lo hi, -M ≤ V x) {x : Fin D → ℝ}
    (hx : x ∈ bohrOrderedSpectrum D lo hi) :
    bohrRawDensityWeight V x ≤ Real.exp ((D : ℝ) ^ 2 * M) * (hi - lo) ^ (D * D - D) := by
  have hsum : (D : ℝ) * (-M) ≤ ∑ i, V (x i) := by
    simpa using Finset.sum_le_sum (s := (univ : Finset (Fin D))) (fun i _ => hV (x i) (hx.2 i))
  have hExp : -(D : ℝ) * ∑ i, V (x i) ≤ (D : ℝ) ^ 2 * M := by
    nlinarith only [mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg D : (0 : ℝ) ≤ D)]
  have hProd : bohrRawVandermonde x ≤ (hi - lo) ^ (D * D - D) := by
    calc
      _ ≤ ∏ _p ∈ (Finset.univ : Finset (Fin D)).offDiag, (hi - lo) := by
        apply Finset.prod_le_prod (fun p _ => abs_nonneg _)
        intro p _
        exact abs_le.mpr ⟨by linarith [(hx.2 p.2).1, (hx.2 p.1).2],
          by linarith [(hx.2 p.2).2, (hx.2 p.1).1]⟩
      _ = _ := by simp [Finset.offDiag_card]
  exact mul_le_mul (Real.exp_le_exp.mpr hExp) hProd
    (Finset.prod_nonneg fun _ _ => abs_nonneg _) (Real.exp_pos _).le

/-- Ratio of the restricted gap integral to the ordered partition
function. The denominator estimate and Lebesgue slab bound are finite,
with no independence assumption on the adjacent gaps. -/
theorem bohr_raw_gap_probability {D : ℕ} (hD : 0 < D) (V : ℝ → ℝ) {lo hi M width : ℝ}
    (hseg : lo < hi) (hwidth : 0 ≤ width) (hV : ∀ x ∈ Set.Icc lo hi, |V x| ≤ M) :
    (∫⁻ x in bohrOrderedSpectrum D lo hi ∩ bohrRawAdjacentGaps D width,
      ENNReal.ofReal (bohrRawDensityWeight V x)) / bohrRawPartition D V lo hi ≤
      ENNReal.ofReal ((D - 1 : ℝ) * (width / (hi - lo)) *
        Real.exp (2 * (D : ℝ) ^ 2 * M) * (2 * (D : ℝ)) ^ (D * D)) := by
  let ℓ := hi - lo
  let w := ℓ / (2 * (D : ℝ))
  let E := Real.exp ((D : ℝ) ^ 2 * M)
  let box := bohrOrderedSpectrum D lo hi
  let event := box ∩ bohrRawAdjacentGaps D width
  have hℓ : 0 < ℓ := sub_pos.mpr hseg
  have hD' : 0 < (D : ℝ) := by exact_mod_cast hD
  have hw : 0 < w := div_pos hℓ (by positivity)
  have hD2 : D ≤ D * D := by simpa using Nat.mul_le_mul_right D (show 1 ≤ D by omega)
  have hVol := bohr_raw_adjacent_volume hD hseg.le hwidth
  have hm : MeasurableSet event := (bohrOrderedSpectrum_measurable D lo hi).inter
    (bohrRawAdjacentGaps_measurable D width)
  let num := E * ℓ ^ (D * D - D) * ((D - 1 : ℝ) * width * ℓ ^ (D - 1))
  let den := Real.exp (-(D : ℝ) ^ 2 * M) * w ^ (D * D)
  have hDen : 0 < den := by dsimp [den]; positivity
  have hN : (∫⁻ x in event, ENNReal.ofReal (bohrRawDensityWeight V x)) ≤ ENNReal.ofReal num := by
    calc
      _ ≤ ∫⁻ _x in event, ENNReal.ofReal (E * ℓ ^ (D * D - D)) :=
        setLIntegral_mono' hm fun x hx => ENNReal.ofReal_le_ofReal (bohr_raw_weight_upper V
          (fun y hy => (abs_le.mp (hV y hy)).1) hx.1)
      _ = ENNReal.ofReal (E * ℓ ^ (D * D - D)) * volume event := by simp
      _ ≤ _ := by
        change ENNReal.ofReal (E * ℓ ^ (D * D - D)) * volume event ≤
          ENNReal.ofReal ((E * ℓ ^ (D * D - D)) * ((D - 1 : ℝ) * width * ℓ ^ (D - 1)))
        rw [ENNReal.ofReal_mul (by positivity : 0 ≤ E * ℓ ^ (D * D - D))]
        exact mul_le_mul_right hVol _
  have hZ : ENNReal.ofReal den ≤ bohrRawPartition D V lo hi :=
    bohr_raw_partition_lower hD V hseg (fun x hx => (abs_le.mp (hV x hx)).2)
  have hRat :
      num / den = (D - 1 : ℝ) * (width / ℓ) *
        Real.exp (2 * (D : ℝ) ^ 2 * M) * (2 * (D : ℝ)) ^ (D * D) := by
    have hstep : D * D - D + (D - 1) + 1 = D * D := by omega
    have hpower : ℓ ^ (D * D - D) * ℓ ^ (D - 1) * ℓ = ℓ ^ (D * D) := by
      rw [← pow_add, ← pow_succ, hstep]
    have hEx : Real.exp (2 * (D : ℝ) ^ 2 * M) = E * E := by
      rw [show 2 * (D : ℝ) ^ 2 * M = (D : ℝ) ^ 2 * M + (D : ℝ) ^ 2 * M by ring,
        Real.exp_add]
    rw [hEx]
    unfold num den
    rw [show -(D : ℝ) ^ 2 * M = -((D : ℝ) ^ 2 * M) by ring, Real.exp_neg]
    change E * ℓ ^ (D * D - D) * ((D - 1 : ℝ) * width * ℓ ^ (D - 1)) /
      (E⁻¹ * (ℓ / (2 * (D : ℝ))) ^ (D * D)) = _
    rw [div_pow, ← hpower]
    have hE : E ≠ 0 := (Real.exp_pos _).ne'
    field_simp [hE, hℓ.ne', hD'.ne']
  exact (ENNReal.div_le_div hN hZ).trans_eq (by rw [← ENNReal.ofReal_div_of_pos hDen, hRat])

def bohrRawSafeSpacing (D : ℕ) (ℓ M : ℝ) : ℝ :=
  ℓ / ((D : ℝ) * (D - 1 : ℝ)) * Real.exp (-(2 * (D : ℝ) ^ 2 * M)) /
    (2 * (D : ℝ)) ^ (D * D)

/-- The specific before-input raw spacing threshold has failure
probability at most `1/D` for the normalized ordered density. -/
theorem bohr_raw_safe_spacing_probability {D : ℕ} (hD : 2 ≤ D) (V : ℝ → ℝ)
    {lo hi M : ℝ} (hseg : lo < hi) (hV : ∀ x ∈ Set.Icc lo hi, |V x| ≤ M) :
    let s := bohrRawSafeSpacing D (hi - lo) M
    (∫⁻ x in bohrOrderedSpectrum D lo hi ∩ bohrRawAdjacentGaps D s,
      ENNReal.ofReal (bohrRawDensityWeight V x)) / bohrRawPartition D V lo hi ≤
      ENNReal.ofReal (1 / (D : ℝ)) := by
  have hD' : (2 : ℝ) ≤ D := by exact_mod_cast hD
  have hD₀ : 0 < (D : ℝ) := by linarith
  have hD₁ : 0 < (D - 1 : ℝ) := by linarith
  have hℓ : 0 < hi - lo := sub_pos.mpr hseg
  have hs : 0 ≤ bohrRawSafeSpacing D (hi - lo) M := by unfold bohrRawSafeSpacing; positivity
  refine (bohr_raw_gap_probability (by omega) V hseg hs hV).trans_eq ?_
  congr 1
  unfold bohrRawSafeSpacing
  rw [Real.exp_neg]
  field_simp [hD₀.ne', hD₁.ne', hℓ.ne', (Real.exp_pos (2 * (D : ℝ) ^ 2 * M)).ne']

def bohrRawSpectrumLaw (D : ℕ) (V : ℝ → ℝ) (lo hi : ℝ) : Measure (Fin D → ℝ) :=
  (bohrRawPartition D V lo hi)⁻¹ • ((volume.restrict (bohrOrderedSpectrum D lo hi)).withDensity
    fun x => ENNReal.ofReal (bohrRawDensityWeight V x))

theorem bohr_raw_spectrum_law_apply {D : ℕ} (V : ℝ → ℝ) (lo hi : ℝ)
    {A : Set (Fin D → ℝ)} (hA : MeasurableSet A) :
    bohrRawSpectrumLaw D V lo hi A =
      (∫⁻ x in bohrOrderedSpectrum D lo hi ∩ A, ENNReal.ofReal (bohrRawDensityWeight V x)) /
        bohrRawPartition D V lo hi := by
  rw [bohrRawSpectrumLaw, Measure.smul_apply, withDensity_apply _ hA,
    Measure.restrict_restrict hA, inter_comm, smul_eq_mul, div_eq_mul_inv, mul_comm]

/-- On a nonempty finite wall with bounded potential, the original
normalized ordered law is a probability measure. -/
theorem bohr_raw_spectrum_probability {D : ℕ} (hD : 0 < D) (V : ℝ → ℝ) {lo hi M : ℝ}
    (hseg : lo < hi) (hV : ∀ x ∈ Set.Icc lo hi, |V x| ≤ M) :
    IsProbabilityMeasure (bohrRawSpectrumLaw D V lo hi) := by
  have hZpos : 0 < bohrRawPartition D V lo hi := by
    refine (ENNReal.ofReal_pos.mpr ?_).trans_le (bohr_raw_partition_lower hD V hseg
      fun x hx => (abs_le.mp (hV x hx)).2)
    exact mul_pos (Real.exp_pos _) (pow_pos (div_pos (sub_pos.mpr hseg)
      (mul_pos (by norm_num) (by exact_mod_cast hD))) _)
  let box := bohrOrderedSpectrum D lo hi
  have hbox : volume box < ∞ := by
    let A : Set (Fin D → ℝ) := Set.Icc (fun _ => lo) (fun _ => hi)
    have hsub : box ⊆ A := fun _ h => ⟨fun i => (h.2 i).1, fun i => (h.2 i).2⟩
    refine (measure_mono hsub).trans_lt ?_
    exact (by simp [A, Real.volume_Icc_pi] : volume A < ∞)
  have hZfin : bohrRawPartition D V lo hi < ∞ := by
    let b := ENNReal.ofReal (Real.exp ((D : ℝ) ^ 2 * M) * (hi - lo) ^ (D * D - D))
    have hle : bohrRawPartition D V lo hi ≤ b * volume box := by
      calc
        _ ≤ ∫⁻ _x in box, b := setLIntegral_mono' (bohrOrderedSpectrum_measurable D lo hi)
          fun _ hx => ENNReal.ofReal_le_ofReal (bohr_raw_weight_upper V
            (fun y hy => (abs_le.mp (hV y hy)).1) hx)
        _ = _ := by simp
    exact hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hbox)
  constructor
  rw [bohr_raw_spectrum_law_apply V lo hi MeasurableSet.univ, inter_univ]
  change bohrRawPartition D V lo hi / bohrRawPartition D V lo hi = 1
  exact ENNReal.div_self hZpos.ne' hZfin.ne

#print axioms bohr_raw_pair_gap_volume
#print axioms bohr_raw_vandermonde_ordered
#print axioms bohr_raw_partition_lower
#print axioms bohr_raw_gap_probability
#print axioms bohr_raw_safe_spacing_probability
#print axioms bohr_raw_spectrum_probability

end SixBirdsBH.Replica.Gravitational
