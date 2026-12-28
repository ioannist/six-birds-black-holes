import SixBirdsBH.Replica.Scrambling.GaussianFrames
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.MetricSpace.CoveringNumbers

/-! An explicit operator-norm small-ball mass on the finite unitary source. -/
noncomputable section
open scoped BigOperators ENNReal NNReal Matrix Matrix.Norms.L2Operator Function
open MeasureTheory Measure Metric Set

namespace SixBirdsBH.Replica.Scrambling
open SixBirdsQGGR

private theorem packing_card_le {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype ι] (center : ι → E) (hnorm : ∀ i, ‖center i‖ ≤ 1)
    (hsep : Pairwise fun i j => (1 / 512 : ℝ) ≤ dist (center i) (center j)) :
    (Fintype.card ι : ℝ) ≤ 1025 ^ Module.finrank ℝ E := by
  borelize E
  let μ : Measure E := Measure.addHaar
  let δ : ℝ := 1 / 1024
  have hδ : 0 < δ := by norm_num [δ]
  have hR : 0 < 1 + δ := by positivity
  let balls (i : ι) := ball (center i) δ
  have hdisjoint : Pairwise (Disjoint on balls) := by
    intro i j hij
    apply ball_disjoint_ball
    convert hsep hij using 1
    norm_num [δ]
  have hsubset : ⋃ i, balls i ⊆ ball (0 : E) (1 + δ) := by
    apply iUnion_subset
    intro i
    apply ball_subset_ball'
    rw [dist_zero_right]
    linarith [hnorm i]
  have hvol : (Fintype.card ι : ℝ≥0∞) * ENNReal.ofReal (δ ^ Module.finrank ℝ E) *
      μ (ball 0 1) ≤ ENNReal.ofReal ((1 + δ) ^ Module.finrank ℝ E) * μ (ball 0 1) := by
    calc
      _ = μ (⋃ i, balls i) := by
        rw [measure_iUnion hdisjoint fun _ => measurableSet_ball]
        simp only [balls, μ.addHaar_ball_of_pos _ hδ, tsum_fintype, Finset.sum_const,
          Finset.card_univ, nsmul_eq_mul, mul_assoc]
      _ ≤ μ (ball (0 : E) (1 + δ)) := measure_mono hsubset
      _ = _ := μ.addHaar_ball_of_pos _ hR
  have hratio := (ENNReal.mul_le_mul_iff_left
    (measure_ball_pos μ 0 zero_lt_one).ne' measure_ball_lt_top.ne).1 hvol
  have hreal := ENNReal.toReal_le_of_le_ofReal (pow_nonneg hR.le _) hratio
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (pow_nonneg hδ.le _)] at hreal
  apply (le_div_iff₀ (pow_pos hδ _)).mpr at hreal
  rw [← div_pow] at hreal
  norm_num [δ] at hreal
  exact hreal

variable {I : Type*} [Fintype I] [DecidableEq I]

local instance packingMatrixMeasurable : MeasurableSpace (CMatrix I I) := borel _
local instance packingMatrixBorel : BorelSpace (CMatrix I I) := ⟨rfl⟩

private theorem unitary_translate_ball (U V : Matrix.unitaryGroup I ℂ)
    (h : dist V U ≤ 1 / 512) : ‖(U⁻¹ * V).val - (1 : CMatrix I I)‖ < 1 / 256 := by
  have hUV : (U⁻¹ * V).val - 1 = (U⁻¹).val * (V.val - U.val) := by
    rw [mul_sub]
    congr 1
    exact congrArg Subtype.val (inv_mul_cancel U).symm
  rw [hUV]
  have hmul := (norm_mul_le (U⁻¹).val (V.val - U.val)).trans
    (mul_le_of_le_one_left (norm_nonneg _) (matrix_unitary_norm_le_one U⁻¹))
  have hdist : ‖V.val - U.val‖ = dist V U :=
    (dist_eq_norm V.val U.val).symm
  rw [hdist] at hmul
  exact (hmul.trans h).trans_lt (by norm_num)

set_option maxHeartbeats 800000 in
/-- Normalized Haar returns the radius `1/256` operator ball with an explicit
lower bound from a disjoint packing in the real matrix space. -/
theorem haar_identity_ball_bound :
    (1025 : ℝ)⁻¹ ^ (2 * Fintype.card I ^ 2) ≤
      (frameHaar {U : Matrix.unitaryGroup I ℂ | ‖U.val - (1 : CMatrix I I)‖ < 1 / 256}).toReal := by
  let G := Matrix.unitaryGroup I ℂ
  let E := CMatrix I I
  letI : CompactSpace G := matrixUnitary_compact
  letI : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ ℂ E
  let r : ℝ≥0 := 1 / 512
  let s : ℝ≥0 := 1 / 1024
  let μ : Measure G := frameHaar
  let B : Set G := {U | ‖U.val - (1 : E)‖ < 1 / 256}
  haveI : IsProbabilityMeasure μ := isProbabilityMeasure_frameHaar
  haveI : IsHaarMeasure μ := by unfold μ frameHaar; infer_instance
  obtain ⟨C, -, hCf, hC⟩ := exists_finite_isCover_of_isCompact (X := G)
    (ε := s) (by norm_num [s]) isCompact_univ
  have hp : packingNumber r (univ : Set G) ≠ ⊤ := by
    have h := (packingNumber_two_mul_le_externalCoveringNumber s (univ : Set G)).trans
      hC.externalCoveringNumber_le_encard
    have hr : 2 * s = r := by norm_num [r, s]
    rw [hr] at h
    exact ne_top_of_le_ne_top (Set.encard_ne_top_iff.mpr hCf) h
  let A := maximalSeparatedSet r (univ : Set G)
  have hAf : A.Finite := Set.encard_ne_top_iff.mp (by
    change (maximalSeparatedSet r (univ : Set G)).encard ≠ ⊤
    rw [encard_maximalSeparatedSet hp]
    exact hp)
  letI : Fintype A := hAf.fintype
  have hsep : IsSeparated (r : ℝ≥0∞) A := isSeparated_maximalSeparatedSet
  have hcard := packing_card_le (E := E) (fun U : A => U.val.val)
    (fun U => matrix_unitary_norm_le_one U.val) (by
      intro U V hne
      have h := hsep U.property V.property (Subtype.coe_injective.ne hne)
      have h' := ENNReal.toReal_mono (edist_ne_top U.val V.val) h.le
      simpa [edist_dist, r, dist_nonneg] using h')
  have hdim : Module.finrank ℝ E = 2 * Fintype.card I ^ 2 := by
    change Module.finrank ℝ (Matrix I I ℂ) = _
    rw [Module.finrank_matrix, Complex.finrank_real_complex]
    ring
  rw [hdim] at hcard
  have hcover : (univ : Set G) ⊆ ⋃ U : A, (fun V : G => U.val⁻¹ * V) ⁻¹' B := by
    intro V hV
    have hc := (isCover_maximalSeparatedSet hp).subset_iUnion_closedBall hV
    simp only [Set.mem_iUnion, Metric.mem_closedBall] at hc
    obtain ⟨U, hU, hVU⟩ := hc
    exact Set.mem_iUnion.mpr ⟨⟨U, hU⟩, unitary_translate_ball U V hVU⟩
  have hmass : (1 : ℝ≥0∞) ≤ (Fintype.card A : ℝ≥0∞) * μ B := by
    calc
      1 = μ univ := (measure_univ (μ := μ)).symm
      _ ≤ μ (⋃ U : A, (fun V : G => U.val⁻¹ * V) ⁻¹' B) := measure_mono hcover
      _ ≤ ∑' U : A, μ ((fun V : G => U.val⁻¹ * V) ⁻¹' B) := measure_iUnion_le _
      _ = _ := by
        simp only [measure_preimage_mul, tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hreal := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (measure_ne_top μ B)) hmass
  rw [ENNReal.toReal_one, ENNReal.toReal_mul, ENNReal.toReal_natCast] at hreal
  have hprod := hreal.trans (mul_le_mul_of_nonneg_right hcard ENNReal.toReal_nonneg)
  rw [inv_pow, inv_eq_one_div, div_le_iff₀ (by positivity), mul_comm]
  exact hprod

/-- The smaller explicit bound used in the original selected-source result. -/
theorem haar_identity_ball_source_bound (hI : 1 ≤ Fintype.card I) :
    (1 + 1024 * Real.sqrt (Fintype.card I : ℝ))⁻¹ ^ (2 * Fintype.card I ^ 2) ≤
      (frameHaar {U : Matrix.unitaryGroup I ℂ | ‖U.val - (1 : CMatrix I I)‖ < 1 / 256}).toReal := by
  apply le_trans _ (haar_identity_ball_bound (I := I))
  have hI' : (1 : ℝ) ≤ Fintype.card I := by exact_mod_cast hI
  have hs : (1 : ℝ) ≤ Real.sqrt (Fintype.card I : ℝ) := by
    simpa using Real.sqrt_le_sqrt hI'
  gcongr
  linarith

#print axioms haar_identity_ball_bound
#print axioms haar_identity_ball_source_bound

end SixBirdsBH.Replica.Scrambling
