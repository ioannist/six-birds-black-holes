import SixBirdsBH.Replica.CanonicalMassTwoHeat

/-! The exact two-interaction coefficient of the half-dimension
canonical heat series on its native tracial source. -/
noncomputable section
open Finset
open scoped BigOperators

namespace SixBirdsBH.Replica

private def halfInsertionWords (k : ℕ) : Finset (Fin k → Fin 3) :=
  Finset.univ.filter fun l => (List.ofFn l).count 2 = 2

private def halfWeightedWord (lam β Φ g : ℝ) (l : List (Fin 3)) : SynchronizedAlgebra 3 :=
  (l.map fun a => canonicalHeatWeight lam (1/2) β Φ g a • FreeAlgebra.ι ℝ a).prod

def halfInsertionPower (lam β Φ g : ℝ) (k : ℕ) : ℝ :=
  ∑ l ∈ halfInsertionWords k, canonicalHeatTrace lam (1/2) (halfWeightedWord lam β Φ g (List.ofFn l))

theorem half_insertion_power_lt_two (lam β Φ g : ℝ) (k : ℕ) (hk : k < 2) :
    halfInsertionPower lam β Φ g k = 0 := by
  have he : halfInsertionWords k = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro l hl
    have hc : (List.ofFn l).count 2 = 2 := (Finset.mem_filter.mp hl).2
    have hlen := List.count_le_length (a := (2 : Fin 3)) (l := List.ofFn l)
    rw [hc,List.length_ofFn] at hlen
    omega
  simp [halfInsertionPower,he]

/-- The coefficient of the squared physical coupling in the calibrated
edge trace. The series uses two interaction letters on the same pair
field with the original conversion factor for each bank. -/
def canonicalHalfTwoInsertion (lam β Φ : ℝ) : ℝ :=
  Real.exp (-β/(Φ*lam^2)) / (canonicalHeatEdgeFactor lam)^2 *
    ∑' k : ℕ, halfInsertionPower lam β Φ 1 k / (k.factorial : ℝ)

private theorem canonical_half_word_weight (lam β Φ g : ℝ) (l : List (Fin 3)) :
    (l.map (canonicalHeatWeight lam (1/2) β Φ g)).prod =
      g^(l.count 2) * (l.map (canonicalHeatWeight lam (1/2) β Φ 1)).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons,List.prod_cons,ih]
    by_cases h : a = 2
    · subst a
      rw [List.count_cons_self,pow_succ]
      simp [canonicalHeatWeight]
      ring
    · rw [List.count_cons_of_ne h]
      simp only [canonicalHeatWeight,h,if_false]
      ring

private theorem canonical_half_insertion_scales (lam β Φ g : ℝ) (k : ℕ) :
    halfInsertionPower lam β Φ g k = g^2 * halfInsertionPower lam β Φ 1 k := by
  unfold halfInsertionPower halfWeightedWord
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l hl
  have hc : (List.ofFn l).count 2 = 2 := (Finset.mem_filter.mp hl).2
  rw [synchronized_weighted_word,synchronized_weighted_word,map_smul,map_smul,
    smul_eq_mul,smul_eq_mul,canonical_half_word_weight,hc,mul_assoc]

private theorem canonical_half_insertion_power_bounds (lam β Φ g : ℝ) (hlam : 0 < lam) (k : ℕ) :
    0 ≤ halfInsertionPower lam β Φ g k ∧
    halfInsertionPower lam β Φ g k ≤
      canonicalHeatTrace lam (1/2) ((canonicalHeatGenerator lam (1/2) β Φ g)^k) := by
  have hn (l : Fin k → Fin 3) :
      0 ≤ canonicalHeatTrace lam (1/2) (halfWeightedWord lam β Φ g (List.ofFn l)) :=
    synchronized_trace_weighted_word_nonneg _ (fun i j =>
      (canonical_heat_crossing_range lam (1/2) hlam (by norm_num) i j).1) _ _
  constructor
  · exact Finset.sum_nonneg fun l _ => hn l
  · unfold canonicalHeatTrace canonicalHeatGenerator
    rw [synchronized_trace_weighted_power_as_words]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun l _ _ => hn l

theorem canonical_half_insertion_summable (lam β Φ g : ℝ) (hlam : 0 < lam) :
    Summable (fun k : ℕ => halfInsertionPower lam β Φ g k/(k.factorial : ℝ)) := by
  have h := synchronized_trace_heat_summable (canonicalHeatCrossing lam (1/2))
    (canonical_heat_crossing_range lam (1/2) hlam (by norm_num)) (canonicalHeatWeight lam (1/2) β Φ g)
  apply h.of_nonneg_of_le
  · exact fun k => div_nonneg (canonical_half_insertion_power_bounds lam β Φ g hlam k).1 (by positivity)
  · exact fun k => div_le_div_of_nonneg_right
      (canonical_half_insertion_power_bounds lam β Φ g hlam k).2 (by positivity)

/-- The full calibrated interacting heat dominates its exact quadratic
coefficient for every real coupling. -/
theorem canonical_half_edge_ge_second (lam β Φ g : ℝ) (hlam : 0 < lam) (hlam₁ : lam ≤ 1) :
    g^2*canonicalHalfTwoInsertion lam β Φ ≤ canonicalEdgeHeat lam (1/2) β Φ g := by
  have hs := synchronized_trace_heat_summable (canonicalHeatCrossing lam (1/2))
    (canonical_heat_crossing_range lam (1/2) hlam (by norm_num)) (canonicalHeatWeight lam (1/2) β Φ g)
  have he := (canonical_half_insertion_summable lam β Φ g hlam).tsum_le_tsum
    (fun k => div_le_div_of_nonneg_right
      (canonical_half_insertion_power_bounds lam β Φ g hlam k).2 (by positivity)) hs
  have hscaled : (fun k : ℕ => halfInsertionPower lam β Φ g k/(k.factorial : ℝ)) =
      fun k : ℕ => g^2*(halfInsertionPower lam β Φ 1 k/(k.factorial : ℝ)) := by
    funext k
    rw [canonical_half_insertion_scales lam β Φ g k,mul_div_assoc]
  rw [hscaled,tsum_mul_left] at he
  have hD := (canonical_heat_edge_factor_range lam hlam hlam₁).1
  have hC : 0 ≤ Real.exp (-β/(Φ*lam^2)) / (canonicalHeatEdgeFactor lam)^2 := by positivity
  have hfinal := mul_le_mul_of_nonneg_left he hC
  unfold canonicalHalfTwoInsertion canonicalEdgeHeat canonicalBareHeat traceHeatSeries
  convert hfinal using 1 <;> ring

#print axioms canonical_half_insertion_summable
#print axioms canonical_half_edge_ge_second

end SixBirdsBH.Replica
