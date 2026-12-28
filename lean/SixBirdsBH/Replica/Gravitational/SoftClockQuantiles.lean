import SixBirdsBH.Replica.Gravitational.BohrThermalEmissionContinuumReturn

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.SoftClock
open Matrix Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Matrix BigOperators
set_option maxHeartbeats 1500000

open Real SixBirdsBH.Replica BohrThermalEmissionContinuumReturn

-- The density regularity arguments in BohrThermalEmissionContinuumReturn
-- are private. The normalization theorem there is public.
theorem chart_cont {lam : ℝ} (hlam : 0 < lam) :
    Continuous (canonicalQEdgeProbabilityDensity lam) := by
  have hcw : Continuous (canonicalQCircleWeight (T := 2 * Real.pi) lam) :=
    canonical_q_circle_weight_continuous lam hlam
  have hA : Continuous (fun u : ℝ => (↑(lam * u) : AddCircle (2 * Real.pi))) :=
    (AddCircle.continuous_mk' _).comp (continuous_const.mul continuous_id)
  have hEq : canonicalQEdgeProbabilityDensity lam =
      fun u => (lam / Real.pi) * (canonicalQCircleWeight lam (↑(lam * u) : AddCircle (2 * Real.pi))).re := by
    funext u
    rw [canonical_q_circle_weight_at_scaled_angle lam u hlam, Complex.ofReal_re]
    field_simp [hlam.ne', Real.pi_ne_zero]
  rw [hEq]
  exact continuous_const.mul (Complex.continuous_re.comp (hcw.comp hA))

theorem chart_nn {lam : ℝ} (hlam : 0 < lam) (u : ℝ) :
    0 ≤ canonicalQEdgeProbabilityDensity lam u := by
  rw [canonical_q_edge_density_calibration lam u hlam]
  have hp : 0 < canonicalHeatPochhammer lam := (canonical_heat_pochhammer_range lam hlam).1
  have hq : 0 < 1 - canonicalHeatQ lam := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hb : 0 < canonicalHeatEdgeFactor lam := by unfold canonicalHeatEdgeFactor; positivity
  unfold canonicalQEdgeDensity canonicalQGammaModSq
  positivity


variable {l : ℝ} {D : ℕ}

def cum (l x : ℝ) := ∫ u in (0:ℝ)..x, canonicalQEdgeProbabilityDensity l u

theorem upper (h : 0 < l) : cum l (π/l) = 1 := by
  rw [cum,intervalIntegral.integral_of_le (by positivity),
    ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  exact canonical_q_edge_density_integral_eq_one h

theorem cut_exists (h : 0 < l) {p : ℝ} (hp : p ∈ Icc (0:ℝ) 1) :
    ∃ x ∈ Icc (0:ℝ) (π/l), cum l x = p := by
  have hc : Continuous (cum l) :=
    intervalIntegral.continuous_primitive (chart_cont h).intervalIntegrable 0
  have ht := intermediate_value_Icc (show (0:ℝ) ≤ π/l by positivity) hc.continuousOn
  have h0 : cum l 0 = 0 := by simp [cum]
  rw [h0,upper h] at ht
  exact ht hp

def target (D n : ℕ) := 1 - ((min n D:ℕ) : ℝ)/D

theorem target_mem (hd : 0 < D) (n : ℕ) : target D n ∈ Icc (0:ℝ) 1 := by
  have hD : 0 < (D:ℝ) := by exact_mod_cast hd
  refine ⟨sub_nonneg.mpr ((div_le_one hD).mpr ?_),sub_le_self _ (by positivity)⟩
  exact_mod_cast min_le_right n D

def cut (h : 0 < l) (hd : 0 < D) (n : ℕ) :=
  Classical.choose (cut_exists h (target_mem hd n))

theorem quantile_at (h : 0 < l) (hd : 0 < D) (n : ℕ) (hn : n ≤ D) :
    cut h hd n ∈ Icc (0:ℝ) (π/l) ∧ cum l (cut h hd n) = 1-(n:ℝ)/D := by
  have hu := Classical.choose_spec (cut_exists h (target_mem hd n))
  exact ⟨hu.1,hu.2.trans (by rw [target,min_eq_left hn])⟩

/-- Raw x increases as the chart angle decreases. -/
def cell (h : 0 < l) (hd : 0 < D) (i : Fin D) :=
  Ioc (cut h hd (i.val+1)) (cut h hd i.val)

theorem mass (h : 0 < l) (hd : 0 < D) (i : Fin D) :
    cut h hd (i.val+1) < cut h hd i.val ∧
    (∫ u in cell h hd i, canonicalQEdgeProbabilityDensity l u) = (D:ℝ)⁻¹ := by
  obtain ⟨hl,hl'⟩ := quantile_at h hd (i.val+1) i.isLt
  obtain ⟨hr,hr'⟩ := quantile_at h hd i.val i.isLt.le
  let f := canonicalQEdgeProbabilityDensity l
  let a := cut h hd (i.val+1)
  let b := cut h hd i.val
  have he : (∫ u in a..b, f u) = (D:ℝ)⁻¹ := by
    have hw : cum l a + (∫ u in a..b, f u) = cum l b :=
      intervalIntegral.integral_add_adjacent_intervals
        ((chart_cont h).intervalIntegrable 0 a) ((chart_cont h).intervalIntegrable a b)
    unfold a b at hw ⊢
    rw [hl',hr'] at hw
    push_cast at hw
    rw [← one_div]
    linarith [show ((i.val:ℝ)+1)/D = (i.val:ℝ)/D + 1/D by ring]
  have lt : a < b := by
    by_contra! hle
    have hw := intervalIntegral.integral_nonneg (μ := volume) hle (fun u _ => chart_nn h u)
    rw [intervalIntegral.integral_symm, show (∫ u in a..b, canonicalQEdgeProbabilityDensity l u) =
      (D:ℝ)⁻¹ from he] at hw
    exact (not_lt.mpr hw) (neg_lt_zero.mpr (by positivity))
  rw [intervalIntegral.integral_of_le lt.le] at he
  exact ⟨lt,he⟩

#print axioms chart_cont
#print axioms chart_nn
#print axioms upper
#print axioms cut_exists
#print axioms target_mem
#print axioms quantile_at
#print axioms mass
end SixBirdsBH.Replica.Gravitational.SoftClock
