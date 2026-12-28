import SixBirdsBH.Replica.Gravitational.ThermalOrdinaryDiagonal

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.ThermalOrdinary
open SixBirdsBH.Access.ThermalCoolingHeralded SixBirdsQGGR SixBirdsBH.Replica.Scrambling Filter MeasureTheory Real
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology InnerProductSpace Kronecker ENNReal NNReal
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1300000
open scoped ComplexConjugate
open ThermalMark ThermalWindow
variable {x y u h s a b d φ κ β C R q : ℝ}
variable {μ t T δ ε : ℝ} {n : ℕ}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def toll (q R : ℝ) := 2*q*R*π + 8/R

theorem toll_pos (hq : 0 < q) (hr : 0 < R) : 0 < toll q R := by unfold toll;positivity

theorem weighted (f : ℝ → H) (hc : Continuous f) (hn : ∀ t, ‖f t‖ ≤ C) :
    Integrable (fun t => ohm t • f t) := by
  apply (ohm_int.norm.mul_const C).mono' (ohm_cont.smul hc).aestronglyMeasurable
  exact Eventually.of_forall fun t => by
    rw [norm_smul];exact mul_le_mul_of_nonneg_left (hn t) (norm_nonneg _)

theorem weighted_norm (f : ℝ → H) (hn : ∀ t, ‖f t‖ ≤ C) :
    ‖∫ r in Set.Ioi (0:ℝ), ohm r • f r‖ ≤ π*C := by
  have he := norm_integral_le_of_norm_le (f := fun t => ohm t • f t)
    ((ohm_int.norm.integrableOn (s := Set.Ioi 0)).mul_const C) (Eventually.of_forall fun r => by
    rw [norm_smul];exact mul_le_mul_of_nonneg_left (hn r) (norm_nonneg _))
  rwa [integral_mul_const,memory] at he

theorem cutoff (hq : 0 < q) (hr : 0 < R) (hu : R ≤ u)
    (f g : ℝ → H) (hf : Continuous f) (hg : Continuous g)
    (h₁ : ∀ r, ‖f r‖ ≤ 1) (h₂ : ∀ r, ‖g r‖ ≤ 1)
    (h : ∀ r, 0 ≤ r → ‖f r - g r‖ ≤ 2*q*r) :
    ‖(∫ r in Set.Ioc 0 u, ohm r • f r) -
      ∫ r in Set.Ioi (0:ℝ), ohm r • g r‖ ≤ toll q R := by
  let A := Set.Ioi (0:ℝ)
  let D := Set.Ioc (0:ℝ) u
  let E := Set.Ioi R
  let c (r : ℝ) := ‖ohm r‖ * (2*q*R)
  let e (r : ℝ) := ‖ohm r‖ * 2
  have hc : IntegrableOn c A := (ohm_int.norm.mul_const _).integrableOn
  have he : IntegrableOn (E.indicator e) A :=
    ((ohm_int.norm.mul_const _).indicator measurableSet_Ioi).integrableOn
  have hi : (∫ r in A, c r + E.indicator e r) ≤ toll q R := by
    rw [integral_add hc he,integral_indicator measurableSet_Ioi,Measure.restrict_restrict
      measurableSet_Ioi,Set.inter_eq_left.mpr (Set.Ioi_subset_Ioi hr.le)]
    unfold A c e toll
    rw [integral_mul_const,memory,integral_mul_const]
    rw [show (8:ℝ)/R = 2*(4/R) by ring]
    linarith [tail hr]
  have hD : D ⊆ A := Set.Ioc_subset_Ioi_self
  change ‖(∫ r in D, ohm r • f r) - ∫ r in A, ohm r • g r‖ ≤ _
  rw [← Set.inter_eq_left.mpr hD,← Measure.restrict_restrict measurableSet_Ioc,
    ← integral_indicator measurableSet_Ioc,←integral_sub
      (((weighted f hf h₁).indicator measurableSet_Ioc).integrableOn)
      (weighted g hg h₂).integrableOn]
  refine (norm_integral_le_of_norm_le (hc.add he) ?_).trans hi
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hdr
  have ha : 0 < r := hdr
  simp only [Pi.add_apply, c, e]
  rcases le_or_gt r R with hl|hl
  · have hm : r ∈ D := ⟨ha,hl.trans hu⟩
    rw [Set.indicator_of_mem hm,Set.indicator_of_notMem (show r ∉ E from not_lt.mpr hl),
      add_zero,←smul_sub,norm_smul]
    exact mul_le_mul_of_nonneg_left ((h r ha.le).trans (by gcongr)) (norm_nonneg _)
  rw [Set.indicator_of_mem (show r ∈ E from hl)]
  apply le_add_of_nonneg_of_le (by positivity)
  have ht : ‖D.indicator (fun r => ohm r • f r) r‖ ≤ ‖ohm r‖ := by
    by_cases hn : r ∈ D
    · rw [Set.indicator_of_mem hn,norm_smul]
      exact mul_le_of_le_one_right (norm_nonneg _) (h₁ _)
    rw [Set.indicator_of_notMem hn,norm_zero];exact norm_nonneg _
  apply (norm_sub_le _ _).trans
  rw [norm_smul,mul_two]
  exact add_le_add ht (mul_le_of_le_one_right (norm_nonneg _) (h₂ r))

#print axioms toll
#print axioms toll_pos
#print axioms weighted
#print axioms weighted_norm
#print axioms cutoff
end SixBirdsBH.Replica.Gravitational.ThermalOrdinary
