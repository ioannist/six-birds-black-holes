import Mathlib.MeasureTheory.Integral.Bochner.Basic

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.PacketSpread
open Matrix MeasureTheory Set Filter
open scoped ENNReal Topology Matrix BigOperators
set_option maxHeartbeats 1300000

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {F : Ω → ℝ} {C : ℝ}

theorem cutoff_int (h : Measurable F) (hn : ∀ x, 0 ≤ F x) (n : ℕ) :
    Integrable (fun x => min (F x) (n:ℝ)) μ := by
  refine Integrable.of_bound (h.min measurable_const).aestronglyMeasurable (n:ℝ)
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (le_min (hn _) (Nat.cast_nonneg _))]
  exact min_le_right _ _

/-- All the bounds may be checked on bounded, continuous truncations. -/
theorem lift_cutoff (h : Measurable F) (hn : ∀ x, 0 ≤ F x) (hc : 0 ≤ C)
    (ht : ∀ n : ℕ, (∫ x, min (F x) (n:ℝ) ∂μ) ≤ C) :
    Integrable F μ ∧ (∫ x, F x ∂μ) ≤ C := by
  let T (n : ℕ) (x : Ω) := ENNReal.ofReal (min (F x) (n:ℝ))
  have hm (n : ℕ) : Measurable (T n) := (h.min measurable_const).ennreal_ofReal
  have hmo : Monotone T := by
    intro m n hmn x
    exact ENNReal.ofReal_le_ofReal (min_le_min le_rfl (Nat.cast_le.mpr hmn))
  have he (x : Ω) : ENNReal.ofReal (F x) = ⨆ n, T n x := by
    obtain ⟨n,hx⟩ := exists_nat_ge (F x)
    refine le_antisymm ?_ (iSup_le fun k => ENNReal.ofReal_le_ofReal (min_le_left _ _))
    exact le_iSup_of_le n (by unfold T; rw [min_eq_left hx])
  have hb : (∫⁻ x, ENNReal.ofReal (F x) ∂μ) ≤ ENNReal.ofReal C := by
    simp_rw [he]
    rw [lintegral_iSup hm hmo]
    refine iSup_le fun n => ?_
    have hp : (0 : Ω → ℝ) ≤ᵐ[μ] (fun x => min (F x) (n:ℝ)) :=
      ae_of_all _ fun x => le_min (hn _) (Nat.cast_nonneg _)
    exact (ofReal_integral_eq_lintegral_ofReal (cutoff_int h hn n) hp).symm.le.trans
      (ENNReal.ofReal_le_ofReal (ht n))
  have hi := integrable_toReal_of_lintegral_ne_top h.ennreal_ofReal.aemeasurable
    (hb.trans_lt ENNReal.ofReal_lt_top).ne
  simp only [ENNReal.toReal_ofReal (hn _)] at hi
  refine ⟨hi,(ENNReal.ofReal_le_ofReal_iff hc).mp ?_⟩
  rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hn)]
  exact hb

theorem cutoff_error (hi : Integrable F μ) (hn : ∀ x, 0 ≤ F x)
    (h : Measurable F) (hi2 : Integrable (fun x => (F x)^2) μ)
    (ht : (∫ x, (F x)^2 ∂μ) ≤ C) {n : ℕ} (hN : 0 < (n:ℝ)) :
    |(∫ x, F x ∂μ) - ∫ x, min (F x) (n:ℝ) ∂μ| ≤ C / n := by
  have hk := cutoff_int (μ := μ) h hn n
  rw [abs_of_nonneg (sub_nonneg.mpr (integral_mono hk hi fun _ => min_le_left _ _)),
    le_div_iff₀ hN, ← integral_sub hi hk, ← integral_mul_const]
  refine (integral_mono ((hi.sub hk).mul_const _) hi2 ?_).trans ht
  intro x
  change (F x-min (F x) (n:ℝ))*n ≤ (F x)^2
  rcases le_total (F x) (n:ℝ) with hx|hx
  · rw [min_eq_left hx,sub_self,zero_mul]
    exact sq_nonneg _
  · rw [min_eq_right hx,sq]
    exact mul_le_mul (sub_le_self _ hN.le) hx hN.le (hn _)

#print axioms cutoff_int
#print axioms lift_cutoff
#print axioms cutoff_error
end SixBirdsBH.Replica.Gravitational.PacketSpread
