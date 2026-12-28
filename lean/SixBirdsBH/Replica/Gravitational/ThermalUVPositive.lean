import SixBirdsBH.Replica.Gravitational.ThermalUVPointwise

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.ThermalUV
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology BigOperators
set_option maxHeartbeats 560000
variable {l a C β lo hi Φ M K L q g Ω T F S : ℝ} {D : ℕ}
variable {u v t r x y z δ ε b : ℝ} {n m k : ℕ}


open SoftClock hiding unitCost window prior weight
open TwinRecord HardRecord BohrSpectralQuantiles BohrBeyEquilibrium
open BohrThermalEmissionContinuumReturn BohrBeyRigidity SourceLimit MarkedLimit
variable {J : Band}

theorem density_int (hΦ : 0 < Φ) (hβ : 0 < β) (J : Band) :
    IntegrableOn (density Φ β J) (Ioi 0) := by
  have hm : Measurable (density Φ β J) := by
    refine Measurable.indicator ?_ ((window_closed J).measurableSet.preimage
      (en_continuous Φ).measurable)
    unfold canonicalEdgeDensity energy
    fun_prop
  refine (envelope_int hβ hΦ).mono' hm.aestronglyMeasurable ?_
  filter_upwards [thermal_lim hΦ β J,ae_restrict_mem measurableSet_Ioi] with u hu hp
  refine le_of_tendsto hu.norm ?_
  filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with l hl hL
  rw [Real.norm_of_nonneg (thermal_nn l Φ β J u)]
  exact thermal_le hβ hΦ hl (le_of_lt hL) J hp

def cap (Φ β : ℝ) (J : Band) := ∫ u in Ioi (0:ℝ), density Φ β J u

theorem cap_pos (hΦ : 0 < Φ) (hβ : 0 < β) (hw : interior_point J) :
    0 < cap Φ β J := by
  unfold cap
  refine (integral_pos_iff_support_of_nonneg_ae ?_ (density_int hΦ hβ J)).mpr ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    by_cases hx : u ∈ energy Φ ⁻¹' window J
    · rw [density,indicator_of_mem hx]
      exact (mul_pos (rho_pos hu) (Real.exp_pos _)).le
    rw [density,indicator_of_notMem hx]
    exact le_rfl
  let V := Ioi (0:ℝ) ∩ (energy Φ ⁻¹' interior (window J))
  have ho : IsOpen V := isOpen_Ioi.inter (isOpen_interior.preimage (en_continuous Φ))
  have hn : V.Nonempty := by
    obtain ⟨x,hx,hp⟩ := hw
    refine ⟨Real.sqrt (x*(4*Φ)),Real.sqrt_pos.mpr (by positivity),?_⟩
    change energy Φ _ ∈ interior (window J)
    rwa [energy,Real.sq_sqrt (by positivity),mul_div_cancel_right₀ _ (by positivity)]
  have he : V ⊆ Function.support (density Φ β J) := by
    intro u hu
    have hx : energy Φ u ∈ window J := interior_subset hu.2
    rw [Function.mem_support,density,indicator_of_mem
      (show u ∈ energy Φ ⁻¹' window J from hx)]
    exact (mul_pos (rho_pos hu.1) (Real.exp_pos _)).ne'
  refine lt_of_lt_of_le ?_ (measure_mono he)
  rw [Measure.restrict_apply ho.measurableSet,inter_eq_self_of_subset_left
    (show V ⊆ Ioi 0 from inter_subset_left)]
  exact ho.measure_pos volume hn

#print axioms density_int
#print axioms cap
#print axioms cap_pos
end SixBirdsBH.Replica.Gravitational.ThermalUV
