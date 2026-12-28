import SixBirdsBH.Replica.Gravitational.SoftClockFeature
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Function.L2Space

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.SoftClock
open Matrix Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Matrix BigOperators Matrix.Norms.L2Operator
set_option maxHeartbeats 250000

open Real

variable {l a : ℝ}

def majorant (l a : ℝ) (p : Channel) := featureCost l a / (p.2+1:ℝ)^4
def pairVariance (l a : ℝ) := ∫ p, majorant l a p ∂channelLaw l a

theorem majorant_int (l a : ℝ) : Integrable (majorant l a) (channelLaw l a) := by
  let f (n : ℕ) := featureCost l a / (n+1:ℝ)^4
  have ht : Summable (fun n : ℕ => 1 / (n+1:ℝ)^4) := by
    simpa only [Nat.cast_add,Nat.cast_one] using
      (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow (p := 4) |>.mpr (by decide))
  have hs : Summable f := by
    simpa [f,mul_div_assoc] using ht.mul_left (featureCost l a)
  have he : Integrable f Measure.count := integrable_count_iff.mpr hs.norm
  exact he.comp_snd (volume.restrict (Icc a (lengthCap l a)))

theorem majorant_ae (h : 0 < l) (ha : 0 < a) (x y : ℝ) :
    ∀ᵐ p ∂(channelLaw l a), (feature l a x y p)^2 ≤ majorant l a p := by
  have hh : ∀ᵐ p ∂(channelLaw l a), p.1 ∈ Icc a (lengthCap l a) :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)
  exact hh.mono fun _ hp => feature_sq h ha hp x y

theorem pair_variance_nn (ha : 0 < a) : 0 ≤ pairVariance l a :=
  integral_nonneg fun p => div_nonneg (feature_nn ha) (by positivity)

theorem feature_fixed (h : 0 < l) (ha : 0 < a) (x y : ℝ) : Measurable (feature l a x y) :=
  by
    have hm := feature_meas (W := Unit) (u := fun _ => x) (v := fun _ => y) h ha
      measurable_const measurable_const
    have ht : Measurable (fun p : Channel => ((),p)) := measurable_const.prodMk measurable_id
    have he := hm.comp ht
    simp only [Function.comp_def] at he
    exact he

theorem feature_lp (h : 0 < l) (ha : 0 < a) (x y : ℝ) :
    MemLp (feature l a x y) 2 (channelLaw l a) := by
  have hm := (feature_fixed h ha x y).aestronglyMeasurable (μ := channelLaw l a)
  apply (memLp_two_iff_integrable_sq hm).mpr
  refine (majorant_int l a).mono' (hm.pow 2) ?_
  filter_upwards [majorant_ae h ha x y] with p hp
  exact (Real.norm_of_nonneg (sq_nonneg _)).trans_le hp

def pairVector (h : 0 < l) (ha : 0 < a) (x y : ℝ) :=
  (feature_lp h ha x y).toLp (feature l a x y)

theorem pair_inner (h : 0 < l) (ha : 0 < a) (x y u v : ℝ) :
    inner ℝ (pairVector h ha x y) (pairVector h ha u v) =
      ∫ p, feature l a x y p * feature l a u v p ∂channelLaw l a := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(feature_lp h ha x y).coeFn_toLp,(feature_lp h ha u v).coeFn_toLp]
    with p hp hq
  simp [pairVector,hp,hq,mul_comm]

theorem pair_sq (h : 0 < l) (ha : 0 < a) (x y : ℝ) :
    ‖pairVector h ha x y‖^2 ≤ pairVariance l a := by
  rw [← real_inner_self_eq_norm_sq,pair_inner]
  simp_rw [← sq]
  exact integral_mono_ae ((memLp_two_iff_integrable_sq
    (feature_fixed h ha x y).aestronglyMeasurable).mp (feature_lp h ha x y))
    (majorant_int l a) (majorant_ae h ha x y)

#print axioms majorant_int
#print axioms majorant_ae
#print axioms pair_variance_nn
#print axioms feature_fixed
#print axioms feature_lp
#print axioms pair_inner
#print axioms pair_sq
end SixBirdsBH.Replica.Gravitational.SoftClock
