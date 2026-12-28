import SixBirdsBH.Singularity.FormationAveraging
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

noncomputable section
namespace SixBirdsBH.Singularity.Formation
open scoped NNReal Topology
open Filter Set
set_option maxHeartbeats 1300000

namespace Plant
namespace Source
open MeasureTheory
def taper (L x : ℝ) := Real.smoothTransition (2-x/L)
def tail (L x : ℝ) := (16 : ℝ)/(max 4 x)^2 * taper L x
def far (L x : ℝ) := 4 + ∫ z in (4:ℝ)..x, tail L z
def written (L x : ℝ) :=
  if x ≤ 1 then 2*x^3-x^5 else if x ≤ 4 then x else far L x

theorem primitive {f : ℝ → ℝ} (h : Continuous f) (a x : ℝ) :
    HasDerivAt (fun y => ∫ z in a..y, f z) (f x) x :=
  intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable _ _)
    h.stronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt

theorem tail_cont (L : ℝ) : Continuous (tail L) := by
  apply Continuous.mul
  · exact continuous_const.div ((continuous_const.max continuous_id').pow 2)
      (fun x => pow_ne_zero _ (by have := le_max_left (4:ℝ) x; linarith))
  · exact Real.smoothTransition.continuous.comp (continuous_const.sub (continuous_id'.div_const L))

theorem far_deriv (L x : ℝ) : HasDerivAt (far L) (tail L x) x :=
  (primitive (tail_cont L) 4 x).const_add 4

theorem written_cont (L : ℝ) : Continuous (written L) := by
  have hc : Continuous (far L) := continuous_iff_continuousAt.mpr fun x =>
    (far_deriv _ _).continuousAt
  have he : Continuous (fun x : ℝ => if x ≤ 4 then x else far L x) :=
    continuous_id'.if_le hc continuous_id' continuous_const
      (by intro x hx; subst x; simp [far])
  refine Continuous.if_le (show Continuous (fun x : ℝ => 2*x^3-x^5) by fun_prop)
    he continuous_id' continuous_const ?_
  intro x hx
  subst x
  norm_num

variable {L x : ℝ}

theorem rear (hl : 16 ≤ L) (hx : x ∈ Icc 4 L) : written L x = 8-16/x := by
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun z => 8-16/z)
    (a:=4) (b:=x) (f':=tail L) (by
      rw [uIcc_of_le hx.1]
      intro z hz
      have hp : 0 < z := by linarith [hz.1]
      have ht : 1 ≤ 2-z/L := by
        have := (div_le_one (show 0 < L by linarith)).mpr (hz.2.trans hx.2)
        linarith
      refine (((hasDerivAt_const z (16:ℝ)).div (hasDerivAt_id' z) hp.ne').const_sub 8).congr_deriv ?_
      rw [tail,max_eq_right hz.1,taper,Real.smoothTransition.one_of_one_le ht]
      ring) ((tail_cont L).intervalIntegrable _ _)
  rw [written,if_neg (by linarith [hx.1])]
  split
  · have : x = 4 := by linarith [hx.1]
    rw [this]; norm_num
  · unfold far; linarith

theorem jet (hl : 16 ≤ L) (hx : L ≤ x) :
    HasDerivAt (written L) (16/x^2*taper L x) x := by
  have h : 4 < x := by linarith
  have he := far_deriv L x
  rw [tail,max_eq_right h.le] at he
  refine he.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds h] with z hz
  simp [written,not_le.mpr (show 1 < z by linarith),not_le.mpr hz]

def repaired (L : ℝ) (hl : 16 ≤ L) : Core where
  f := written L
  L := L
  large := hl
  front _ h := if_pos h.2
  center x h := by
    rcases h.1.eq_or_lt with rfl|hx
    · norm_num [written]
    · simp [written,not_le.mpr hx,h.2]
  rear _ h := rear hl h
  jets x h := ⟨_,⟨mul_nonneg (by positivity) (Real.smoothTransition.nonneg _),
    mul_le_of_le_one_right (by positivity) (Real.smoothTransition.le_one _)⟩,jet hl h⟩
  flat x h := by
    have hu := jet hl (show L ≤ x by linarith)
    have ht : 2-x/L ≤ 0 := by
      have := (le_div_iff₀ (show 0 < L by linarith)).mpr h
      linarith
    rwa [taper,Real.smoothTransition.zero_of_nonpos ht,mul_zero] at hu

end Source
end Plant

#print axioms Plant.Source.primitive
#print axioms Plant.Source.tail_cont
#print axioms Plant.Source.far_deriv
#print axioms Plant.Source.written_cont
#print axioms Plant.Source.rear
#print axioms Plant.Source.jet
#print axioms Plant.Source.repaired
end SixBirdsBH.Singularity.Formation
