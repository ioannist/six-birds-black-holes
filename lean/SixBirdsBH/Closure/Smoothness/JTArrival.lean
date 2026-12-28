import SixBirdsBH.Closure.Smoothness.JTStripDecoder
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.JTCollector
open scoped Matrix Kronecker Matrix.Norms.L2Operator InnerProductSpace
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Replica.Scrambling
open SixBirdsBH.Access SixBirdsBH.Recovery
open Filter
open scoped Topology
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1300000
variable {F R J : Type} [Fintype F] [DecidableEq F] [Fintype R] [DecidableEq R]
    [Fintype J] [DecidableEq J] {n m : ℕ} {d η τ t r : ℝ}
open ProtectedSlots OccupiedNativeInlet OccupiedBank OccupiedContact
open OccupiedRecordReturn ProtectedRecovery CompletedFlaggedBell
open NormalRecordPrices NormalRecordExtension NormalRecordRestriction
open SixBirdsBH.Closure.Approximate.SelectedEarlyEstimate
open ProtectedChartReturn HeldDiary
variable {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
open PhysicalRealizationGeometry

namespace Calendar
open Real

-- Same derivative estimate as in PhysicalRealizationGeometry (private there).
theorem cubic {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 3 / 3 ≤ Real.arctan x := by
  let f : ℝ → ℝ := fun t => Real.arctan t - (t - t ^ 3 / 3)
  have hf : ∀ t : ℝ, HasDerivAt f (1 / (1 + t ^ 2) - (1 - t ^ 2)) t := fun t => by
    have hp : HasDerivAt (fun u : ℝ => u ^ 3 / 3) (t ^ 2) t := by
      have h := (hasDerivAt_id t).pow 3
      convert h.div_const 3 using 1; simp
    exact (Real.hasDerivAt_arctan t).sub ((hasDerivAt_id t).sub hp)
  have hmono : MonotoneOn f (Set.Ici (0 : ℝ)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun t _ => (hf t).continuousAt.continuousWithinAt
    · exact fun t _ => (hf t).differentiableAt.differentiableWithinAt
    · intro t _
      rw [(hf t).deriv]
      have hpos : 0 < 1 + t ^ 2 := by positivity
      have heq : 1 / (1 + t ^ 2) - (1 - t ^ 2) = t ^ 4 / (1 + t ^ 2) := by
        field_simp [ne_of_gt hpos]; ring
      rw [heq]; positivity
  have hge := hmono (Set.self_mem_Ici) hx hx
  simp only [f, Real.arctan_zero, zero_pow (by norm_num : 3 ≠ 0), zero_div, sub_zero] at hge
  linarith

theorem pi_bounds : (157 : ℝ) / 50 < Real.pi ∧ Real.pi < 22 / 7 := by
  constructor
  · have h := Real.pi_gt_d2; linarith
  · have h := Real.pi_lt_d4; linarith


def slope := Real.tan (1/20)
def ray (x : ℝ) := (1+x*slope)/(x-slope)
def tau (v : ℝ) := 2*Real.arctan v - Real.pi/2 - 1/20

theorem slant : 1/20 ≤ slope ∧ slope < 501/10000 ∧ Real.arctan slope = 1/20 := by
  have hh : (1:ℝ)/20 < Real.pi/2 := by linarith [pi_bounds.1]
  have ht : Real.arctan slope = 1/20 :=
    Real.arctan_tan (by linarith [pi_bounds.1]) hh
  refine ⟨le_tan (by norm_num) hh,arctan_lt_arctan_iff.mp ?_,ht⟩
  rw [ht]
  linarith [cubic (show 0 ≤ (501:ℝ)/10000 by norm_num)]

theorem passage {x : ℝ} (hl : (3:ℝ)/20 ≤ x) (hu : x ≤ 2/3) :
    5/3 < ray x ∧ ray x < 61/6 ∧
    (1+ray x*slope)/(ray x-slope) = x ∧
    tau (ray x) = Real.pi/2+1/20-2*Real.arctan x ∧
    tau (ray x) < 53/40 := by
  obtain ⟨hs,ht,he⟩ := slant
  have hxs : 0 < x-slope := by linarith
  have hx : 0 < x := by linarith
  have hsp : 0 < slope := by linarith
  have hd : 0 < 1+x*slope := by positivity
  have hr : 5/3 < ray x := by
    rw [ray,lt_div_iff₀ hxs]
    nlinarith
  have hb : ray x < 61/6 := by
    rw [ray,div_lt_iff₀ hxs]
    nlinarith
  have hm : tau (ray x) = Real.pi/2+1/20-2*Real.arctan x := by
    have ha := Real.arctan_add (x:=x) (y:= -slope) (by nlinarith)
    rw [Real.arctan_neg,he,mul_neg,sub_neg_eq_add,← sub_eq_add_neg x slope] at ha
    rw [tau,ray,← inv_div,Real.arctan_inv_of_pos (div_pos hxs hd)]
    linarith
  refine ⟨hr,hb,?_,hm,?_⟩
  · rw [div_eq_iff (by linarith : ray x-slope ≠ 0)]
    unfold ray
    field_simp
    ring
  · linarith [pi_bounds.2,Real.arctan_mono hl,cubic (show 0 ≤ (3:ℝ)/20 by norm_num)]

def hit (pH M q : ℝ) := pH + 6*M + 6*M*ray ((pH+6*M-q)/(6*M))

theorem all_rays {M pH q : ℝ} (hM : 0 < M) (hq : q ∈ Set.Icc (pH+2*M) (pH+51/10*M)) :
    pH + 141/10*M < pH+16*M ∧ pH+16*M < hit pH M q ∧ hit pH M q < pH+67*M ∧
    tau ((hit pH M q-(pH+6*M))/(6*M)) = jtMapM pH M q + 1/20 ∧
    jtMapM pH M q + 1/20 + 1/1000 < 4/3 := by
  let x := (pH+6*M-q)/(6*M)
  have h : 0 < 6*M := by positivity
  obtain ⟨hl,hu,_,he,hf⟩ := passage (x:=x)
    ((le_div_iff₀ h).mpr (by linarith [hq.2])) ((div_le_iff₀ h).mpr (by linarith [hq.1]))
  have hv : (hit pH M q-(pH+6*M))/(6*M) = ray x := by
    rw [hit,add_sub_cancel_left,mul_div_cancel_left₀ _ h.ne']
  have hk : tau (ray x) = jtMapM pH M q + 1/20 := by
    rw [jtMapM,show (q-(pH+6*M))/(6*M) = -x by unfold x; ring,Real.arctan_neg]
    linarith
  rw [hv]
  change _ ∧ _ < pH + 6*M + 6*M * ray x ∧ pH + 6*M + 6*M*ray x < _ ∧ _ ∧ _
  exact ⟨by linarith, by nlinarith, by nlinarith, hk, by linarith⟩
end Calendar

#print axioms Calendar.cubic
#print axioms Calendar.pi_bounds
#print axioms Calendar.slope
#print axioms Calendar.ray
#print axioms Calendar.tau
#print axioms Calendar.slant
#print axioms Calendar.passage
#print axioms Calendar.hit
#print axioms Calendar.all_rays
end SixBirdsBH.Closure.Smoothness.JTCollector
