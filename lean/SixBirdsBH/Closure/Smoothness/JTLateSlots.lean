import SixBirdsBH.Closure.Smoothness.JTArrival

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

def release (i : ℕ) := tau ((248+10*(i:ℝ)-6)/6)

theorem advance (i : ℕ) : release i < release (i+1) := by
  have he := Real.arctan_strictMono (show (248+10*(i:ℝ)-6)/6 <
      (248+10*((i+1:ℕ):ℝ)-6)/6 by push_cast; linarith)
  unfold release tau
  linarith

theorem first :
    release 0 = jtTauF ∧ (69:ℝ)/50 + 547/6050 < release 0 ∧
    release 4 = tau ((288-6)/6) := by
  have he : release 0 = jtTauF := by
    unfold release tau jtTauF
    rw [show (248 + 10*((0:ℕ):ℝ)-6)/6 = ((3:ℝ)/121)⁻¹ by norm_num,
      Real.arctan_inv_of_pos (by norm_num : (0:ℝ) < 3/121)]
    ring
  have hr : Real.arctan (3/121) ≤ (3:ℝ)/121 := by
    have hu := Real.le_tan (Real.arctan_nonneg.mpr (by norm_num : (0:ℝ) ≤ 3/121))
      (Real.arctan_lt_pi_div_two _)
    rwa [Real.tan_arctan] at hu
  refine ⟨he,?_,by norm_num [release]⟩
  rw [he,jtTauF]
  linarith [pi_bounds.1]

def proper (L x y : ℝ) := L / Real.cos (1/20) * (y-x)

theorem live {L x y : ℝ} (hL : 0 < L) (hxy : x < y) : 0 < proper L x y :=
  mul_pos (div_pos hL (Real.cos_pos_of_mem_Ioo
    ⟨by linarith [pi_bounds.1],by linarith [pi_bounds.1]⟩)) (sub_pos.mpr hxy)

/-- Place arbitrarily many private subpulses in the interior.
L is the actual AdS length. No pulse consumes an API letter. -/
theorem inside {L x y : ℝ} (hL : 0 < L) (hxy : x < y) (m : ℕ) :
    ∃ w : ℝ, 0 < w ∧ w < 1/100 ∧ (m+1:ℝ)*w < y-x ∧
      0 < proper L x (x+w) ∧ (m+1:ℝ)*proper L x (x+w) < proper L x y := by
  let w := min (1/200) ((y-x)/(m+2:ℝ))
  have hd : 0 < y-x := sub_pos.mpr hxy
  have hp : 0 < w := lt_min (by norm_num) (by positivity)
  have he : w * (m+2:ℝ) ≤ y-x :=
    (le_div_iff₀ (by positivity : 0 < (m+2:ℝ))).mp (min_le_right _ _)
  have hw : (m+1:ℝ)*w < y-x := by linarith
  refine ⟨w,hp,(min_le_left _ _).trans_lt (by norm_num),hw,live hL (by linarith),?_⟩
  have hl : 0 < L / Real.cos (1/20) := div_pos hL (Real.cos_pos_of_mem_Ioo
    ⟨by linarith [pi_bounds.1],by linarith [pi_bounds.1]⟩)
  unfold proper
  linarith [mul_lt_mul_of_pos_left hw hl]

theorem calendar {L : ℝ} (hL : 0 < L) :
    (4/3:ℝ) < 34/25 ∧ (34/25:ℝ) < 69/50 ∧ (69/50:ℝ) < release 0 ∧
    proper L (4/3) (34/25) = (2/75)*L/Real.cos (1/20) ∧
    ∀ i < 4, 0 < proper L (release i) (release (i+1)) := by
  refine ⟨by norm_num,by norm_num,by linarith [first.2.1],?_,fun i _ => live hL (advance i)⟩
  unfold proper
  ring
end Calendar

#print axioms Calendar.release
#print axioms Calendar.advance
#print axioms Calendar.first
#print axioms Calendar.proper
#print axioms Calendar.live
#print axioms Calendar.inside
#print axioms Calendar.calendar
end SixBirdsBH.Closure.Smoothness.JTCollector
