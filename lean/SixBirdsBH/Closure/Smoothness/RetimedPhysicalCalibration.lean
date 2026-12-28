import SixBirdsBH.Closure.Smoothness.RetimedLoadedPlateau

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.NarrowStation.OnMember
open scoped Matrix Kronecker Topology ComplexOrder
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Replica.Scrambling
open SixBirdsBH.Access SixBirdsBH.Recovery SixBirdsBH.Instruments
open ProtectedReader ProtectedReader.Narrow Retimed
open Source Source.Live
open Filter Set
set_option synthInstance.maxSize 2300
set_option maxHeartbeats 2100000
variable {F R J C I Z : Type} [Fintype F] [DecidableEq F] [Fintype R] [DecidableEq R]
    [Fintype J] [DecidableEq J] [Fintype C] [DecidableEq C] [Fintype I] [DecidableEq I]
    [Fintype Z] [DecidableEq Z]

namespace Plateau
variable (q : Jets)

theorem bracket (h : q.small) : q.value (1/12) < 1 ∧ 1 < q.value (1/4) := by
  obtain ⟨hl,hd⟩ := bounds q h
  have hr := h.1
  rw [abs_le] at hl hd hr
  rw [expand,expand]
  constructor <;> linarith

theorem rising (h : q.small) : StrictMonoOn q.value (Icc (1/12:ℝ) (1/4)) := by
  intro x hx y hy hxy
  obtain ⟨hl,hd⟩ := bounds q h
  have hh : |q.quad*(x+y)| ≤ (1/2)*(1/2) := by
    have hu : |x+y| ≤ (1:ℝ)/2 := by
      rw [abs_le]
      constructor <;> linarith [hx.1,hx.2,hy.1,hy.2]
    rw [abs_mul]
    exact mul_le_mul hd hu (abs_nonneg _) (by norm_num)
  have he : 0 < q.lin + q.quad*(x+y) := by linarith [(abs_le.mp hl).1,(abs_le.mp hh).1]
  rw [← sub_pos,expand,expand,show q.R+q.lin*y+q.quad*y^2-(q.R+q.lin*x+q.quad*x^2) =
    (y-x)*(q.lin+q.quad*(x+y)) by ring]
  exact mul_pos (sub_pos.mpr hxy) he

/-- Attained unit curvature, at positive physical area radius.
No endpoint comparison or supplied calibration parameter. -/
theorem calibrate (h : q.small) :
    ∃! t, t ∈ Icc (1/12:ℝ) (1/4) ∧ q.value t = 1 ∧
      0 < q.factor t ∧ 0 < (1/4)/q.factor t := by
  obtain ⟨hl,hr⟩ := bracket q h
  have hc : Continuous q.value := by
    unfold Jets.value Jets.factor
    fun_prop
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc (by norm_num : (1:ℝ)/12 ≤ 1/4)
    hc.continuousOn (show (1:ℝ) ∈ Icc _ _ from ⟨hl.le,hr.le⟩)
  exact ⟨t,⟨ht,he,position q h ht⟩,fun _ hy =>
    (rising q h).injOn hy.1 ht (hy.2.1.trans he.symm)⟩
end Plateau

#print axioms Plateau.bracket
#print axioms Plateau.rising
#print axioms Plateau.calibrate
end SixBirdsBH.Closure.Smoothness.NarrowStation.OnMember
