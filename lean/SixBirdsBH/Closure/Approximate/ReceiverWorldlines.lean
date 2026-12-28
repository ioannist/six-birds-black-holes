import SixBirdsBH.Closure.Approximate.ReceiverChart
import SixBirdsBH.Closure.Approximate.ReceiverStationB

noncomputable section
namespace SixBirdsBH.Closure.Approximate.ReceiverClock
open Filter Set Real
open scoped Topology ContDiff
set_option maxHeartbeats 1300000
variable {M T t x y s V w u v d : ℝ}

open SixBirdsBH.Closure.Smoothness.PhysicalRealizationGeometry
open SixBirdsQGGR SixBirdsBH.Evaporation
variable {h : ℝ}

def staticR (M : ℝ) := 2*M*(1+outside M)

/-- The X=0 station, with the charge measured per unit T. -/
theorem inside_line (hm : 0 < M) (h : ℝ) (ht : 0 ≤ T) (hu : T ≤ M/40) :
    let V := horizon M + T
    let a := 4*M/V
    let b := dr M T V (inside M T) 1 1
    HasDerivAt (fun t => adv M h (horizon M+t)) a T ∧
    HasDerivAt (fun t => radius M t (horizon M+t)) b T ∧
    0 < a ∧ 0 < radius M T V ∧
    efMetric11 M (radius M T V) (a,b) (a,b) = -(A M T)^2 := by
  intro V a b
  obtain ⟨hl,_,he⟩ := physical hm ht hu
  have hx : -1 < inside M T := by linarith
  have hv : 0 < horizon M + T := by linarith [(width hm).1]
  obtain ⟨hd,hb⟩ := velocity hm h (hasDerivAt_id' T) ((hasDerivAt_id' T).const_add (horizon M))
    hv hx he
  rw [mul_one] at hd
  refine ⟨hd,hb,div_pos (by positivity) hv,?_,?_⟩
  · exact mul_pos (by positivity) (show 0 < 1+inside M T by linarith)
  have hc := metric hm hv hx he 1 1
  simp only [mul_one] at hc
  exact hc

/-- The actual outer wall used for the outside clock is the
inner mirror of the static exterior cavity, at -s V = C. -/
theorem outside_line (hm : 0 < M) (h v : ℝ) :
    let V := incoming M h v
    let s := -wall M/V
    s < 0 ∧ radius M s V = staticR M ∧ 2*M < staticR M ∧
    efMetric11 M (staticR M) (1,0) (1,0) = -(B M)^2 := by
  intro V s
  obtain ⟨hx,hx',_⟩ := outside_branch hm
  have hp : 0 < 1+outside M := by linarith
  have hv : 0 < V := (inverse hm h v).1
  have hh : 0 < horizon M := by linarith [(width hm).1]
  have ht := (sizes hm).1
  have hs : label M s V = wall M/(16*M^2) := by
    rw [label,show s = -wall M/V from rfl,div_mul_cancel₀ _ hv.ne',neg_neg]
  refine ⟨div_neg_of_neg_of_pos (neg_lt_zero.mpr (by unfold wall; positivity)) hv,?_,?_,?_⟩
  · rw [radius,hs]
    rfl
  · unfold staticR
    nlinarith
  · have hf : 0 < stock M := div_pos hx hp
    rw [B,sq_sqrt hf.le]
    simp only [efMetric11,staticR,stock]
    field_simp
    ring

/-- Inward rays have dV=0 and decreasing r. -/
theorem inward (hm : 0 < M) (h v : ℝ) (r : ℝ) (hr : 0 < r)
    (hu : r ≤ 2*M) :
    let D := staticR M-r
    0 < D ∧ staticR M-D = r ∧
    ∀ z ∈ Icc 0 D, 0 < staticR M-z ∧
      HasDerivAt (fun _ : ℝ => v) 0 z ∧ HasDerivAt (fun y => staticR M-y) (-1) z ∧
      efMetric11 M (staticR M-z) (0,-1) (0,-1) = 0 := by
  intro D
  have hs := (outside_line hm h v).2.2.1
  refine ⟨sub_pos.mpr (hu.trans_lt hs),sub_sub_cancel _ _,?_⟩
  intro z hz
  have hu' : z ≤ staticR M-r := hz.2
  exact ⟨by linarith, hasDerivAt_const _ _,(hasDerivAt_id' z).const_sub _,by simp [efMetric11]⟩

#print axioms inside_line
#print axioms outside_line
#print axioms inward
end SixBirdsBH.Closure.Approximate.ReceiverClock
