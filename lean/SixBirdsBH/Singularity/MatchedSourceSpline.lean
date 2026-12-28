import Mathlib.Analysis.Calculus.Deriv.Pow
import SixBirdsBH.Singularity.MatchedHistoryCoframeAndStock

noncomputable section
namespace SixBirdsBH.Singularity.MatchedSource
open scoped Matrix BigOperators Topology
open MatchedHistory MatchedHistoryCoframeAndStock Filter Set
set_option maxHeartbeats 1300000

def posPower (m : ℕ) (x : ℝ) := (max x 0)^m

theorem positive_deriv (m : ℕ) (x : ℝ) :
    HasDerivAt (posPower (m+2)) (((m+2:ℕ):ℝ)*posPower (m+1) x) x := by
  have neg (hx : x ≤ 0) : HasDerivWithinAt (posPower (m+2))
      (((m+2:ℕ):ℝ)*posPower (m+1) x) (Iic 0) x := by
    rw [show posPower (m+1) x = 0 by simp [posPower,max_eq_right hx],mul_zero]
    apply (hasDerivAt_const x (0:ℝ)).hasDerivWithinAt.congr_of_mem _ hx
    intro y hy
    simp [posPower, max_eq_right (show y ≤ 0 from hy)]
  have pos (hx : 0 ≤ x) : HasDerivWithinAt (posPower (m+2))
      (((m+2:ℕ):ℝ)*posPower (m+1) x) (Ici 0) x := by
    have h : HasDerivAt (fun y : ℝ => y^(m+2)) (((m+2:ℕ):ℝ)*posPower (m+1) x) x := by
      simpa [posPower,max_eq_left hx] using (hasDerivAt_id' x).pow (m+2)
    apply h.hasDerivWithinAt.congr_of_mem _ hx
    intro y hy
    simp [posPower, max_eq_left (show 0 ≤ y from hy)]
  rcases lt_trichotomy x 0 with h|h|h
  · exact (neg h.le).hasDerivAt (Iic_mem_nhds h)
  · subst x
    exact ((neg le_rfl).union (pos le_rfl)).hasDerivAt (by simp)
  · exact (pos h.le).hasDerivAt (Ici_mem_nhds h)

def knots (p : ℝ → ℝ) (x : ℝ) :=
  4/3*(p (x+1)-4*p (x+1/2)+6*p x-4*p (x-1/2)+p (x-1))

theorem differentiate_knots (p q : ℝ → ℝ) (a : ℝ) (h : ∀ x, HasDerivAt p (a*q x) x) (x : ℝ) :
    HasDerivAt (knots p) (a*knots q x) x := by
  have hi := hasDerivAt_id' x
  have h1 := (h (x+1)).scomp x (hi.add_const 1)
  have h2 := (h (x+1/2)).scomp x (hi.add_const (1/2))
  have h3 := (h (x-1/2)).scomp x (hi.sub_const (1/2))
  have h4 := (h (x-1)).scomp x (hi.sub_const 1)
  have hd := (((((h1.sub (h2.const_mul 4)).add ((h x).const_mul 6)).sub
    (h3.const_mul 4)).add h4).const_mul (4/3))
  convert hd using 1
  simp [knots]
  ring

def cubic := knots (posPower 3)
def slope := fun x => 3*knots (posPower 2) x
def curve := fun x => 6*knots (posPower 1) x
theorem cubic_deriv (x : ℝ) : HasDerivAt cubic (slope x) x := by
  exact differentiate_knots _ _ 3 (by simpa using positive_deriv 1) x
theorem slope_deriv (x : ℝ) : HasDerivAt slope (curve x) x := by
  convert (differentiate_knots _ _ 2 (by simpa using positive_deriv 0 :
    ∀ x, HasDerivAt (posPower 2) (2*posPower 1 x) x) x).const_mul 3 using 1
  unfold curve
  ring

#print axioms positive_deriv
#print axioms differentiate_knots
#print axioms cubic_deriv
#print axioms slope_deriv
end SixBirdsBH.Singularity.MatchedSource
