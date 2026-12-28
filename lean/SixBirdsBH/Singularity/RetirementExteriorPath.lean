import SixBirdsBH.Singularity.RetirementExteriorRay

noncomputable section
namespace SixBirdsBH.Singularity.Retirement
open scoped Topology
open Filter Set MeasureTheory
set_option maxHeartbeats 1100000

namespace Pre
open Real
variable {r t u X : ℝ → ℝ} {s l R L : ℝ}
open Wide
variable {p : Frozen} {b a K : ℝ} {w : Clock} (h : Wide p b)
variable (hw : w.Fits) (hp : Priced p b) (ha : 0 ≤ a) (hk : a < p.k) (hs : MaxSlope K)
variable {R U E : ℝ → ℝ}

def allowance (p : Frozen) (b a K : ℝ) (w : Clock) (y : ℝ) :=
  pay p b a K*(w.q y+w.lam y)
def rem (p : Frozen) (b a K : ℝ) (w : Clock) (e y : ℝ) :=
  e*exp (allowance p b a K w y)

include hs hw in
theorem allowance_nn (p : Frozen) (b a y : ℝ) : 0 ≤ allowance p b a K w y := by
  obtain ⟨hl,hm⟩ := cost_nn hs p b a
  exact mul_nonneg (by unfold pay; positivity) (add_nonneg (w.q_pos _).le
    (by linarith [w.safe hw y]))

include h hw hp ha hk hs
theorem energy (hsl : s ≤ l)
    (ht : ∀ x ∈ Icc s l, Nonempty (Leg p b a w R U E x)) :
    E l ≤ rem p b a K w (E s) (U s) := by
  have he (x : ℝ) (hx : x ∈ Icc s l) := (ht x hx).some.energy
  let F := fun x => allowance p b a K w (U x)
  have hc : E l ≤ E s*exp (F s-F l) := by
    refine charge hsl he ?_
    intro x hx
    obtain ⟨z⟩ := ht x hx
    have hh := h.exterior_cost hw hp ha hk hs (h.t.pos.le.trans z.radius) (U x)
    have hu := (w.q_rate (U x)).add (w.lam_rate (U x))
    have hj := (hu.comp x z.clockJet).const_mul (pay p b a K)
    have hd := (z.euler.log z.energy.ne').add hj
    refine ⟨_,?_,hd⟩
    have hf := (le_abs_self _).trans ((tangent h hw a z).2.trans
      (mul_le_mul_of_nonneg_right hh z.forward))
    linarith only [hf]
  exact hc.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (sub_le_self _ (allowance_nn hw hs p b a _))) (he _ (left_mem_Icc.mpr hsl)).le)

theorem radius (hsl : s ≤ l) (hl : l ≤ L)
    (ht : ∀ x ∈ Icc s l, Nonempty (Leg p b a w R U E x)) :
    R l ≤ R s+(rem p b a K w (E s) (U s)/floorB p b)*(L-s) := by
  have hf : 0 < floorB p b := exp_pos _
  have hn : 0 < rem p b a K w (E s) (U s) :=
    mul_pos (ht _ (left_mem_Icc.mpr hsl)).some.energy (exp_pos _)
  apply le_trans _ (add_le_add_right
    (mul_le_mul_of_nonneg_left (by linarith : l-s ≤ L-s) (div_pos hn hf).le) (R s))
  refine displacement hsl ?_
  intro x hx
  obtain ⟨z⟩ := ht x hx
  have he := energy h hw hp ha hk hs hx.1 (R:=R) (U:=U) (E:=E)
    (fun y hy => ht y ⟨hy.1,hy.2.trans hx.2⟩)
  exact ⟨z.dr,z.radiusJet,(tangent h hw a z).1.trans (div_le_div_of_nonneg_right he hf.le)⟩
end Pre

#print axioms Pre.allowance_nn
#print axioms Pre.energy
#print axioms Pre.radius
end SixBirdsBH.Singularity.Retirement
