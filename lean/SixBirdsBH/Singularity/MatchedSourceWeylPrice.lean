import SixBirdsBH.Singularity.MatchedSourceWeylChart

noncomputable section
namespace SixBirdsBH.Singularity.MatchedSource
open scoped Matrix BigOperators Topology
open MatchedHistory MatchedHistoryCoframeAndStock Filter Set
set_option maxHeartbeats 1300000

namespace Weyl

/-- D=(C-1)/u, Q=(q-1)/u², G=(E-1)/u, P=(y-u)/u³.
F, S, V and Y are computed radial transport terms. -/
def price (u C q E a b y H ν D Q G P F S V Y : ℝ) :=
  -F*q^2/2 + 2*a*(D*q+u*Q) - C*q*S
    - ((-2*a+u*S)*E+q*V)*(a+b*y) + H*Q*E
    - (2*a-ν)*(G+u*Q*E+q*E*u*P) - q*E*b*u*Y

theorem separate {ρ u C q E a b y H ν D Q G P F S V Y : ℝ}
    (hu : ρ*u = 1) (hc : C = 1+u*D) (hq : q = 1+u^2*Q)
    (he : E = 1+u*G) (hy : y = u+u^3*P) :
    rate ρ C q E a b y (u^3*F) (u^2*(-2*a+u*S)) (u^2*V) H ν (u^3*Y) =
    H*E+ν*u + u^2*price u C q E a b y H ν D Q G P F S V Y := by
  have h₁ : C*q = 1+u*(D*q+u*Q) := by rw [hc,hq]; ring
  have h₂ : q*E*y = u+u^2*(G+u*Q*E+q*E*u*P) := by rw [hq,he,hy]; ring
  have h₃ : q*E = E+u^2*Q*E := by rw [hq]; ring
  unfold rate price
  linear_combination
    (-u^2*F*q^2/2-C*q*u*(-2*a+u*S))*hu + 2*a*u*h₁ + H*h₃ - (2*a-ν)*h₂

/-- Independent of the final splice threshold. The 15 inputs are
u, y, c, d, c', d', m̄, x m̄', x² f̄, H, ν, Ω, 1/J, 1/B̄ and
the normalized lapse excess. -/
abbrev Box := Fin 15 → ℝ
def cost (w : Box) : ℝ :=
  let u := w 0
  let y := w 1
  let c := w 2
  let d := w 3
  let a := w 4
  let b := w 5
  let m := w 6
  let p := w 11
  let E := w 13
  let X := -(a*p+b*u*p^2)*w 12
  let Y := -X*p^2
  let P := c*p^2+d*u*p^3
  let D := -2*m*p
  let Q := -(2*c*p+3*d*u*p^2)
  let F := -2*(w 7*p^2*X+m*Y)
  let S := -2*a*u*P-2*c*u*Y-3*b*p^2-6*d*u^2*p*Y
  let V := -w 8*p^2*E*X*u
  price u (compactness m y) (ratio u c d y) E a b y (w 9) (w 10) D Q (w 14) P F S V Y

theorem uniform (N : ℝ) :
    ∃ L > 0, ∀ w : Box, (∀ i, |w i| ≤ N) → |cost w| ≤ L := by
  have hc : Continuous cost := by
    unfold cost price compactness ratio
    fun_prop
  obtain ⟨L,hL⟩ := (isCompact_Icc (a:=fun _ : Fin 15 => -N)
    (b:=fun _ => N)).bddAbove_image hc.norm.continuousOn
  refine ⟨max 1 L,lt_of_lt_of_le zero_lt_one (le_max_left _ _),fun w hw => ?_⟩
  have h : w ∈ Icc (fun _ => -N) (fun _ => N) :=
    ⟨fun i => (abs_le.mp (hw i)).1,fun i => (abs_le.mp (hw i)).2⟩
  simpa only [Real.norm_eq_abs] using (hL (mem_image_of_mem _ h)).trans (le_max_right 1 _)
end Weyl

#print axioms Weyl.separate
#print axioms Weyl.uniform
end SixBirdsBH.Singularity.MatchedSource
