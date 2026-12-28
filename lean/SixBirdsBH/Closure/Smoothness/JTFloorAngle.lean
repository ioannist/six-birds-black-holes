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
open Real
namespace Floor

/-- The factor on either side of the source.  Working with the
arctangent keeps both ends regular, including u=0. -/
def root (u : ℝ) := Real.sqrt (2-u^2)
def angle (u : ℝ) := Real.pi - 2*Real.arctan (u/root u)
def factor (u : ℝ) := angle u / root u
def line (u : ℝ) := 41/20-u/2
def residual (u : ℝ) := angle u - line u * root u

theorem pos {u : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) : 0 < root u :=
  Real.sqrt_pos.mpr (by nlinarith [hu.1,hu.2])

theorem diff {u : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) :
    HasDerivAt residual ((u-4/5)*(5/4-u)/root u) u := by
  have hp := pos hu
  have hz : 0 < 2-u^2 := by nlinarith [hu.1,hu.2]
  have hr : root u ^ 2 = 2-u^2 := Real.sq_sqrt hz.le
  have hd : HasDerivAt root (-u/root u) u := by
    have hh := (((hasDerivAt_id' u).pow 2).const_sub 2).sqrt hz.ne'
    convert hh using 1
    simp [root]
    <;> ring
  have ha : HasDerivAt angle (-2/root u) u := by
    have hh := (((hasDerivAt_id' u).div hd hp.ne').arctan.const_mul 2).const_sub Real.pi
    convert hh using 1
    dsimp
    field_simp
    <;> ring
  have hl : HasDerivAt line (-(1/2)) u :=
    ((hasDerivAt_id' u).div_const 2).const_sub (41/20)
  convert ha.sub (hl.mul hd) using 1
  unfold line
  field_simp
  <;> nlinarith

theorem bottom : 0 < residual (4/5) := by
  let r := root (4/5)
  have he : r^2 = (34:ℝ)/25 := by
    unfold r root
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  have hr : 0 < r := pos (by norm_num)
  have hl : 1166/1000 < r := by nlinarith
  have hu : r < 1167/1000 := by nlinarith
  let x := (4/5:ℝ)/r
  have hx : 0 < x := by unfold x; positivity
  have hb : x < 687/1000 := by
    rw [show x = (4/5:ℝ)/r from rfl,div_lt_iff₀ hr]
    linarith
  have hw : (185:ℝ)/1000 ≤ (1-x)/(1+x) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have ha := Real.arctan_add (x:=1) (y:= -x) (by linarith)
  rw [Real.arctan_one,Real.arctan_neg,one_mul,sub_neg_eq_add,← sub_eq_add_neg 1] at ha
  change 0 < Real.pi - 2*arctan x - (41/20-4/5/2)*r
  linarith [Calendar.pi_bounds.1,Real.arctan_mono hw,
    Calendar.cubic (by norm_num : (0:ℝ) ≤ 185/1000)]

theorem lower {u : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) : line u ≤ factor u := by
  have ht := fun x (hx : x ∈ Set.Icc (0:ℝ) 1) => diff hx
  have hl := fun x (hx : x ∈ Set.Icc (0:ℝ) (4/5)) =>
    ht x ⟨hx.1,by linarith [hx.2]⟩
  have hr := fun x (hx : x ∈ Set.Icc (4/5:ℝ) 1) =>
    ht x ⟨by linarith [hx.1],hx.2⟩
  have hh : residual (4/5) ≤ residual u := by
    rcases le_total u (4/5) with h | h
    · have h₁ : AntitoneOn residual (Set.Icc (0:ℝ) (4/5)) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
        · exact fun x hx => (hl x hx).continuousAt.continuousWithinAt
        · exact fun x hx => (hl x (interior_subset hx)).differentiableAt.differentiableWithinAt
        · intro x hx
          have hg : x ∈ Set.Icc (0:ℝ) (4/5) := interior_subset hx
          rw [(hl x hg).deriv]
          exact div_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hg.2) (by linarith [hg.2]))
            (Real.sqrt_nonneg _)
      exact h₁ ⟨hu.1,h⟩ (by norm_num) h
    · have h₂ : MonotoneOn residual (Set.Icc (4/5:ℝ) 1) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        · exact fun x hx => (hr x hx).continuousAt.continuousWithinAt
        · exact fun x hx => (hr x (interior_subset hx)).differentiableAt.differentiableWithinAt
        · intro x hx
          have hg : x ∈ Set.Icc (4/5:ℝ) 1 := interior_subset hx
          rw [(hr x hg).deriv]
          exact div_nonneg
            (mul_nonneg (sub_nonneg.mpr hg.1) (by linarith [hg.2])) (Real.sqrt_nonneg _)
      exact h₂ (by norm_num) ⟨h,hu.2⟩ h
  rw [factor,le_div_iff₀ (pos hu)]
  exact sub_nonneg.mp (le_trans bottom.le hh)

end Floor

#print axioms Floor.root
#print axioms Floor.angle
#print axioms Floor.factor
#print axioms Floor.line
#print axioms Floor.residual
#print axioms Floor.pos
#print axioms Floor.diff
#print axioms Floor.bottom
#print axioms Floor.lower
end SixBirdsBH.Closure.Smoothness.JTCollector
