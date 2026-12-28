import SixBirdsBH.Closure.Smoothness.JTFloorAngle
import SixBirdsBH.Closure.Smoothness.JTFloorPolynomial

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

def side (u q : ℝ) := q * factor u
def S (u q : ℝ) := side u q + side q u
def radial (u q : ℝ) := u*(1+q^2)*factor u + q*(1+u^2)*factor q

/-- All wire positions simultaneously. In particular neither
endpoint estimate divides by a vanishing cos s. -/
theorem uniform {u q : ℝ} (hu : 0 ≤ u) (hq : 0 ≤ q) (unit : u^2+q^2=1) :
    2 ≤ S u q ∧ (1:ℝ)/10 < -1+radial u q - Real.pi^2*loss*(u*q)/S u q := by
  obtain ⟨hl,hr,ha,hb,hc⟩ := domain hu hq unit
  obtain ⟨hs,hp⟩ := polynomial ha hb hc
  have he : lowS (u+q) (u*q) ≤ S u q := by
    refine le_trans (b:=q*line u+u*line q) (le_of_eq ?_)
      (add_le_add (mul_le_mul_of_nonneg_left (lower hl) hq)
        (mul_le_mul_of_nonneg_left (lower hr) hu))
    unfold lowS line
    ring
  have hf : lowR (u+q) (u*q) ≤ radial u q := by
    refine le_trans (b:=u*(1+q^2)*line u+q*(1+u^2)*line q) (le_of_eq ?_)
      (add_le_add (mul_le_mul_of_nonneg_left (lower hl) (by positivity))
        (mul_le_mul_of_nonneg_left (lower hr) (by positivity)))
    unfold lowR line
    linear_combination unit/2
  have hh : 0 < lowR (u+q) (u*q)-11/10 :=
    pos_of_mul_pos_left (lt_of_le_of_lt (by positivity) hp) (by linarith)
  refine ⟨hs.trans he,?_⟩
  rw [lt_sub_iff_add_lt,add_comm,← lt_sub_iff_add_lt,div_lt_iff₀ (by linarith : 0 < S u q)]
  calc
    _ ≤ 237/20*(u*q) := mul_le_mul_of_nonneg_right k_bound (by positivity)
    _ < _ := hp
    _ ≤ _ := mul_le_mul (by linarith) he (by linarith) (by linarith)

/-- This gives the opening reserve needed for length elimination
directly, without weakening the energy bound to a single number. -/
theorem size {u q : ℝ} (hu : 0 ≤ u) (hq : 0 ≤ q) (unit : u^2+q^2=1)
    {a : ℝ} (ha : 0 ≤ a) (hb : a ≤ 1/2) :
    Real.pi^2 * a ≤ (1+a) * S u q ^ 2 := by
  have hp : Real.pi^2 ≤ 10 := by nlinarith [Calendar.pi_bounds.2,Real.pi_pos]
  have hs : 4 ≤ S u q ^ 2 := by nlinarith [(uniform hu hq unit).1]
  linarith [mul_le_mul_of_nonneg_right hp ha,mul_le_mul_of_nonneg_left hs ha]

end Floor

#print axioms Floor.side
#print axioms Floor.S
#print axioms Floor.radial
#print axioms Floor.uniform
#print axioms Floor.size
end SixBirdsBH.Closure.Smoothness.JTCollector
