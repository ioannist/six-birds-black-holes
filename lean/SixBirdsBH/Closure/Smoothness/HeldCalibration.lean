import SixBirdsBH.Closure.Smoothness.NormalRecordRestriction
import SixBirdsBH.Closure.Smoothness.OccupiedOverlap
import SixBirdsBH.Closure.Smoothness.OccupiedRecordReturn
import SixBirdsBH.Closure.Smoothness.NormalFluxCompletedMemory

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.HeldDiary
open scoped Matrix Kronecker Matrix.Norms.L2Operator InnerProductSpace
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Replica.Scrambling
open SixBirdsBH.Access SixBirdsBH.Recovery
open Filter
open scoped Topology
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 750000
variable {F R J : Type} [Fintype F] [DecidableEq F] [Fintype R] [DecidableEq R]
    [Fintype J] [DecidableEq J] {n m : ℕ} {d η τ t r : ℝ}

/-- A positive calibration at a finite coefficient, including coefficient zero. -/
def dial (d a : ℝ) := d / (1 + |a|)

theorem dial_pos (hd : 0 < d) (a : ℝ) : 0 < dial d a := by
  unfold dial
  positivity

theorem dial_cost (hd : 0 ≤ d) (a : ℝ) : dial d a * a ≤ d := by
  rw [dial,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  exact mul_le_mul_of_nonneg_left ((le_abs_self a).trans (by linarith)) hd

theorem dial_le (hd : 0 ≤ d) (a : ℝ) : dial d a ≤ d := by
  rw [dial,div_le_iff₀ (by positivity)]
  nlinarith [abs_nonneg a]

def budget (N : ℕ) := (1 / 64000 : ℝ) / (32 * ((N:ℝ)+1))

theorem budget_pos (N : ℕ) : 0 < budget N := by
  unfold budget
  positivity

theorem small (N : ℕ) : budget N ≤ 1 / 32 := by
  rw [budget,div_le_iff₀ (by positivity)]
  linarith [Nat.cast_nonneg (α := ℝ) N]

theorem total (N : ℕ) :
    2 * (N * (8 * budget N)) + 8 * budget N ≤ 1 / 64000 := by
  have he : 32 * ((N:ℝ)+1) * budget N = 1/64000 := by
    unfold budget
    field_simp
  nlinarith [budget_pos N, mul_nonneg (Nat.cast_nonneg (α:=ℝ) N) (budget_pos N).le]

/-- Writer rows in chronological order, on each of the two rails. -/
def firstStroke (Q P a b : ℝ) := (Q,P-a,a,b-Q)
def secondStroke (Q P a b : ℝ) := (Q+b,P,a+P,b)
theorem emitted (Q P a b : ℝ) :
    let w := firstStroke Q P a b
    secondStroke w.1 w.2.1 w.2.2.1 w.2.2.2 = (b,P-a,P,b-Q) := by
  simp [firstStroke,secondStroke]

/-- Scale both canonical labels using the actual nonzero bracket. -/
theorem bracket {c : ℝ} (hc : c ≠ 0) (ht : 0 < t) :
    (1/(t*c))*t*c = 1 := by field_simp

#print axioms dial_pos
#print axioms dial_cost
#print axioms dial_le
#print axioms budget_pos
#print axioms small
#print axioms total
#print axioms emitted
#print axioms bracket
end SixBirdsBH.Closure.Smoothness.HeldDiary
