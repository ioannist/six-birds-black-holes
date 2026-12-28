import SixBirdsBH.Replica.Gravitational.QuenchedGrowth
import SixBirdsBH.Replica.Gravitational.QuenchedCauchy
import SixBirdsBH.Replica.Gravitational.QuenchedTail

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.Quenched
open SixBirdsBH.Evaporation Matrix Filter MeasureTheory
open scoped BigOperators Matrix Topology ComplexConjugate Matrix.Norms.L2Operator
open SoftClock TwinRecord HardRecord BohrSpectralQuantiles SourceLimit Fermion BohrThermalEmissionContinuumReturn
set_option maxHeartbeats 560000
variable {n m k d D : ℕ} {l a b c r : ℝ} {h : 0 < l}


variable {X Y Z : Coupling D} {u v : ListOf D}

variable (R : Reference D) {N p : ℕ → ℕ} {F : ∀ i, Fin 2 → Mat (N i)}

def trim (a : ℝ) (u : ListOf D) : ListOf D := fun j => bohrScalarModeClip a (u j)

def unit (R : Reference D) (i : Fin 2) : U D := if i=0 then 1 else R.W
def levels (R : Reference D) (i : Fin 2) := if i=0 then R.r else R.e

theorem raw_spectral (i : Fin 2) : rawPair R i = rot (unit R i) (diag (levels R i)) := by
  unfold rawPair unit levels;split
  · simp [rot]
  rfl

theorem cut_spectral (l : ℝ) (i : Fin 2) :
    clipped l R i = rot (unit R i) (diag (trim (boundary l i) (levels R i))) := by
  unfold clipped unit levels boundary
  split
  · simp [rot];rfl
  rfl

theorem diag_pow (u : ListOf D) (k : ℕ) :
    avg ((diag u)^k) = (∑ j, (u j)^k) / D := by
  simp [diag,Matrix.diagonal_pow,avg,trace_diagonal,Complex.re_sum,←Complex.ofReal_pow]

theorem diag_sub (u v : ListOf D) : diag u - diag v = diag (u-v) := by
  ext i j;by_cases hi : i=j <;> simp [diag,diagonal_apply,hi]

theorem diag_error (hl : 0 < l) (i : Fin 2) (m : ℕ) :
    (m:ℝ) * (boundary l i ^ 2)^m * squaredHS (rawPair R i - clipped l R i) ≤
      (boundary l i)^2 * avg (rawPair R i ^ (2*m)) := by
  rw [←squared,raw_spectral,cut_spectral,←rot_sub,diag_sub,rot_star,herm,←rot_mul,rot_avg,
    ←sq,rot_pow,rot_avg,diag_pow,diag_pow,←mul_div_assoc,←mul_div_assoc,
    Finset.mul_sum,Finset.mul_sum]
  exact div_le_div_of_nonneg_right
    (Finset.sum_le_sum (fun j _ => price _ (boundary_pos hl i) m)) (by positivity)

#print axioms cut_spectral
#print axioms diag_pow
#print axioms diag_error
end SixBirdsBH.Replica.Gravitational.Quenched
