import SixBirdsBH.Replica.Gravitational.ThermalMarkBands

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.ThermalMark
open SixBirdsBH.Access.ThermalCoolingHeralded SixBirdsQGGR SixBirdsBH.Replica.Scrambling Filter MeasureTheory Real
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology InnerProductSpace Kronecker ENNReal NNReal
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1300000
open scoped ComplexConjugate
variable {μ t T δ ε : ℝ} {D n : ℕ}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

variable {N : ℕ}

def Tiny (N : ℕ) (δ : ℝ) : Prop :=
  0 ≤ δ ∧ (1+δ)^(2*N) ≤ 2

namespace Bands
variable (b : Bands H) {x y : H}

def even : ℕ → H
  | 0 => b.e
  | j+1 => -b.L (b.L (even j))
def partialSum : ℕ → H
  | 0 => 0
  | j+1 => partialSum j + b.L (b.even j)

theorem at_even (j : ℕ) : b.even j ∈ b.row (2*j) := by
  induction j with
  | zero => exact b.start
  | succ j ih =>
    rw [even,show 2*(j+1) = 2*j+1+1 by omega]
    exact Submodule.neg_mem _ (b.rise (b.rise ih))

theorem at_sum (hj : n ≤ N) : b.partialSum n ∈ b.cap (2*N) := by
  induction n with
  | zero => exact Submodule.zero_mem _
  | succ n ih =>
    exact Submodule.add_mem _ (ih (by omega))
      (b.toGrades.inside (by omega) (b.rise (b.at_even n)))

theorem even_pow (h : b.Flat (2*N) δ) (hp : 0 ≤ δ) (hn : n ≤ N) :
    ‖b.even n‖ ≤ (1+δ)^(2*n) := by
  induction n with
  | zero => simp [even,b.unit]
  | succ n ih =>
    have h₀ := b.at_even n
    have hu := b.forward (b.toGrades.inside (by omega) h₀) h hp
    have hv := b.forward (b.toGrades.inside (by omega) (b.rise h₀)) h hp
    rw [even,norm_neg,show 2*(n+1)=2*n+1+1 by omega,pow_succ,pow_succ]
    calc
      _ ≤ _ := hv
      _ ≤ (1+δ) * ((1+δ)*(1+δ)^(2*n)) :=
        mul_le_mul_of_nonneg_left (hu.trans (mul_le_mul_of_nonneg_left (ih (by omega))
          (by positivity))) (by positivity)
      _ = _ := by ring

theorem even_le (h : b.Flat (2*N) δ) (hp : Tiny N δ) (hn : n ≤ N) :
    ‖b.even n‖ ≤ 2 := by
  refine (b.even_pow h hp.1 hn).trans ((pow_le_pow_right₀ ?_ (show 2*n ≤ 2*N by omega)).trans hp.2)
  exact le_add_of_nonneg_right hp.1

theorem sum_le (h : b.Flat (2*N) δ) (hp : Tiny N δ) (hn : n ≤ N) :
    ‖b.partialSum n‖ ≤ 2*n := by
  induction n with
  | zero => simp [partialSum]
  | succ n ih =>
    have hu := b.forward (b.toGrades.inside (by omega) (b.at_even n)) h hp.1
    have h₀ : 0 ≤ δ := hp.1
    have hw : ‖b.L (b.even n)‖ ≤ 2 := by
      refine (hu.trans (mul_le_mul_of_nonneg_left (b.even_pow h h₀ (by omega))
        (by positivity))).trans ?_
      rw [← pow_succ']
      exact (pow_le_pow_right₀ (le_add_of_nonneg_right h₀) (show 2*n+1 ≤ 2*N by omega)).trans hp.2
    rw [partialSum,Nat.cast_succ]
    exact (norm_add_le _ _).trans (by linarith [ih (by omega)])

theorem telescope (h : b.Flat (2*N) δ) (hp : Tiny N δ) (hn : n ≤ N) :
    ‖b.e - b.S (b.partialSum n) - b.even n‖ ≤ 2*n*δ := by
  induction n with
  | zero => simp [partialSum,even]
  | succ n ih =>
    have he := h (2*n) (by omega) _ (b.at_even n)
    have hu := he.trans (mul_le_mul_of_nonneg_left (b.even_le h hp (by omega)) hp.1)
    rw [partialSum,map_add,even,show b.e - (b.S (b.partialSum n) + b.S (b.L (b.even n))) -
        -b.L (b.L (b.even n)) = (b.e - b.S (b.partialSum n) - b.even n) - b.diff (b.even n)
        by simp only [S,diff,LinearMap.add_apply,LinearMap.sub_apply,LinearMap.comp_apply,
            LinearMap.id_apply]; abel,Nat.cast_succ]
    exact (norm_sub_le _ _).trans (by linarith [ih (by omega)])
end Bands

#print axioms Tiny
#print axioms Bands.even
#print axioms Bands.partialSum
#print axioms Bands.at_even
#print axioms Bands.at_sum
#print axioms Bands.even_pow
#print axioms Bands.even_le
#print axioms Bands.sum_le
#print axioms Bands.telescope
end SixBirdsBH.Replica.Gravitational.ThermalMark
