import SixBirdsBH.Closure.Smoothness.TrainLogDet

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.CompactReader
open Filter Set Real Matrix
open scoped Topology BigOperators
set_option maxHeartbeats 1200000

abbrev Ax (m : ℕ) := Fin m × Bool

/-- Two unconditioned oscillator states on the same circular modes.
The comparison variable is the deviation G₀ - I/2. The train
quadrature matrix is 2 G₁. The spectrum and the number law of the
train are distinct countable probability distributions. -/
structure Reader (m : ℕ) where
  D : Matrix (Ax m) (Ax m) ℝ
  Q : Matrix (Ax m) (Ax m) ℝ
  base : D.IsHermitian
  train : Q.IsHermitian
  q : Law
  p : Law
  spectrum : Law
  occupied : Fin m → ℝ
  mean : HasSum (fun n : ℕ => p.p n*n) (∑ i, occupied i)
  number : ∀ i, Q (i,true) (i,true) + Q (i,false) (i,false) = 2+4*occupied i
  thermal : Overlap q D m
  pur : ℝ
  S : EReal
  square : HasSum (fun n => spectrum.p n ^ 2) pur
  entropy : spectrum.densityEntropy S
  overlap : pur^2*Q.det = 1

namespace Reader
variable {m : ℕ} (r : Reader m)

def X := ∑ i, r.occupied i

theorem size (m : ℕ) : Fintype.card (Ax m) = 2*m := by
  simp [Ax,Nat.mul_comm]

theorem trace : r.Q.trace - (Fintype.card (Ax m) : ℝ) = 4*r.X := by
  rw [Matrix.trace,Fintype.sum_prod_type,size]
  simp only [Matrix.diag_apply,Fintype.sum_bool,r.number,Finset.sum_add_distrib,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← Finset.mul_sum]
  unfold X
  push_cast
  ring

theorem positive : 0 < r.pur := by
  have h : 0 ≤ r.pur := r.square.tsum_eq ▸ tsum_nonneg (fun i => sq_nonneg (r.spectrum.p i))
  refine lt_of_le_of_ne h ?_
  intro he
  have ht := r.overlap
  rw [← he] at ht
  norm_num at ht

theorem baseline {D : ℝ} (h : ∀ v, ‖v‖ = 1 → |form r.D v| ≤ D) :
    r.D.trace ≤ (Fintype.card (Ax m) : ℝ)*D := by
  rw [r.base.trace_eq_sum_eigenvalues]
  have ht := Finset.sum_le_sum (s:=Finset.univ) (fun i _ =>
    (le_abs_self _).trans (h (r.base.eigenvectorBasis i) (r.base.eigenvectorBasis.norm_eq_one i)))
  simp only [read r.base,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at ht
  simpa using ht

end Reader

#print axioms Reader.size
#print axioms Reader.trace
#print axioms Reader.positive
#print axioms Reader.baseline
end SixBirdsBH.Closure.Smoothness.CompactReader
