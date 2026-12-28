import SixBirdsBH.Replica.Gravitational.WallArcDiscriminant

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.WallInverse
open Filter MeasureTheory MeasureTheory.Measure Set Real
open scoped ENNReal Topology Interval
set_option maxHeartbeats 650000

variable {v V : ℝ → ℝ} {D : ℕ} {l r t : ℝ}

def factorSum (v : ℝ → ℝ) (t : ℝ) (x : Fin D → ℝ) :=
  ∑ p : Fin D × Fin D,
    (∏ j ∈ Finset.univ.erase p, factor v t (x j.2) (x j.1)) *
    chord v (x p.2) (x p.1)

theorem factors_diff (v : ℝ → ℝ) (t : ℝ) (x : Fin D → ℝ) :
    HasDerivAt (fun s => factors v s x) (factorSum v t x) t := by
  refine HasDerivAt.fun_finset_prod (f := fun p : Fin D × Fin D =>
    fun s => factor v s (x p.2) (x p.1)) (f' := fun p => chord v (x p.2) (x p.1)) ?_
  intro p _
  simpa [factor] using (((hasDerivAt_id' t).mul_const (chord v (x p.2) (x p.1))).const_add 1)

def slopeSum (V v : ℝ → ℝ) (t : ℝ) (x : Fin D → ℝ) :=
  ∑ i, deriv V (walk v t (x i)) * v (x i)

theorem potential_diff (hV : ContDiff ℝ 1 V) (v : ℝ → ℝ) (t : ℝ) (x : Fin D → ℝ) :
    HasDerivAt (fun s => ∑ i, V (walk v s (x i))) (slopeSum V v t x) t := by
  refine HasDerivAt.fun_sum (A := fun i s => V (walk v s (x i))) ?_
  intro i _
  have he : HasDerivAt (fun s => walk v s (x i)) (v (x i)) t := by
    simpa [walk] using (((hasDerivAt_id' t).mul_const (v (x i))).const_add (x i))
  exact ((hV.differentiable one_ne_zero _).hasDerivAt).comp t he

def changeWeight (V v : ℝ → ℝ) (t : ℝ) (x : Fin D → ℝ) :=
  (factorSum v t x * Real.exp (-(D:ℝ) * ∑ i, V (walk v t (x i))) +
   factors v t x * (Real.exp (-(D:ℝ) * ∑ i, V (walk v t (x i))) *
      (-(D:ℝ) * slopeSum V v t x))) * bohrRawVandermonde x

theorem measure_diff (hV : ContDiff ℝ 1 V) (v : ℝ → ℝ) (x : Fin D → ℝ) (t : ℝ) :
    HasDerivAt (fun s => shifted V v s x) (changeWeight V v t x) t :=
  ((factors_diff v t x).mul ((potential_diff hV v t x).const_mul (-(D:ℝ))).exp).mul_const _

def score (V v : ℝ → ℝ) (x : Fin D → ℝ) :=
  (∑ i, ∑ j, chord v (x i) (x j)) - (D:ℝ)*∑ i, deriv V (x i)*v (x i)

theorem score_eq (V v : ℝ → ℝ) (x : Fin D → ℝ) :
    changeWeight V v 0 x = bohrRawDensityWeight V x * score V v x := by
  unfold changeWeight score factorSum factors factor slopeSum walk bohrRawDensityWeight
  simp only [zero_mul,add_zero,Finset.prod_const_one,one_mul,Fintype.sum_prod_type]
  rw [Finset.sum_comm (f := fun i j => chord v (x j) (x i))]
  ring

#print axioms factorSum
#print axioms factors_diff
#print axioms slopeSum
#print axioms potential_diff
#print axioms changeWeight
#print axioms measure_diff
#print axioms score
#print axioms score_eq
end SixBirdsBH.Replica.Gravitational.WallInverse
