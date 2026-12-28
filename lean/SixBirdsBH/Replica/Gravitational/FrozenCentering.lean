import SixBirdsBH.Replica.Gravitational.FrozenGrades

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.SourceLimit
open Matrix Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Matrix BigOperators Matrix.Norms.L2Operator
set_option maxHeartbeats 480000
open SoftClock TwinRecord HardRecord BohrSpectralQuantiles BohrBeyEquilibrium BohrThermalEmissionContinuumReturn BohrBeyRigidity
variable {l a C β lo hi Φ M K L q g Ω T F S : ℝ} {D : ℕ}
variable {W : Type*} [MeasurableSpace W]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {h : 0 < l} {R : ∀ d, Reference d} {n : ℕ → ℕ} {A : Actions l E}

def bareResidual (h : 0 < l) (R : Reference D) (u : SquareTest l) (i : Fin D) : ℝ :=
  residual h u (averageK h u) (bare l R) (oldLevel l R.r) i

theorem centered_eq (h : 0 < l) (f : SingleTest l) (R : Reference D) (i : Fin D) :
    (centeredProbe h f).eval h R i i = (bareResidual h R (endpoint f) i : ℂ) := by
  simp only [centeredProbe,Probe.eval,Matrix.sub_apply,diagonal_apply_eq,Matrix.mul_apply,
    Matrix.conjTranspose_apply,Matrix.diagonal_apply,ite_mul,zero_mul,Finset.sum_ite_eq,
    Finset.mem_univ,if_true,bareResidual,residual,weighted,Complex.ofReal_sub,Complex.ofReal_sum,
    Complex.ofReal_mul,← Complex.normSq_eq_norm_sq,Complex.normSq_eq_conj_mul_self,Complex.star_def]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  change _ = _ * (f (Sslot h R j) : ℂ)
  ring

theorem Native.diagonal (H : Native h A) (hw : SourceWords h R n A.mass) :
    Tendsto (fun j => diagonalMass (bare l (R (n j)))) atTop (𝓝 0) :=
  H.first.pinch_limit hw

theorem Native.column (H : Native h A) (hw : SourceWords h R n A.mass) (f : SingleTest l) :
    Tendsto (fun j => squaredAverage (bareResidual h (R (n j)) (endpoint f))) atTop (𝓝 0) := by
  have ht := (H.second f).pinch_limit hw
  simp only [diagonalMass,centered_eq,Complex.norm_real,Real.norm_eq_abs,sq_abs] at ht
  exact ht

#print axioms centered_eq
#print axioms Native.diagonal
#print axioms Native.column
end SixBirdsBH.Replica.Gravitational.SourceLimit
