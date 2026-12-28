import SixBirdsBH.Replica.Gravitational.QuenchedVacuum

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.Quenched
open SixBirdsBH.Evaporation Matrix Filter MeasureTheory
open scoped BigOperators Matrix Topology ComplexConjugate Matrix.Norms.L2Operator
open SoftClock TwinRecord HardRecord BohrSpectralQuantiles SourceLimit Fermion BohrThermalEmissionContinuumReturn
set_option maxHeartbeats 560000
variable {n m k d D : ℕ} {l a b c r : ℝ} {h : 0 < l}


open scoped ENNReal
attribute [local instance] nonzero_dim
variable {N p : ℕ → ℕ} {F : ∀ i, Fin 2 → Mat (N i)}
variable {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]
variable [StarRing B]
variable (hl : 0 < l) (H : Frozen N p (mixed l) F) (V : Vacuum l B)

def evalAt (R : Reference D) (f : SingleTest l) := (Probe.scalar f).eval hl R

theorem eval_le (R : Reference D) (f : SingleTest l) : ‖evalAt hl R f‖ ≤ ‖f‖ := by
  rw [evalAt,Probe.eval,l2_opNorm_diagonal,pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro i
  rw [Complex.norm_real]
  exact f.norm_coe_le_norm _

def continuousPart : SingleTest l →ₐ[ℝ] Fields N where
  toFun f := ⟨fun j => evalAt hl (slot H j) f,memℓp_infty_iff.mpr
    ⟨‖f‖,by rintro _ ⟨j,rfl⟩;exact eval_le _ _ _⟩⟩
  map_zero' := by
    refine lp.ext <| funext fun j => ?_
    change evalAt hl (slot H j) 0 = 0
    simp [evalAt,Probe.eval]
  map_one' := by
    refine lp.ext <| funext fun j => ?_
    change evalAt hl (slot H j) 1 = 1
    simp [evalAt,Probe.eval,diagonal_one]
  map_add' f g := by
    refine lp.ext <| funext fun j => ?_
    change evalAt hl (slot H j) (f+g) = evalAt hl (slot H j) f + evalAt hl (slot H j) g
    simp only [evalAt,Probe.eval,ContinuousMap.add_apply,Complex.ofReal_add]
    rw [← diagonal_add]
  map_mul' f g := by
    refine lp.ext <| funext fun j => ?_
    change evalAt hl (slot H j) (f*g) = evalAt hl (slot H j) f * evalAt hl (slot H j) g
    simp only [evalAt,Probe.eval,ContinuousMap.mul_apply,Complex.ofReal_mul,diagonal_mul_diagonal]
  commutes' c := by
    refine lp.ext <| funext fun j => ?_
    rw [Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one]
    change evalAt hl (slot H j) (c • 1) = c • (1 : Coupling (dim (N j)))
    ext i k
    simp [evalAt,Probe.eval,diagonal_apply,Matrix.one_apply,Complex.real_smul]

theorem continuous_section : Continuous (continuousPart hl H) := by
  apply LipschitzWith.continuous (K := 1)
  apply LipschitzWith.of_dist_le_mul
  intro f g
  rw [dist_eq_norm,dist_eq_norm,← map_sub,NNReal.coe_one,one_mul]
  exact lp.norm_le_of_forall_le (norm_nonneg _) fun j => eval_le hl (slot H j) (f-g)

#print axioms eval_le
#print axioms continuousPart
#print axioms continuous_section
end SixBirdsBH.Replica.Gravitational.Quenched
