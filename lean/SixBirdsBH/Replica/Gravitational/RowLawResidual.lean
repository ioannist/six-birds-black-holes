import SixBirdsBH.Replica.Gravitational.RowLawDiagonal
import SixBirdsBH.Replica.Gravitational.FrozenCentering

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.Pinch
open Filter MeasureTheory
open scoped BigOperators Topology
set_option maxHeartbeats 620000


open SixBirdsBH.Evaporation Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.L2Operator
open SoftClock TwinRecord HardRecord BohrSpectralQuantiles Fermion Quenched
open SourceLimit hiding X
open Polynomial
variable {N P : ℕ → ℕ} {F : ∀ i, Fin 2 → Mat (N i)} {D : ℕ} {l : ℝ} {x : Alg} {p y : ℝ[X]}
variable (h : 0 < l) (H : Frozen N P (mixed l) F)

theorem evaluated_probe (R : Reference D) (p : ℝ[X]) :
    realize l R (onA p) = (Probe.scalar (probe l p)).eval h R := by
  induction p using poly with
  | power i =>
    simp only [map_pow,Polynomial.aeval_X,energy_image,Quenched.diag,diagonal_pow,
      Probe.eval,probe,ContinuousMap.coe_mk,eval_pow,eval_X,Complex.ofReal_pow]
    congr 1
    funext j
    rw [Sslot,point_eq h (reference_unit h _),Pi.pow_apply]
  | plus f g hf hg =>
    rw [map_add,map_add,hf,hg]
    simp only [Probe.eval,probe,ContinuousMap.coe_mk,eval_add,Complex.ofReal_add]
    rw [←diagonal_add]
  | scale a f hf =>
    rw [map_smul,map_smul,hf]
    ext i j
    simp [Probe.eval,probe,diagonal_apply,eval_smul,Complex.real_smul]

theorem error_image (R : Reference D) (hp : Project (canonicalHeatQ l) p y) :
    realize l R (error p y) = (centeredProbe h (probe l p)).eval h R := by
  have he : (bare l R)ᴴ = bare l R := clipped_star R (l := l) 1
  rw [error,bb,both,map_sub,map_mul,map_mul,matter_image,evaluated_probe h R p,
    evaluated_probe h R y,project_eq h hp]
  simp only [centeredProbe,Probe.eval,he,bary,mul_assoc]

include h in
theorem field_mass :
    Tendsto (fun j => diagonalMass (bare l (slot H j))) atTop (𝓝 0) := by
  simpa only [matter_image] using
    diagonal_limit h H (present (by decide : B ≠ Cc)) (field_fades h)

include h in
theorem polynomial_row (p : ℝ[X]) :
    Tendsto (fun j => squaredAverage (bareResidual h (slot H j) (endpoint (probe l p))))
      atTop (𝓝 0) := by
  obtain ⟨y,hp⟩ := sandwich (dye (canonicalHeatQ l)) (by decide : A ≠ B) p
  have hb := present (by decide : B ≠ Cc)
  have he : error p y ∈ plain Cc :=
    sub_mem (mul_mem (mul_mem hb (allowed' p)) hb) (allowed' y)
  have ht := diagonal_limit h H he (centered_fades h hp)
  simp only [error_image h _ hp,diagonalMass,centered_eq,Complex.norm_real,Real.norm_eq_abs,sq_abs] at ht
  exact ht

#print axioms evaluated_probe
#print axioms error_image
#print axioms field_mass
#print axioms polynomial_row
end SixBirdsBH.Replica.Gravitational.Pinch
