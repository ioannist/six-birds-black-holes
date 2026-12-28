import SixBirdsBH.Replica.SynchronizedTracePreHilbert
import SixBirdsBH.Replica.SynchronizedMarginalMoment
import SixBirdsBH.Replica.CanonicalHeatOperatorReadout
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Topology.Algebra.LinearMapCompletion

/-! Bounded representations of the three original fields on the Hilbert
completion of the synchronized trace. -/
noncomputable section
open UniformSpace
open scoped RealInnerProductSpace

namespace SixBirdsBH.Replica

variable (lam d : ℝ) (hlam : 0 < lam) (hd : 0 < d)

abbrev CanonicalHeatPreHilbert := SynchronizedPreHilbert (canonicalHeatCrossing lam d)
  (canonical_heat_crossing_range lam d hlam hd.le) (canonical_heat_crossing_symm lam d)

abbrev CanonicalHeatHilbert := Completion (CanonicalHeatPreHilbert lam d hlam hd)

private abbrev polynomialEquiv : CanonicalHeatPreHilbert lam d hlam hd ≃ₗ[ℝ] SynchronizedAlgebra 3 :=
  SynchronizedPreHilbert.toPolynomial _ _ _

private def polynomialVector (p : SynchronizedAlgebra 3) : CanonicalHeatHilbert lam d hlam hd :=
  (polynomialEquiv lam d hlam hd).symm p

private def fieldRegulator (i : Fin 3) : ℝ := if i = 2 then lam*(2*d^2) else lam

include hlam hd in
private theorem field_regulator_pos (i : Fin 3) : 0 < fieldRegulator lam d i := by
  unfold fieldRegulator
  split <;> positivity

private theorem field_regulator_diag (i : Fin 3) :
    canonicalHeatCrossing lam d i i = canonicalHeatQ (fieldRegulator lam d i) := by
  by_cases hi : i = 2
  · simp only [canonicalHeatCrossing,fieldRegulator,hi,if_true,canonicalHeatQ]
    rw [Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp]
    congr 1
    ring
  · simp [canonicalHeatCrossing,fieldRegulator,hi]

private def preHilbertFieldLinear (i : Fin 3) :
    CanonicalHeatPreHilbert lam d hlam hd →ₗ[ℝ] CanonicalHeatPreHilbert lam d hlam hd where
  toFun x := (polynomialEquiv lam d hlam hd).symm (FreeAlgebra.ι ℝ i * polynomialEquiv lam d hlam hd x)
  map_add' x y := by simp [mul_add]
  map_smul' r x := by simp

private def preHilbertField (i : Fin 3) :
    CanonicalHeatPreHilbert lam d hlam hd →L[ℝ] CanonicalHeatPreHilbert lam d hlam hd := by
  let l := fieldRegulator lam d i
  have hl := field_regulator_pos lam d hlam hd i
  let R := 2/Real.sqrt (1-canonicalHeatQ l)
  have hq : canonicalHeatQ l < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hR : 0 < R := div_pos (by norm_num) (Real.sqrt_pos_of_pos (by linarith))
  refine (preHilbertFieldLinear lam d hlam hd i).mkContinuous R ?_
  intro x
  obtain ⟨p,rfl⟩ := (polynomialEquiv lam d hlam hd).symm.surjective x
  obtain ⟨B,hB,hMoments⟩ := synchronized_trace_single_colour_growth
    (canonicalHeatCrossing lam d) i l hl (field_regulator_diag lam d i)
  change ‖SynchronizedPreHilbert.evaluate _ _ _ (FreeAlgebra.ι ℝ i * p)‖ ≤
    R*‖SynchronizedPreHilbert.evaluate _ _ _ p‖
  exact SynchronizedPreHilbert.norm_left_mul_of_moment_growth _ _ _ _ p (FreeAlgebra.star_ι i) B R hB hR
    (fun n => (le_abs_self _).trans (hMoments n))

def canonicalHeatField (i : Fin 3) :
    CanonicalHeatHilbert lam d hlam hd →L[ℝ] CanonicalHeatHilbert lam d hlam hd :=
  (preHilbertField lam d hlam hd i).completion

theorem canonical_heat_field_polynomial (i : Fin 3) (p : SynchronizedAlgebra 3) :
    canonicalHeatField lam d hlam hd i (polynomialVector lam d hlam hd p) =
      polynomialVector lam d hlam hd (FreeAlgebra.ι ℝ i * p) := by
  unfold canonicalHeatField polynomialVector
  rw [ContinuousLinearMap.completion_apply_coe]
  change (↑((polynomialEquiv lam d hlam hd).symm
    (FreeAlgebra.ι ℝ i * polynomialEquiv lam d hlam hd ((polynomialEquiv lam d hlam hd).symm p))) :
      CanonicalHeatHilbert lam d hlam hd) = _
  rw [LinearEquiv.apply_symm_apply]

def canonicalHeatRepresentation : SynchronizedAlgebra 3 →ₐ[ℝ]
    (CanonicalHeatHilbert lam d hlam hd →L[ℝ] CanonicalHeatHilbert lam d hlam hd) :=
  FreeAlgebra.lift ℝ (canonicalHeatField lam d hlam hd)

private theorem canonical_heat_representation_polynomial (a p : SynchronizedAlgebra 3) :
    canonicalHeatRepresentation lam d hlam hd a (polynomialVector lam d hlam hd p) =
      polynomialVector lam d hlam hd (a*p) := by
  induction a using FreeAlgebra.induction generalizing p with
  | grade0 r =>
    rw [AlgHom.commutes,Algebra.algebraMap_eq_smul_one,ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.one_apply,← Algebra.smul_def]
    simp [polynomialVector]
  | grade1 i =>
    simpa only [canonicalHeatRepresentation,FreeAlgebra.lift_ι_apply] using
      canonical_heat_field_polynomial lam d hlam hd i p
  | mul a b ha hb => rw [map_mul,ContinuousLinearMap.mul_apply,hb,ha,mul_assoc]
  | add a b ha hb =>
    rw [map_add,ContinuousLinearMap.add_apply,ha,hb,add_mul]
    simp [polynomialVector,Completion.coe_add]

def canonicalHeatVacuumState :
    (CanonicalHeatHilbert lam d hlam hd →L[ℝ] CanonicalHeatHilbert lam d hlam hd) →L[ℝ] ℝ :=
  let Ω := polynomialVector lam d hlam hd 1
  (innerSL ℝ Ω).comp (ContinuousLinearMap.apply ℝ (CanonicalHeatHilbert lam d hlam hd) Ω)

/-- The vacuum state on the bounded operators returns the original trace
on every polynomial in the same three fields. -/
theorem canonical_heat_vacuum_trace (a : SynchronizedAlgebra 3) :
    canonicalHeatVacuumState lam d hlam hd (canonicalHeatRepresentation lam d hlam hd a) =
      canonicalHeatTrace lam d a := by
  change ⟪polynomialVector lam d hlam hd 1,
    canonicalHeatRepresentation lam d hlam hd a (polynomialVector lam d hlam hd 1)⟫ = _
  rw [canonical_heat_representation_polynomial,mul_one]
  unfold polynomialVector
  rw [Completion.inner_coe]
  change synchronizedTrace (canonicalHeatCrossing lam d) (star 1 * a) = _
  rw [star_one,one_mul]
  rfl

theorem canonical_heat_representation_selfAdjoint (a : SynchronizedAlgebra 3) (ha : star a = a) :
    IsSelfAdjoint (canonicalHeatRepresentation lam d hlam hd a) := by
  apply LinearMap.IsSymmetric.isSelfAdjoint
  intro x y
  change ⟪canonicalHeatRepresentation lam d hlam hd a x, y⟫ =
    ⟪x, canonicalHeatRepresentation lam d hlam hd a y⟫
  refine Completion.induction_on₂ x y (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro u v
  obtain ⟨p,rfl⟩ := (polynomialEquiv lam d hlam hd).symm.surjective u
  obtain ⟨q,rfl⟩ := (polynomialEquiv lam d hlam hd).symm.surjective v
  change ⟪canonicalHeatRepresentation lam d hlam hd a (polynomialVector lam d hlam hd p),
      polynomialVector lam d hlam hd q⟫ =
    ⟪polynomialVector lam d hlam hd p,
      canonicalHeatRepresentation lam d hlam hd a (polynomialVector lam d hlam hd q)⟫
  rw [canonical_heat_representation_polynomial,canonical_heat_representation_polynomial]
  unfold polynomialVector
  rw [Completion.inner_coe,Completion.inner_coe]
  change synchronizedTrace (canonicalHeatCrossing lam d) (star (a*p)*q) =
    synchronizedTrace (canonicalHeatCrossing lam d) (star p*(a*q))
  rw [StarMul.star_mul,ha,mul_assoc]

set_option synthInstance.maxHeartbeats 150000 in
local instance : IsTopologicalRing
    (CanonicalHeatHilbert lam d hlam hd →L[ℝ] CanonicalHeatHilbert lam d hlam hd) where
  continuous_add := continuous_add
  continuous_neg := continuous_neg
  continuous_mul := (isBoundedBilinearMap_comp (𝕜 := ℝ) (E := CanonicalHeatHilbert lam d hlam hd)).continuous

set_option synthInstance.maxHeartbeats 150000 in
theorem canonical_heat_edge_on_hilbert (β Φ g : ℝ) (hΦ : Φ ≠ 0) :
    canonicalEdgeHeat lam d β Φ g =
      canonicalHeatVacuumState lam d hlam hd (NormedSpace.exp ((-β) • canonicalHamiltonian
        (A := CanonicalHeatHilbert lam d hlam hd →L[ℝ] CanonicalHeatHilbert lam d hlam hd) lam d Φ g
        (canonicalHeatField lam d hlam hd 0) (canonicalHeatField lam d hlam hd 1)
        (canonicalHeatField lam d hlam hd 2))) / (canonicalHeatEdgeFactor lam)^2 := by
  simpa only [canonicalHeatRepresentation,FreeAlgebra.lift_ι_apply] using
    canonical_edge_heat_eq_gibbs
      (A := CanonicalHeatHilbert lam d hlam hd →L[ℝ] CanonicalHeatHilbert lam d hlam hd)
      (canonicalHeatRepresentation lam d hlam hd)
      (canonicalHeatVacuumState lam d hlam hd) lam d β Φ g hlam.ne' hΦ
      (canonical_heat_vacuum_trace lam d hlam hd)

#print axioms canonical_heat_field_polynomial
#print axioms canonical_heat_vacuum_trace
#print axioms canonical_heat_representation_selfAdjoint
#print axioms canonical_heat_edge_on_hilbert

end SixBirdsBH.Replica
