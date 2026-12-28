import SixBirdsBH.Replica.Gravitational.MarkedReturn
import SixBirdsBH.Replica.Gravitational.BohrTaggedSmallTick

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.MarkedLimit
open Matrix Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Matrix BigOperators Matrix.Norms.L2Operator
set_option maxHeartbeats 480000
open SoftClock TwinRecord HardRecord BohrSpectralQuantiles BohrBeyEquilibrium BohrThermalEmissionContinuumReturn BohrBeyRigidity
variable {l a C β lo hi Φ M K L q g Ω T F S : ℝ} {D : ℕ}
variable {W : Type*} [MeasurableSpace W]

open SourceLimit
variable {n : ℕ → ℕ} {δ ε η r : ℝ} {k m : ℕ}
variable {H : Type*} [MetricSpace H] [CompactSpace H]
namespace Inner
open scoped ComplexOrder
variable (E : ListOf D) (B : Coupling D) (g Ω : ℝ)

def V (t : ℝ) := finiteEmissionOperations E B g Ω t none

theorem V_zero : V E B g Ω 0 = 1 := by
  let h := (bohr_emission_rate_positive E B g Ω).isHermitian
  simp only [V,finiteEmissionOperations]
  rw [h.cfc_eq]
  have hz : emissionSurvivalWeight 0 = fun _ => 1 := by funext i; simp [emissionSurvivalWeight]
  rw [hz]
  let A := Unitary.conjStarAlgAut ℂ _ h.eigenvectorUnitary
  have he : h.cfc (fun _ => 1) = A 1 := by
    change A (diagonal (fun _ : Fin D => ((1 : ℝ) : ℂ))) = _
    simp
  rw [he,map_one]
  simp [emissionFreePhase]

theorem V_cont : Continuous (V E B g Ω) := by
  let h := (bohr_emission_rate_positive E B g Ω).isHermitian
  have hc : Continuous (emissionFreePhase E) := by
    unfold emissionFreePhase
    apply continuous_matrix
    intro i j
    simp only [Matrix.diagonal_apply]
    split_ifs <;> fun_prop
  unfold V
  simp only [finiteEmissionOperations]
  apply Continuous.mul hc
  simp_rw [h.cfc_eq]
  let U := (h.eigenvectorUnitary : Coupling D)
  change Continuous (fun t => U * diagonal (fun k : Fin D =>
    (emissionSurvivalWeight t (h.eigenvalues k) : ℂ)) * Uᴴ)
  apply Continuous.mul _ continuous_const
  apply Continuous.mul continuous_const
  apply Continuous.matrix_diagonal
  apply continuous_pi
  intro i
  unfold emissionSurvivalWeight
  fun_prop

theorem V_add (s t : ℝ) : V E B g Ω (s+t) = V E B g Ω s * V E B g Ω t := by
  let R := bohrEmissionRate E B g Ω
  let h := (bohr_emission_rate_positive E B g Ω).isHermitian
  have hc : Commute R (emissionFreePhase E t) := by
    show R * _ = _ * R
    ext i j
    rw [emissionFreePhase,Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases he : E i = E j
    · rw [he,mul_comm]
    · rw [show R i j = 0 from bohr_emission_rate_same_energy E B g Ω he,zero_mul,mul_zero]
  have hU : emissionFreePhase E (s+t) = emissionFreePhase E s * emissionFreePhase E t := by
    unfold emissionFreePhase
    rw [diagonal_mul_diagonal]
    congr 1
    funext i
    rw [← Complex.exp_add]
    push_cast
    congr 1
    ring
  have hW : cfc (emissionSurvivalWeight (s+t)) R =
      cfc (emissionSurvivalWeight s) R * cfc (emissionSurvivalWeight t) R := by
    unfold R
    rw [h.cfc_eq,h.cfc_eq,h.cfc_eq,IsHermitian.cfc,IsHermitian.cfc,IsHermitian.cfc,← map_mul,diagonal_mul_diagonal]
    apply congrArg
    congr 1
    funext i
    simp only [Function.comp_apply,RCLike.ofReal_eq_complex_ofReal]
    rw [← Complex.ofReal_mul,emissionSurvivalWeight,emissionSurvivalWeight,
      emissionSurvivalWeight,← Real.exp_add]
    congr 2
    ring
  simp only [V,finiteEmissionOperations]
  rw [hU,hW,mul_assoc,mul_assoc,← mul_assoc (emissionFreePhase E t),
    ← (hc.cfc_real (emissionSurvivalWeight s)).eq,mul_assoc]

end Inner

#print axioms Inner.V_zero
#print axioms Inner.V_cont
#print axioms Inner.V_add
end SixBirdsBH.Replica.Gravitational.MarkedLimit
