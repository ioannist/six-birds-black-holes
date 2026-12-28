import SixBirdsBH.Replica.Gravitational.QuantumLiteral
import SixBirdsBH.Replica.Gravitational.RecordKernelFullBand

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.MarkedLimit.Edited
open Matrix Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Matrix BigOperators Matrix.Norms.L2Operator
set_option maxHeartbeats 960000
open SoftClock TwinRecord HardRecord BohrSpectralQuantiles BohrBeyEquilibrium BohrThermalEmissionContinuumReturn BohrBeyRigidity
variable {l a C β lo hi Φ M K L q g Ω T F S : ℝ} {D : ℕ}
variable {W : Type*} [MeasurableSpace W]

open SourceLimit
variable {n : ℕ → ℕ} {δ ε η r : ℝ} {k m : ℕ}
variable {H : Type*} [MetricSpace H] [CompactSpace H]
open RecordKernel
variable {R : ℝ} {j : ℕ}


def tilt (β lo hi j : ℝ) (E : ListOf D) :=
  massAt (β+j) lo hi E / massAt β lo hi E

theorem stub_in (hb : 0 ≤ β) {E : ListOf D} {i : Fin D} (he : 0 ≤ E i) :
    stub β lo hi E i ∈ Icc 0 1 := by
  unfold stub;split
  · exact ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hb he))⟩
  exact ⟨le_rfl,zero_le_one⟩

theorem tilt_in {j : ℝ} (hj : 0 ≤ j) {E : ListOf D} (he : ∀ i, 0 ≤ E i)
    (hz : 0 < massAt β lo hi E) : tilt β lo hi j E ∈ Icc 0 1 := by
  refine ⟨div_nonneg (Finset.sum_nonneg fun i _ => by unfold stub;split <;> positivity)
    hz.le,(div_le_one hz).mpr (Finset.sum_le_sum fun i _ => ?_)⟩
  unfold stub
  split
  · exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right hj) (he i)))
  exact le_rfl

theorem tilt_eq (j : ℝ) (E : ListOf D) (hz : 0 < massAt (β+j) lo hi E)
    (i : Fin D) :
    thermal β lo hi E i * Real.exp (-(j*E i)) =
    tilt β lo hi j E * thermal (β+j) lo hi E i := by
  have he : stub β lo hi E i * Real.exp (-(j*E i)) = stub (β+j) lo hi E i := by
    unfold stub; split
    · rw [←Real.exp_add];congr 1;ring
    exact zero_mul _
  unfold thermal tilt
  rw [div_mul_eq_mul_div,he,div_mul_div_comm]
  rw [mul_comm (massAt β lo hi E),mul_div_mul_left _ _ hz.ne']

theorem read_tilt (q g Ω δ j : ℝ) (E : ListOf D) (B : Coupling D)
    (f : Tape m → ℝ) (hz : 0 < massAt (β+j) lo hi E) :
    jointBorn E (selectedBohrCoupling q B) g Ω δ (thermal β lo hi E)
      (fun e r => Real.exp (-(j*e))*f r) =
    tilt β lo hi j E * views q g Ω (β+j) lo hi δ f E B := by
  classical
  unfold jointBorn views bohrQuantumRecordExpectation
  simp only [pureAt,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true,
    Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun i _ => ?_
  rw [←mul_assoc,←mul_assoc,←mul_assoc,mul_right_comm (thermal β lo hi E i),
    tilt_eq j E hz]
  ring

#print axioms tilt
#print axioms stub_in
#print axioms tilt_in
#print axioms tilt_eq
#print axioms read_tilt
end SixBirdsBH.Replica.Gravitational.MarkedLimit.Edited
