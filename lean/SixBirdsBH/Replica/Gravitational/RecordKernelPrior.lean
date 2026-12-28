import SixBirdsBH.Replica.Gravitational.RecordKernelBorn
import SixBirdsBH.Replica.Gravitational.TwinRecordTransfer

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.RecordKernel
open Matrix Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Matrix BigOperators Matrix.Norms.L2Operator
set_option maxHeartbeats 320000
open scoped ComplexOrder MatrixOrder
variable {W I : Type*} [MeasurableSpace W] [Fintype I] [DecidableEq I]
variable {n : ℕ}

open SoftClock TwinRecord HardRecord BohrThermalEmissionContinuumReturn BohrBeyRigidity
variable {l a C β lo hi Φ g Ω δ q T F : ℝ} {D : ℕ}

local instance : MeasurableSpace (Coupling D) := borel _
local instance : BorelSpace (Coupling D) := ⟨rfl⟩

theorem hard_meas (h : 0 < l) (a C : ℝ) (D : ℕ) :
    Measurable (fun w : Sample => energy l a C (readRaw D w)) := by
  have hm : Measurable (oldZ (D := D) l a) :=
    clipped_meas h (wallLaw l D) id measurable_id
  refine measurable_pi_lambda _ fun i => ?_
  simp_rw [hard_coordinate h]
  exact measurable_const.mul (measurable_const.sub
    (((measurable_pi_apply i).comp (hm.comp (read_meas D))).div measurable_const))

theorem Bp_meas (h : 0 < l) (ha : 0 < a) (R : Reference D) :
    Measurable (Bp h ha R) :=
  entries (values_meas (law h ha D) _ _ h (reference_unit h R.r))

theorem selected_meas (q : ℝ) {B : W → Coupling D} (hB : Measurable B) :
    Measurable (fun w => selectedBohrCoupling q (B w)) :=
  entries (fun i j => measurable_const.mul ((entry i j).comp hB))

theorem matrix_meas (h : 0 < l) (ha : 0 < a) (R : Reference D) :
    Measurable (physical h ha R.r R.e R.W) := by
  change Measurable (fun w => physical h ha R.r R.e R.W w)
  by_cases hd : 2 ≤ D
  · simp only [physical,if_pos hd]
    exact selected_meas _ (Bp_meas h ha R)
  · simp [physical,hd]

theorem thermal_meas {E : W → ListOf D} (hE : Measurable E) (β lo hi : ℝ) :
    Measurable (fun w => thermal β lo hi (E w)) := by
  have hs (i : Fin D) : Measurable (fun w => stub β lo hi (E w) i) := by
    have hc : Measurable (fun w => E w i) := (measurable_pi_apply i).comp hE
    exact Measurable.ite (hc measurableSet_Icc)
      (Real.continuous_exp.measurable.comp (measurable_const.mul hc).neg) measurable_const
  exact measurable_pi_lambda _ fun i =>
    (hs i).div (Finset.measurable_sum _ fun j _ => hs j)

theorem gibbs_meas {E : W → ListOf D} (hE : Measurable E) (β : ℝ) (J : Band) :
    Measurable (fun w => gibbs β (E w) J) := by
  have hc (i : Fin D) : Measurable (fun w => E w i) := (measurable_pi_apply i).comp hE
  have hw (i : Fin D) : Measurable (fun w => wt β (E w) i) :=
    Real.continuous_exp.measurable.comp (measurable_const.mul (hc i)).neg
  have hs (i : Fin D) : MeasurableSet {w | i ∈ slots (E w) J} := by
    rcases J with _ | ⟨u,v⟩
    · simp [slots]
    · simp only [slots,Finset.mem_filter,Finset.mem_univ,true_and]
      exact hc i measurableSet_Icc
  have hn : MeasurableSet {w | (slots (E w) J).Nonempty} := by
    have he : {w | (slots (E w) J).Nonempty} = ⋃ i, {w | i ∈ slots (E w) J} := by
      ext w
      simp [Finset.Nonempty]
    rw [he]
    exact MeasurableSet.iUnion hs
  have hf (i : Fin D) : MeasurableSet {w | i ∈ filled (E w) J} := by
    have he : {w | i ∈ filled (E w) J} =
        {w | (slots (E w) J).Nonempty}ᶜ ∪ {w | i ∈ slots (E w) J} := by
      ext w
      by_cases h : (slots (E w) J).Nonempty <;> simp [h,filled]
    rw [he]
    exact hn.compl.union (hs i)
  have ht : Measurable (fun w => ∑ j ∈ filled (E w) J, wt β (E w) j) := by
    have he (w : W) : (∑ j ∈ filled (E w) J, wt β (E w) j) =
        ∑ j, if j ∈ filled (E w) J then wt β (E w) j else 0 := by
      simp [Finset.sum_ite_mem]
    simp_rw [he]
    exact Finset.measurable_sum _ fun j _ => Measurable.ite (hf j) (hw j) measurable_const
  exact measurable_pi_lambda _ fun i =>
    Measurable.ite (hf i) ((hw i).div ht) measurable_const

#print axioms hard_meas
#print axioms Bp_meas
#print axioms matrix_meas
#print axioms thermal_meas
#print axioms gibbs_meas
end SixBirdsBH.Replica.Gravitational.RecordKernel
