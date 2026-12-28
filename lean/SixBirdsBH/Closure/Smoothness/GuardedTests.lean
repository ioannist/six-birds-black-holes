import SixBirdsBH.Closure.Smoothness.GuardedCut
import SixBirdsBH.Closure.Smoothness.GuardedSpectators

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.ProtectedReader
open scoped Matrix Kronecker Matrix.Norms.L2Operator InnerProductSpace
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Replica.Scrambling
open SixBirdsBH.Access SixBirdsBH.Recovery SixBirdsBH.Instruments
open CompleteSuffix CalibratedCommands JointWordErrors NormalRecordPrices ReadoutReplacements
  CalibratedPulses CompletedFlaggedBell GroupedBellRecords WholeRadiationChart
open SixBirdsBH.Closure.Approximate.SelectedEarlyEstimate
open Filter
open scoped Topology
set_option synthInstance.maxSize 2000
set_option maxHeartbeats 1650000
variable {F R J : Type} [Fintype F] [DecidableEq F] [Fintype R] [DecidableEq R]
    [Fintype J] [DecidableEq J] {n m : ℕ} {u d δ : ℝ}
variable {C I O K : Type} [Fintype C] [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    [Fintype K] {N : ℕ}

open SixBirdsBH.Access.TerminalField
open scoped ComplexOrder MatrixOrder

def Effect (T : CMatrix I I) := T.PosSemidef ∧ (1-T).PosSemidef

theorem effect {V : CMatrix O I} (h : IsEncoding V) {T : CMatrix I I} (ht : Effect T) :
    Effect (V*T*Vᴴ) := by
  refine ⟨ht.1.mul_mul_conjTranspose_same V,?_⟩
  have he : Vᴴ * V = 1 := h
  have hp : (1 - V * Vᴴ).PosSemidef := by
    have hh := Matrix.posSemidef_conjTranspose_mul_self (1-V*Vᴴ)
    simpa [Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_assoc,← Matrix.mul_assoc Vᴴ V,he] using hh
  have ht' := hp.add (ht.2.mul_mul_conjTranspose_same V)
  rw [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,sub_add_sub_cancel] at ht'
  exact ht'

theorem test {T : CQ C (R × Basis F)} (ht : ∀ i, Effect (T i)) (n : ℕ) :
    ∀ i, Effect (printed n T i) := by
  intro i
  exact effect (local_product_isometry _ _ (by simp [IsEncoding]) (writer F n).iso) (ht i)

theorem matrix_trace (e : I ≃ J × R) (X : CMatrix I I) :
    (partialTraceRight (relocate e X)).trace = X.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, partialTraceRight, relocate,
    Matrix.submatrix_apply,Matrix.of_apply]
  rw [← Fintype.sum_prod_type (fun p : J × R => X (e.symm p) (e.symm p))]
  exact Equiv.sum_comp e.symm (fun i => X i i)

theorem branch_trace (X : CQ C (R × Basis F)) (n : ℕ) (c : C) :
    (printed n X c).trace = (X c).trace := by
  let V := (1 : CMatrix R R) ⊗ₖ (writer F n).V
  have hv : Vᴴ*V = 1 := local_product_isometry _ _ (by simp [IsEncoding]) (writer F n).iso
  change (V * X c * Vᴴ).trace = _
  rw [Matrix.trace_mul_comm,← Matrix.mul_assoc,hv,Matrix.one_mul]

theorem score (X : CQ C (R × Basis F)) (Y : CQ C (R × Ports F n)) (T : CQ C (R × Basis F))
    (ht : ∀ i, Effect (T i)) (hx : (∑ i, (Y i).trace.re) = ∑ i, (X i).trace.re)
    (h : halfDistance Y (printed n X) ≤ u) :
    |prob Y (printed n T) - prob X T| ≤ u := by
  have he := test ht n
  have hc := terminal_cq_effect_expectation_bound (printed n T) Y (printed n X)
    (fun c => (he c).1) (fun c => (he c).2) (by simp only [branch_trace,hx])
  simp only [Matrix.mul_sub,Matrix.trace_sub,Complex.sub_re,
    Finset.sum_sub_distrib,fun c => (writer_test n X T c).2] at hc
  exact hc.trans h

theorem marginal_total (ρ : Density (C × I × Far m n)) :
    (∑ c, (native ρ c).trace.re) = 1 := by
  have h (c : C) : (native ρ c).trace = (record ρ c).trace := by
    simp [native,partialTraceSpec,Matrix.trace,Fintype.sum_prod_type]
  simp only [h,(complete ρ).2]

#print axioms effect
#print axioms test
#print axioms matrix_trace
#print axioms branch_trace
#print axioms score
#print axioms marginal_total
end SixBirdsBH.Closure.Smoothness.ProtectedReader
