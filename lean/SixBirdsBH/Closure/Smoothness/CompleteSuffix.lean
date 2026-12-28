import SixBirdsBH.Closure.Smoothness.LaboratoryExchange
import SixBirdsBH.Closure.Smoothness.NormalRecordPrices

/-! Half trace error after *any* complete future instrument. Hidden
indices are traced out only after forming the normalized branches. -/
noncomputable section
open scoped Matrix Kronecker Matrix.Norms.L2Operator MatrixOrder ComplexOrder
namespace SixBirdsBH.Closure.Smoothness.CompleteSuffix
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Instruments SixBirdsBH.Replica.Scrambling
  NormalRecordPrices CompletedFlaggedBell GroupedBellRecords ControlledWordBounds
set_option synthInstance.maxSize 1300
set_option maxHeartbeats 1500000
variable {I C K O : Type} [Fintype I] [DecidableEq I] [Fintype C] [Fintype K]
    [Fintype O] [DecidableEq O]

def deliver (M : Instrument I O C K) (X : CMatrix I I) : CQ C O :=
  fun c => M.branch c X
def pull (M : Instrument I O C K) (T : CQ C O) :=
  ∑ c, ∑ k, (M.op c k)ᴴ * T c * M.op c k
def stack (M : Instrument I O C K) : CMatrix (O × C × K) I :=
  fun p i => M.op p.2.1 p.2.2 p.1 i

omit [DecidableEq O] in
theorem action (M : Instrument I O C K) (X : CMatrix I I) (T : CQ C O) :
    prob (deliver M X) T = (pull M T * X).trace.re := by
  simp only [prob,deliver,Instrument.branch,krausMap,pull,Matrix.mul_sum,Finset.sum_mul,
    Matrix.trace_sum,Complex.re_sum]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun k _ => ?_
  rw [← Matrix.mul_assoc (T c) (M.op c k * X) _, Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

omit [DecidableEq O] in
theorem pull_matrix [DecidableEq C] [DecidableEq K] (M : Instrument I O C K) (T : CQ C O) :
    pull M T = (stack M)ᴴ *
      Matrix.blockDiagonal (fun p : C × K => T p.1) * stack M := by
  have hh (i : I) (p : C × K) (j : O) :
      ((stack M)ᴴ * Matrix.blockDiagonal (fun p : C × K => T p.1)) i (j,p) =
        ((M.op p.1 p.2)ᴴ * T p.1) i j := by
    rw [Matrix.mul_apply,Matrix.mul_apply,Fintype.sum_prod_type]
    simp [Matrix.blockDiagonal_apply,Matrix.conjTranspose_apply,stack]
  ext i j
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [pull,Matrix.sum_apply,hh,stack]
  conv_rhs => rw [Finset.sum_comm]
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_apply]

theorem pull_bound (M : Instrument I O C K) (T : CQ C O) (ht : probes T) :
    ‖pull M T‖ ≤ 1 := by
  classical
  let V := stack M
  let L := Matrix.blockDiagonal (fun p : C × K => T p.1)
  have he : Vᴴ * V = 1 := by
    have hh := pull_matrix M (fun _ => 1)
    have ho : Matrix.blockDiagonal (fun _ : C × K => (1 : CMatrix O O)) = 1 :=
      Matrix.blockDiagonal_one
    simpa [V,pull,M.complete,ho] using hh.symm
  have hv : ‖V‖*‖V‖ ≤ 1 := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self,he]
    exact matrix_unitary_norm_le_one (1 : Matrix.unitaryGroup I ℂ)
  have hl : ‖L‖ ≤ 1 := by
    letI : CStarAlgebra (CMatrix O O) := {}
    letI : CStarAlgebra (CMatrix (O × C × K) (O × C × K)) := {}
    exact (NonUnitalStarAlgHom.norm_apply_le bank (fun p : C × K => T p.1)).trans
      ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun p => ht p.1)
  rw [pull_matrix]
  refine (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right
    (Matrix.l2_opNorm_mul _ _) (norm_nonneg _ ) |>.trans ?_)
  rw [Matrix.l2_opNorm_conjTranspose]
  exact (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (norm_nonneg _) hl)
    (norm_nonneg _)).trans hv

theorem contract (M : Instrument I O C K) (X Y : CMatrix I I) :
    halfDistance (deliver M X) (deliver M Y) ≤ (1/2:ℝ)*traceNorm (X-Y) := by
  apply dual
  intro T ht
  rw [action,action,← Complex.sub_re,← Matrix.trace_sub,← Matrix.mul_sub]
  linarith [(trace_pair_le_traceNorm _ (X-Y)).trans
    (mul_le_of_le_one_left (traceNorm_nonneg_all _) (pull_bound M T ht))]

theorem triangle (X Y Z : CQ C O) :
    halfDistance X Z ≤ halfDistance X Y + halfDistance Y Z := by
  unfold halfDistance
  rw [← mul_add,← Finset.sum_add_distrib]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact Finset.sum_le_sum (fun c _ => by simpa using traceNorm_add_le (X c-Y c) (Y c-Z c))

def mix (δ : ℝ) (X Y : Density I) :=
  X.matrix + (δ:ℂ) • (Y.matrix - X.matrix)

omit [DecidableEq O] in
theorem expectation (X : Density I) (T : CMatrix I I) (ht : ‖T‖ ≤ 1) :
    |(T * X.matrix).trace.re| ≤ 1 := by
  have hn : traceNorm X.matrix = 1 := by
    rw [traceNorm,CFC.abs_of_nonneg _ (Matrix.nonneg_iff_posSemidef.mpr X.positive),
      X.trace_one,Complex.one_re]
  have hi := trace_pair_le_traceNorm T X.matrix
  have hlo := trace_pair_le_traceNorm (-T) X.matrix
  rw [hn,mul_one] at hi
  rw [hn,mul_one,norm_neg, Matrix.neg_mul,Matrix.trace_neg,Complex.neg_re] at hlo
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem faithful (M : Instrument I O C K) (X Y : Density I) {δ : ℝ} (hd : 0 ≤ δ) :
    halfDistance (deliver M (mix δ X Y)) (deliver M X.matrix) ≤ δ := by
  apply dual
  intro T ht
  have h := pull_bound M T ht
  have ha := (abs_le.mp (expectation X _ h)).1
  have hb := (abs_le.mp (expectation Y _ h)).2
  rw [action,action,mix,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_sub,
    Matrix.trace_add,Matrix.trace_smul,Matrix.trace_sub,Complex.add_re,smul_eq_mul,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.sub_re]
  nlinarith [mul_le_mul_of_nonneg_left (sub_le_sub hb ha) hd]

theorem reference {J R : Type} [Fintype J] [DecidableEq J] [Fintype R] [DecidableEq R]
    (M : Instrument (R × J) O C K) (ρ : Density (R × J)) {U V : CMatrix J J} {b : ℝ}
    (h : Close U V b) :
    let A := (1 : CMatrix R R) ⊗ₖ U
    let B := (1 : CMatrix R R) ⊗ₖ V
    halfDistance (deliver M (A * ρ.matrix * Aᴴ)) (deliver M (B * ρ.matrix * Bᴴ)) ≤ b :=
  (contract _ _ _).trans ((h.ref R).state ρ)

#print axioms expectation
#print axioms faithful
#print axioms reference

#print axioms action
#print axioms pull_matrix
#print axioms pull_bound
#print axioms contract
#print axioms triangle
