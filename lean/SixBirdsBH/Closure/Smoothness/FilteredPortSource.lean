import SixBirdsBH.Closure.Smoothness.ParitySource
import SixBirdsBH.Evaporation.EntropyBounds

/-! The complete finite comparison source of the lambda=1/3 local filter.
Its flags and fallback are real tensor factors. This constructs a positive
trace-one density, and computes actual partial traces in literal port charts.
The field-to-producer approximation is a separate source-class theorem;
this file does not identify the actual field with its TMS comparison. -/
noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder

namespace SixBirdsBH.Closure.Smoothness.FilteredPortSource

open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
open SixBirdsBH.Access SixBirdsBH.Instruments SixBirdsBH.Decoding

attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2400000

abbrev AB := Qubit × Qubit
abbrev Flags := Qubit × Qubit
abbrev Ports := AB × Flags

/-- The normalized success density has ket (3|00>+|11>)/sqrt(10). -/
def success : Density AB := ParitySource.pairState (1/3)

/-- The actual unconditional comparison: success80/81, failure1/81.
Failure data are A0/B1 and BOTH failure flags are retained. -/
def source : Density Ports :=
  Density.mix (80/81) (by norm_num) (by norm_num)
    (success.tensor (basisState ((0,0) : Flags)))
    (basisState (((0,1),(1,1)) : Ports))

def successZero : Ports := ((0,0),(0,0))
def successOne : Ports := ((1,1),(0,0))
def failure : Ports := ((0,1),(1,1))

/-- Full complex matrix, including the low-level coherence and the failure. -/
theorem source_entry (i j : Ports) :
    source.matrix i j =
      (if i=successZero ∧ j=successZero then (8/9 : ℂ) else 0) +
      (if i=successZero ∧ j=successOne then (8/27 : ℂ) else 0) +
      (if i=successOne ∧ j=successZero then (8/27 : ℂ) else 0) +
      (if i=successOne ∧ j=successOne then (8/81 : ℂ) else 0) +
      (if i=failure ∧ j=failure then (1/81 : ℂ) else 0) := by
  rcases i with ⟨⟨a,b⟩,⟨s,t⟩⟩
  rcases j with ⟨⟨c,d⟩,⟨u,v⟩⟩
  fin_cases a <;> fin_cases b <;> fin_cases s <;> fin_cases t <;>
    fin_cases c <;> fin_cases d <;> fin_cases u <;> fin_cases v <;>
    norm_num [source, success, Density.mix, Density.tensor,
      Matrix.kronecker_apply, Matrix.smul_apply, Matrix.add_apply,
      ParitySource.pair_entry, basisState, Density.pure, Matrix.vecMulVec,
      successZero, successOne, failure, Qubit]

/-- Retain the literal Adata/Bdata factors, tracing BOTH actual flags. -/
def abData : Density AB := source.marginalRight

/-- Literal permutation (Adata,Bdata,flagA,flagB) ->
((Bdata,flagB),(Adata,flagA)); no Schmidt-coordinate change. -/
def bChart : Ports ≃ ((Qubit × Qubit) × (Qubit × Qubit)) where
  toFun p := ((p.1.2,p.2.2),(p.1.1,p.2.1))
  invFun p := ((p.2.1,p.1.1),(p.2.2,p.1.2))
  left_inv _ := rfl
  right_inv _ := rfl

def bBlock : Density (Qubit × Qubit) :=
  (source.reindex bChart).marginalRight

def bData : Density Qubit := bBlock.marginalRight
def bFlag : Density Qubit :=
  (bBlock.reindex (Equiv.prodComm Qubit Qubit)).marginalRight

def bWeight (data flag : Qubit) : ℝ :=
  if data=0 ∧ flag=0 then 8/9 else
  if data=1 ∧ flag=0 then 8/81 else
  if data=1 ∧ flag=1 then 1/81 else 0

theorem b_block_entry (a b c d : Qubit) :
    bBlock.matrix (a,b) (c,d) =
      if a=c ∧ b=d then (bWeight a b : ℂ) else 0 := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [bBlock, Density.marginalRight, partialTraceRight,
      Density.reindex, Matrix.submatrix_apply, bChart, source_entry,
      Fintype.sum_prod_type, Fin.sum_univ_succ, bWeight,
      successZero, successOne, failure, Qubit]

theorem b_probability_zero_success :
    (bBlock.matrix (0,0) (0,0)).re = 72/81 := by
  norm_num [b_block_entry, bWeight]

theorem b_probability_one_success :
    (bBlock.matrix (1,0) (1,0)).re = 8/81 := by
  norm_num [b_block_entry, bWeight]

theorem b_probability_failure :
    (bBlock.matrix (1,1) (1,1)).re = 1/81 := by
  norm_num [b_block_entry, bWeight]

theorem b_probability_zero_failure :
    (bBlock.matrix (0,1) (0,1)).re = 0 := by
  norm_num [b_block_entry, bWeight]

theorem b_data_entry (a b : Qubit) :
    bData.matrix a b =
      if a=b then (if a=0 then (8/9 : ℂ) else 1/9) else 0 := by
  fin_cases a <;> fin_cases b <;>
    norm_num [bData, Density.marginalRight, partialTraceRight,
      Fin.sum_univ_succ, b_block_entry, bWeight, Qubit]

theorem b_flag_entry (a b : Qubit) :
    bFlag.matrix a b =
      if a=b then (if a=0 then (80/81 : ℂ) else 1/81) else 0 := by
  fin_cases a <;> fin_cases b <;>
    norm_num [bFlag, Density.marginalRight, partialTraceRight,
      Density.reindex, Matrix.submatrix_apply,
      Fin.sum_univ_succ, b_block_entry, bWeight, Qubit]

theorem b_block_purity : purity bBlock = 5249/6561 := by
  norm_num [purity, Matrix.trace, Matrix.mul_apply,
    Fintype.sum_prod_type, Fin.sum_univ_succ, b_block_entry, bWeight, Qubit]

theorem b_data_purity : purity bData = 65/81 := by
  norm_num [purity, Matrix.trace, Matrix.mul_apply,
    Fin.sum_univ_succ, b_data_entry, Qubit]

theorem b_flag_purity : purity bFlag = 6401/6561 := by
  norm_num [purity, Matrix.trace, Matrix.mul_apply,
    Fin.sum_univ_succ, b_flag_entry, Qubit]

theorem ab_data_entry (a b c d : Qubit) :
    abData.matrix (a,b) (c,d) =
      (if (a,b)=(0,0) ∧ (c,d)=(0,0) then (8/9 : ℂ) else 0) +
      (if (a,b)=(0,0) ∧ (c,d)=(1,1) then (8/27 : ℂ) else 0) +
      (if (a,b)=(1,1) ∧ (c,d)=(0,0) then (8/27 : ℂ) else 0) +
      (if (a,b)=(1,1) ∧ (c,d)=(1,1) then (8/81 : ℂ) else 0) +
      (if (a,b)=(0,1) ∧ (c,d)=(0,1) then (1/81 : ℂ) else 0) := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [abData, Density.marginalRight, partialTraceRight,
      Fintype.sum_prod_type, Fin.sum_univ_succ, source_entry,
      successZero, successOne, failure, Qubit]

/-- Unconditional AB Bell mass: failure is kept and contributes zero. -/
theorem ab_bell_overlap : bellOverlap abData = 64/81 := by
  norm_num [bellOverlap, Matrix.trace, Matrix.mul_apply,
    Fintype.sum_prod_type, Fin.sum_univ_succ,
    ab_data_entry, bell_density_entry, Qubit]

/-- Named source wires, separate from every private EPR implementation bank. -/
inductive Wire | Adata | Bdata | flagA | flagB
  deriving DecidableEq, Fintype

def wireChart : Basis Wire ≃ Ports where
  toFun b := ((b .Adata,b .Bdata),(b .flagA,b .flagB))
  invFun p
    | .Adata => p.1.1
    | .Bdata => p.1.2
    | .flagA => p.2.1
    | .flagB => p.2.2
  left_inv b := by funext w; cases w <;> rfl
  right_inv _ := rfl

def wireSource : Density (Basis Wire) := source.reindex wireChart.symm
def namedBChart : Basis Wire ≃ ((Qubit × Qubit) × (Qubit × Qubit)) :=
  wireChart.trans bChart

theorem named_B_coordinates (b : Basis Wire) :
    namedBChart b=((b .Bdata,b .flagB),(b .Adata,b .flagA)) := rfl

def namedABSelector := traceFamily wireChart
def namedBSelector := traceFamily namedBChart

theorem named_AB_return : namedABSelector.apply wireSource = abData := by
  apply density_ext
  change krausMap (traceFamily wireChart).op wireSource.matrix = _
  rw [traceFamily_map]
  change ((wireSource.reindex wireChart).marginalRight).matrix = _
  rw [wireSource, density_reindex_trans]
  simp only [Equiv.symm_trans_self]
  rfl

theorem named_B_return : namedBSelector.apply wireSource = bBlock := by
  apply density_ext
  change krausMap (traceFamily namedBChart).op wireSource.matrix = _
  rw [traceFamily_map]
  change ((wireSource.reindex namedBChart).marginalRight).matrix = _
  rw [wireSource, density_reindex_trans]
  have he : wireChart.symm.trans namedBChart = bChart := by
    rfl
  rw [he]
  rfl

theorem named_AB_bell_overlap :
    bellOverlap (namedABSelector.apply wireSource) = 64/81 := by
  rw [named_AB_return, ab_bell_overlap]

theorem named_B_purity :
    purity (namedBSelector.apply wireSource) = 5249/6561 := by
  rw [named_B_return, b_block_purity]

/-- Appending the ORIGINAL one-qubit Choi diary marginal, with its Ref
traced only for this radiation-purity functional. -/
def lateB : Density ((Qubit × Qubit) × Qubit) :=
  bBlock.tensor (bellDensity Qubit).marginalRight

private theorem mixed_square_trace :
    Matrix.trace ((maximallyMixed Qubit).matrix *
      (maximallyMixed Qubit).matrix) = (1/2 : ℂ) := by
  norm_num [maximallyMixed, Matrix.trace, Matrix.mul_apply,
    Matrix.diagonal_apply, Fin.sum_univ_succ, Qubit]

theorem late_B_purity : purity lateB = 5249/13122 := by
  unfold lateB
  rw [bellDensity_marginal]
  change (Matrix.trace ((bBlock.matrix ⊗ₖ (maximallyMixed Qubit).matrix) *
    (bBlock.matrix ⊗ₖ (maximallyMixed Qubit).matrix))).re = _
  rw [← Matrix.mul_kronecker_mul, Matrix.trace_kronecker, mixed_square_trace]
  have h := b_block_purity
  change (Matrix.trace (bBlock.matrix*bBlock.matrix)).re = _ at h
  norm_num [Complex.mul_re, h]

theorem all_B_subprefix_purity :
    4/5 < purity bBlock ∧ 4/5 < purity bData ∧ 4/5 < purity bFlag := by
  rw [b_block_purity, b_data_purity, b_flag_purity]
  norm_num

/-- The written current-source error33/250 is a consumer input; the
comparison purities here are computed from the actual density above. -/
theorem current_margin_arithmetic :
    (2:ℝ)/3 < purity bBlock-33/250 ∧
      purity bBlock+33/250 < 15/16 := by
  rw [b_block_purity]
  norm_num

theorem late_B_below_half : purity lateB < 1/2 := by
  rw [late_B_purity]
  norm_num

#print axioms success
#print axioms source
#print axioms successZero
#print axioms successOne
#print axioms failure
#print axioms source_entry
#print axioms abData
#print axioms bChart
#print axioms bBlock
#print axioms bData
#print axioms bFlag
#print axioms bWeight
#print axioms b_block_entry
#print axioms b_probability_zero_success
#print axioms b_probability_one_success
#print axioms b_probability_failure
#print axioms b_probability_zero_failure
#print axioms b_data_entry
#print axioms b_flag_entry
#print axioms b_block_purity
#print axioms b_data_purity
#print axioms b_flag_purity
#print axioms ab_data_entry
#print axioms ab_bell_overlap
#print axioms wireChart
#print axioms wireSource
#print axioms namedBChart
#print axioms named_B_coordinates
#print axioms namedABSelector
#print axioms namedBSelector
#print axioms named_AB_return
#print axioms named_B_return
#print axioms named_AB_bell_overlap
#print axioms named_B_purity
#print axioms lateB
#print axioms late_B_purity
#print axioms all_B_subprefix_purity
#print axioms current_margin_arithmetic
#print axioms late_B_below_half

end SixBirdsBH.Closure.Smoothness.FilteredPortSource
