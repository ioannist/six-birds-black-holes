import SixBirdsBH.Prediction.QuantumPrefixSplit.Blocks
import SixBirdsBH.Prediction.QuantumPrefixSplit.Source

/-! UNCOMPILED P137 actual GHZ branch construction and source coordinates.
Every density below is constructed; no marginal/entropy property is a field.
-/
noncomputable section
set_option maxHeartbeats 2000000
open scoped BigOperators Matrix Kronecker ComplexOrder
namespace SixBirdsBH.Prediction.QuantumPrefixSplit
open SixBirdsQGGR SixBirdsBH.Evaporation
open SixBirdsBH.Evaporation.CanonicalPreparation

abbrev FourSource := (Qubit × Qubit) × (Qubit × Qubit)

/-- ((physical0,Ref3),(physical1,physical2)); evaluation explicitly fixes roles. -/
def holeActionChart : Basis (Fin 4) ≃ FourSource where
  toFun a := ((a 0,a 3),(a 1,a 2))
  invFun a := ![a.1.1,a.2.1,a.2.2,a.1.2]
  left_inv a := by funext q; fin_cases q <;> rfl
  right_inv a := by rcases a with ⟨⟨r,f⟩,⟨b,c⟩⟩; rfl

/-- ((radiation0,radiation1),(retained2,Ref3)), no Ref is observed. -/
def nextCutChart : FourSource ≃ ((Qubit × Qubit) × (Qubit × Qubit)) where
  toFun a := ((a.1.1,a.2.1),(a.2.2,a.1.2))
  invFun a := ((a.1.1,a.2.2),(a.1.2,a.2.1))
  left_inv _ := rfl
  right_inv _ := rfl

/-- Actual CX of original physical0 into original physical1 in this chart. -/
def copyR0 : FourSource ≃ FourSource where
  toFun a := (a.1,(a.2.1+a.1.1,a.2.2))
  invFun a := (a.1,(a.2.1+a.1.1,a.2.2))
  left_inv a := by
    rcases a with ⟨⟨r,f⟩,⟨b,c⟩⟩
    fin_cases r <;> fin_cases b <;> rfl
  right_inv a := by
    rcases a with ⟨⟨r,f⟩,⟨b,c⟩⟩
    fin_cases r <;> fin_cases b <;> rfl

def sourceBeforeCopy : Density FourSource :=
  (bellDensity Qubit).tensor (basisState ((0,0) : Qubit × Qubit))

def ghzSource : Density FourSource := sourceBeforeCopy.reindex copyR0

def branchMarginal (U : CMatrix (Qubit × Qubit) (Qubit × Qubit))
    (hU : IsEncoding U) (b : Qubit) : Density Qubit :=
  ((basisState ((b,0) : Qubit × Qubit)).encode U hU).marginalRight

def ghzAfter (U : CMatrix (Qubit × Qubit) (Qubit × Qubit)) (hU : IsEncoding U) :
    Density FourSource :=
  ghzSource.encode ((1 : CMatrix (Qubit × Qubit) _) ⊗ₖ U)
    (local_product_isometry 1 U (by simp [IsEncoding]) hU)

def ghzRadiation (U : CMatrix (Qubit × Qubit) (Qubit × Qubit)) (hU : IsEncoding U) :
    Density (Qubit × Qubit) := ((ghzAfter U hU).reindex nextCutChart).marginalRight

theorem bell_qubit_entry (r f s g : Qubit) :
    (bellDensity Qubit).matrix (r,f) (s,g) =
      if r=f ∧ s=g then (1/2 : ℂ) else 0 := by
  by_cases hr : r=f <;> by_cases hs : s=g <;>
    simp [bellDensity,Density.pure,Matrix.vecMulVec,bellKet,hr,hs,bellCoefficient_sq,Qubit]

theorem qubit_add_zero_iff (b r : Qubit) : b+r=0 ↔ b=r := by
  fin_cases b <;> fin_cases r <;> decide

theorem ghzSource_entry (r f s g b c d e : Qubit) :
    ghzSource.matrix ((r,f),(b,c)) ((s,g),(d,e)) =
      if r=f ∧ s=g ∧ b=r ∧ c=0 ∧ d=s ∧ e=0 then (1/2 : ℂ) else 0 := by
  simp only [ghzSource,sourceBeforeCopy,Density.reindex,Matrix.submatrix_apply,
    copyR0,Equiv.coe_fn_symm_mk,Density.tensor,Matrix.kronecker_apply,bell_qubit_entry,
    basisState,Density.pure,Matrix.vecMulVec,Pi.star_apply,Prod.mk.injEq,qubit_add_zero_iff]
  split_ifs <;> simp_all [qubit_add_zero_iff] <;> tauto

theorem branchMarginal_entry (U : CMatrix (Qubit × Qubit) (Qubit × Qubit))
    (hU : IsEncoding U) (r b d : Qubit) :
    (branchMarginal U hU r).matrix b d =
      ∑ c : Qubit,U (b,c) (r,0) * star (U (d,c) (r,0)) := by
  simp [branchMarginal,Density.marginalRight,partialTraceRight,Density.encode,
    basisState,Density.pure,Matrix.vecMulVec,Matrix.mul_apply,
    Matrix.conjTranspose_apply,Fintype.sum_prod_type,mul_ite,ite_mul]

theorem ghzAfter_entry (U : CMatrix (Qubit × Qubit) (Qubit × Qubit))
    (hU : IsEncoding U) (r f s g b c d e : Qubit) :
    (ghzAfter U hU).matrix ((r,f),(b,c)) ((s,g),(d,e)) =
      if r=f ∧ s=g then
        (1/2 : ℂ) * U (b,c) (r,0) * star (U (d,e) (s,0)) else 0 := by
  fin_cases r <;> fin_cases f <;> fin_cases s <;> fin_cases g <;>
    simp [ghzAfter,Density.encode,Matrix.mul_apply,Fintype.sum_prod_type,
      Matrix.kronecker_apply,Matrix.one_apply,Matrix.conjTranspose_apply,
      ghzSource_entry,mul_ite,ite_mul,mul_assoc] <;> ring

theorem ghzRadiation_blocks (U : CMatrix (Qubit × Qubit) (Qubit × Qubit))
    (hU : IsEncoding U) : ghzRadiation U hU = balancedBlocks (branchMarginal U hU) := by
  apply density_ext
  ext ⟨r,b⟩ ⟨s,d⟩
  simp only [ghzRadiation,Density.marginalRight,partialTraceRight,
    Density.reindex,Matrix.submatrix_apply,nextCutChart,Equiv.coe_fn_symm_mk,
    Fintype.sum_prod_type,ghzAfter_entry,balancedBlocks_entry,branchMarginal_entry]
  fin_cases r <;> fin_cases s <;>
    simp [Qubit,Fin.sum_univ_succ,Finset.mul_sum,mul_assoc] <;> ring

theorem ghzRadiation_purity_le_half (U : CMatrix (Qubit × Qubit) (Qubit × Qubit))
    (hU : IsEncoding U) : purity (ghzRadiation U hU) ≤ 1/2 := by
  rw [ghzRadiation_blocks]
  exact balancedBlocks_purity_le_half _

theorem ghzRadiation_entropy_pos (U : CMatrix (Qubit × Qubit) (Qubit × Qubit))
    (hU : IsEncoding U) : 0 < renyiTwoBits (ghzRadiation U hU) := by
  rw [ghzRadiation_blocks]
  exact balancedBlocks_entropy_pos _

#print axioms bell_qubit_entry
#print axioms ghzSource_entry
#print axioms branchMarginal_entry
#print axioms ghzAfter_entry
#print axioms ghzRadiation_blocks
#print axioms ghzRadiation_purity_le_half
#print axioms ghzRadiation_entropy_pos
end SixBirdsBH.Prediction.QuantumPrefixSplit
