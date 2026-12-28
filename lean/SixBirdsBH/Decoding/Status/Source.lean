import SixBirdsBH.Decoding.Status.Readout
import SixBirdsBH.Decoding.PlacedGates

noncomputable section
open scoped BigOperators Matrix Kronecker
namespace SixBirdsBH.Decoding.Status.Source
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Decoding

/-- Secondary two-qubit source: SWAP followed by H on A controlled by B.
A initially contains the diary; B initially contains zero. This is a
Clifford+T source extension, not a Clifford LegalSchedule. -/
def sourceMatrix : CMatrix (Qubit × Qubit) (Qubit × Qubit) :=
  fun a b => if a.2=b.1 then
    (if b.1=0 then (if a.1=b.2 then 1 else 0) else hUnitary a.1 b.2) else 0

theorem source_isometry : IsEncoding sourceMatrix := by
  have hn : (starRingEnd ℂ) hadamardCoefficient*hadamardCoefficient=(1/2:ℂ) :=
    hadamardCoefficient_norm
  have hs := hadamardCoefficient_star
  have hc : hadamardCoefficient*hadamardCoefficient=(1/2:ℂ) := by
    simpa only [hs] using hadamardCoefficient_norm
  ext ⟨i,j⟩ ⟨k,l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [IsEncoding,sourceMatrix,Matrix.mul_apply,Matrix.conjTranspose_apply,
      Fintype.sum_prod_type,Fin.sum_univ_succ,Qubit,hUnitary,OneGate.matrix,
      SingleClifford.matrix,hs,hc,Matrix.one_apply] <;> ring_nf <;> norm_num [pow_two,hc,hn]

def originalState (d : Bool) : Density (Qubit × Qubit) :=
  basisState (if d then 1 else 0,0)

def evolvedState (d : Bool) : Density (Qubit × Qubit) :=
  (originalState d).encode sourceMatrix source_isometry

def radiation (d : Bool) : Density Qubit := (evolvedState d).marginalRight

theorem original_diary_radiation (d : Bool) : radiation d=SixBirdsBH.Decoding.Status.Nonorthogonal.rows d := by
  apply density_ext
  ext i j
  change (∑ b,(evolvedState d).matrix (i,b) (j,b))=_
  unfold evolvedState originalState
  simp_rw [Examples.basis_encoded_matrix]
  cases d
  · fin_cases i <;> fin_cases j <;>
      norm_num [sourceMatrix,SixBirdsBH.Decoding.Status.Nonorthogonal.rows,basisState,Density.pure,
        Matrix.vecMulVec,Fin.sum_univ_succ,Qubit]
  · rw [SixBirdsBH.Decoding.Status.Nonorthogonal.plus_entry]
    fin_cases i <;> fin_cases j <;>
      simpa [sourceMatrix,Fin.sum_univ_succ,Qubit,hUnitary,OneGate.matrix,
        SingleClifford.matrix,mul_comm] using hadamardCoefficient_norm

theorem actual_descriptive_factor : DescriptiveRecovery radiation id := by
  intro a b he
  apply SixBirdsBH.Decoding.Status.Nonorthogonal.descriptive_factor
  simpa only [original_diary_radiation] using he

theorem actual_no_instrument {O Ω K : Type*} [Fintype O] [DecidableEq O]
    [Fintype Ω] [DecidableEq Ω] [Fintype K]
    (M : Instruments.Instrument Qubit O Ω K) (decode : Ω → Bool) :
    ¬ (((M.outcomeLaw (radiation false)).push decode).mass true=0 ∧
       ((M.outcomeLaw (radiation true)).push decode).mass true=1) := by
  simpa only [original_diary_radiation] using
    SixBirdsBH.Decoding.Status.Readout.nonorthogonal_no_instrument M decode

-- Exact primitive source word, chronological. The matrix equality to the
-- source chart above is an explicit remaining bridge until separately checked.
def swapWord : List (PlacedGate Bool) :=
  [.cx ⟨(false,true),by decide⟩,.cx ⟨(true,false),by decide⟩,
   .cx ⟨(false,true),by decide⟩]
def vWord (dag : Bool) : List (PlacedGate Bool) :=
  [.single .sdg false,.single .h false,
   .single (if dag then .tdg else .t) false,.single .h false,.single .s false]
def czWord : List (PlacedGate Bool) :=
  [.single .h false,.cx ⟨(true,false),by decide⟩,.single .h false]
def primitiveSourceWord := swapWord ++ vWord true ++ czWord ++ vWord false

theorem source_word_length : primitiveSourceWord.length=16 := rfl
theorem source_word_T_count : (primitiveSourceWord.map PlacedGate.tCost).sum=2 := rfl

#print axioms source_isometry
#print axioms original_diary_radiation
#print axioms actual_descriptive_factor
#print axioms actual_no_instrument
#print axioms source_word_length
#print axioms source_word_T_count
end SixBirdsBH.Decoding.Status.Source
