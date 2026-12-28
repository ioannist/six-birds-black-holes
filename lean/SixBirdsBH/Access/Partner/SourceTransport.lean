import SixBirdsBH.Access.Partner.Source
import SixBirdsBH.Evaporation.SignedTableau

/-! STAGED, NOT KERNEL-CHECKED. Eight input diagonal Paulis and their actual
four-gate signed transport. The formation wire contributes identity because
it is the genuine uniform formation marginal, not a chosen pure catalog bit. -/
noncomputable section
set_option maxHeartbeats 4000000
open scoped BigOperators Matrix Kronecker ComplexOrder
namespace SixBirdsBH.Exploration.PartnerHistory
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Access

def inputBit (m : Fin 8) (i : Fin 3) : Bool := decide (m.val/2^i.val%2=1)
def inputZ (m : Fin 8) : NativeWires → Bool :=
  Sum.elim (fun _ => inputBit m 0)
    (Sum.elim (fun _ => false) (fun b => if b then inputBit m 2 else inputBit m 1))
def inputPauli (m : Fin 8) : Pauli NativeWires := ⟨0,fun _ => false,inputZ m⟩
def sourceWeight (d : Bool) (m : Fin 8) : ℂ := if d && inputBit m 0 then -1 else 1

/-- Closed form proposed ONLY after the actual updateBits transport below.
Generators: X_B Z_C; Z_B X_C X_D; Z_C Z_D. -/
def outputPauli (m : Fin 8) : Pauli NativeWires where
  phaseIndex := if inputBit m 0 && inputBit m 1 then 2 else 0
  x := Sum.elim (fun _ => inputBit m 0)
    (Sum.elim (fun _ => false) (fun _ => inputBit m 1))
  z := Sum.elim (fun _ => inputBit m 1)
    (Sum.elim (fun _ => false)
      (fun b => if b then inputBit m 2 else Bool.xor (inputBit m 0) (inputBit m 2)))

def bitsAfter : List (CliffordGate NativeWires) → Pauli NativeWires → Pauli NativeWires
  | [],p => p
  | g::gs,p => bitsAfter gs (g.updateBits p)

theorem actual_pauli_after_bits (w : List (CliffordGate NativeWires)) (p : Pauli NativeWires) :
    pauliAfter w p=bitsAfter w p := by
  induction w generalizing p with
  | nil => rfl
  | cons g gs ih =>
    simp only [pauliAfter,bitsAfter,CliffordGate.updatePauli_eq_updateBits,ih]

/-- Kernel computation is on the ACTUAL gate word, including its signs.
No output stabilizer/source expansion is a hypothesis. -/
theorem actual_signed_transport (m : Fin 8) :
    pauliAfter sourceWord (inputPauli m)=outputPauli m := by
  rw [actual_pauli_after_bits]
  apply Pauli.ext_labels
  · fin_cases m <;> decide
  · intro w
    rcases w with u | (u | b)
    · cases u;fin_cases m <;> decide
    · cases u;fin_cases m <;> decide
    · cases b <;> fin_cases m <;> decide
  · intro w
    rcases w with u | (u | b)
    · cases u;fin_cases m <;> decide
    · cases u;fin_cases m <;> decide
    · cases b <;> fin_cases m <;> decide

/-- The true formation average in the physical AB/CD chart. Its A factor is
identity/2, rather than an assumed pure formation row. General entries suffice. -/
theorem original_initial_tensor (d : Bool) :
    relocate physicalChart
      (classicalFormationAverage (F:=Unit) (Z:=Bool) (fun _ : Unit=>d)).matrix=
      (1/2 : ℂ) • (((1 : CMatrix Qubit Qubit) ⊗ₖ
        (basisState (if d then (1 : Qubit) else 0)).matrix) ⊗ₖ
        ((basisState (0 : Qubit)).matrix ⊗ₖ (basisState (0 : Qubit)).matrix)) := by
  ext ⟨⟨a,b⟩,⟨c,e⟩⟩ ⟨⟨f,g⟩,⟨h,i⟩⟩
  norm_num [classicalFormationAverage,formationAverage,classicalFormationRetainedEquiv,
    physicalSeedEquiv,sumBasisEquiv,physicalChart,relocate,Density.reindex,Density.tensor,
    maximallyMixed,Matrix.diagonal_apply,Matrix.kronecker_apply,Matrix.one_apply,
    Matrix.smul_apply,basisState,Density.pure,Matrix.vecMulVec,flagWord,zeroWord,
    funext_iff,Bool.forall_bool,Prod.mk.injEq]
  all_goals split_ifs <;> simp_all

theorem qubit_basis_pauli_expansion (d : Bool) :
    (basisState (if d then (1 : Qubit) else 0)).matrix=
      (1/2 : ℂ) • ((1 : CMatrix Qubit Qubit)+(if d then (-1 : ℂ) else 1) • zMatrix) := by
  ext a b
  cases d <;> fin_cases a <;> fin_cases b <;>
    norm_num [basisState,Density.pure,Matrix.vecMulVec,Matrix.smul_apply,
      Matrix.add_apply,Matrix.one_apply,zMatrix]

theorem input_pauli_factor (m : Fin 8) :
    relocate physicalChart (inputPauli m).matrix=
      (((1 : CMatrix Qubit Qubit) ⊗ₖ qubitPauli false (inputBit m 0)) ⊗ₖ
        (qubitPauli false (inputBit m 1) ⊗ₖ qubitPauli false (inputBit m 2))) := by
  ext ⟨⟨a,b⟩,⟨c,e⟩⟩ ⟨⟨f,g⟩,⟨h,i⟩⟩
  simp [relocate,Matrix.submatrix_apply,physicalChart,Pauli.matrix,inputPauli,inputZ,FiniteTensor.matrix_apply,
    Fintype.prod_sum_type,Fintype.prod_unique,Fintype.prod_bool,phase,
    Matrix.smul_apply,Matrix.kronecker_apply,qubitPauli,Bool.false_eq_true,
    ↓reduceIte,Matrix.one_mul,pow_zero,one_smul]
  try simp only [mul_assoc]
  change ((if inputBit m 0 then zMatrix else 1) b g)*
      ((1 : CMatrix Qubit Qubit) a f*
        ((if inputBit m 2 then zMatrix else 1) e i*(if inputBit m 1 then zMatrix else 1) c h))=
    (1 : CMatrix Qubit Qubit) a f*((if inputBit m 0 then zMatrix else 1) b g*
      ((if inputBit m 1 then zMatrix else 1) c h*(if inputBit m 2 then zMatrix else 1) e i))
  ring

/-- The initial eight-term expansion is derived by factoring three actual
qubit projectors, avoiding a 512-goal dense-entry enumeration. -/
theorem original_initial_pauli_expansion (d : Bool) :
    (classicalFormationAverage (F:=Unit) (Z:=Bool) (fun _ : Unit => d)).matrix=
      (1/16 : ℂ) • ∑ m : Fin 8,sourceWeight d m • (inputPauli m).matrix := by
  apply relocate_injective physicalChart
  rw [original_initial_tensor,relocate_smul,relocate_sum]
  simp only [relocate_smul,input_pauli_factor]
  simp only [qubit_basis_pauli_expansion d,
    show (basisState (0 : Qubit)).matrix=(1/2 : ℂ) • ((1 : CMatrix Qubit Qubit)+zMatrix) by
      simpa using qubit_basis_pauli_expansion false]
  ext ⟨⟨a,b⟩,⟨c,e⟩⟩ ⟨⟨f,g⟩,⟨h,i⟩⟩
  cases d <;> simp only [Matrix.smul_apply,Matrix.sum_apply,Matrix.kronecker_apply,Matrix.add_apply]
  all_goals norm_num [Fin.sum_univ_succ,sourceWeight,inputBit,qubitPauli,Matrix.one_mul,
    Matrix.smul_apply,Matrix.kronecker_apply,Matrix.neg_apply]
  all_goals ring

/-- The complete complex original physical source follows by actual conjugation
of the just-derived input expansion. It is not installed from the toy JSON. -/
theorem original_source_pauli_expansion (d : Bool) :
    (preparedPhysical d).matrix=relocate physicalChart
      ((1/16 : ℂ) • ∑ m : Fin 8,sourceWeight d m • (outputPauli m).matrix) := by
  change relocate physicalChart
    (cliffordCircuitMatrix sourceWord*
      (classicalFormationAverage (F:=Unit) (Z:=Bool) (fun _ : Unit => d)).matrix*
      (cliffordCircuitMatrix sourceWord)ᴴ)=_
  rw [original_initial_pauli_expansion]
  congr 1
  simp only [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_sum,Matrix.sum_mul,
    pauliAfter_matrix,actual_signed_transport]

#print axioms actual_signed_transport
#print axioms original_initial_pauli_expansion
#print axioms original_source_pauli_expansion

/- The next finite sandwich computations should distribute this eight-term
expansion before multiplying, rather than expand a16×16 four-gate product:
- baseEffect*(outputPauli m)*baseEffect vanishes unless m=0 or4;
- the m=4 sandwich is (-1)^(z.1+z.2) times baseEffect;
- the actual transported Z_C generator Z_B XX_R fixes this source, so the
  pulled-back target branch equals physical Z_B's branch on this source;
- the latter sandwich has half the same base block, giving /16.
These are remaining conclusions, not assumptions or structure fields. -/
end SixBirdsBH.Exploration.PartnerHistory
