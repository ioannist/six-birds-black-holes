import SixBirdsBH.Decoding.ControlledPauli.Core

/-! Paid-fresh-control encoded SWAP. Canonical relations are algebraic hypotheses
on the actual signed Pauli matrices; the controlled-word identities are derived
in the imported leaves. Other commuting logical frames remain unchanged. -/
noncomputable section
open scoped BigOperators Matrix Kronecker
namespace SixBirdsBH.Decoding.ControlledPauli
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Decoding
variable {I : Type*} [Fintype I] [DecidableEq I]

def radiationOp (P : CMatrix I I) : CMatrix (Qubit×I) (Qubit×I) :=
  (1 : CMatrix Qubit Qubit) ⊗ₖ P

def controlOp (P : CMatrix Qubit Qubit) : CMatrix (Qubit×I) (Qubit×I) :=
  P ⊗ₖ (1 : CMatrix I I)

theorem controlled_commutes_radiation (P R : CMatrix I I) (h : P*R=R*P) :
    controlledMatrix P * radiationOp R = radiationOp R * controlledMatrix P := by
  ext ⟨a,i⟩ ⟨b,j⟩
  fin_cases a <;> fin_cases b
  all_goals simp [controlledMatrix,radiationOp,Matrix.mul_apply,Fintype.sum_prod_type,
    Matrix.kronecker_apply,Matrix.one_apply]
  simpa only [Matrix.mul_apply] using congrFun (congrFun h i) j

theorem controlled_anticommutes_radiation (P R : CMatrix I I) (h : P*R=-(R*P)) :
    controlledMatrix P * radiationOp R =
      (zMatrix ⊗ₖ R) * controlledMatrix P := by
  ext ⟨a,i⟩ ⟨b,j⟩
  fin_cases a <;> fin_cases b
  all_goals simp [controlledMatrix,radiationOp,zMatrix,Matrix.mul_apply,Fintype.sum_prod_type,
    Matrix.kronecker_apply,Matrix.one_apply]
  simpa only [Matrix.mul_apply,Matrix.neg_apply,Finset.sum_neg_distrib] using congrFun (congrFun h i) j

theorem controlled_absorbs_x (P : CMatrix I I) (h : P*P=1) :
    controlledMatrix P * (xMatrix ⊗ₖ P) = controlOp xMatrix * controlledMatrix P := by
  ext ⟨a,i⟩ ⟨b,j⟩
  fin_cases a <;> fin_cases b
  all_goals simp [controlledMatrix,controlOp,xMatrix,Matrix.mul_apply,Fintype.sum_prod_type,
    Matrix.kronecker_apply,Matrix.one_apply]
  simpa only [Matrix.mul_apply,Matrix.one_apply] using congrFun (congrFun h i) j

theorem controlled_commutes_z (P : CMatrix I I) :
    controlledMatrix P * controlOp zMatrix=controlOp zMatrix * controlledMatrix P := by
  ext ⟨a,i⟩ ⟨b,j⟩
  fin_cases a <;> fin_cases b <;>
    simp [controlledMatrix,controlOp,zMatrix,Matrix.mul_apply,Fintype.sum_prod_type,
      Matrix.kronecker_apply,Matrix.one_apply]

def controlH : CMatrix (Qubit×I) (Qubit×I) :=
  controlOp (SingleClifford.matrix hadamardCoefficient .h)

theorem controlH_radiation (R : CMatrix I I) :
    controlH * radiationOp R=radiationOp R * controlH := by
  simp only [controlH,controlOp,radiationOp,←Matrix.mul_kronecker_mul,
    Matrix.mul_one,Matrix.one_mul]

theorem controlH_z (R : CMatrix I I) :
    controlH * (zMatrix ⊗ₖ R)=(xMatrix ⊗ₖ R)*controlH := by
  unfold controlH controlOp
  rw [←Matrix.mul_kronecker_mul,←Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]
  congr 1
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [SingleClifford.matrix,zMatrix,xMatrix,Matrix.mul_apply,Fin.sum_univ_succ]

theorem controlH_x :
    (controlH (I:=I)) * controlOp xMatrix=controlOp zMatrix * controlH := by
  unfold controlH controlOp
  rw [←Matrix.mul_kronecker_mul,←Matrix.mul_kronecker_mul]
  congr 1
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [SingleClifford.matrix,zMatrix,xMatrix,Matrix.mul_apply,Fin.sum_univ_succ]

def swapMatrix (P Q : CMatrix I I) :=
  controlledMatrix P * controlH * controlledMatrix Q * controlH * controlledMatrix P

theorem intertwine_mul {A B X Y Z : CMatrix I I}
    (hA : A*Y=Z*A) (hB : B*X=Y*B) : (A*B)*X=Z*(A*B) := by
  rw [Matrix.mul_assoc,hB,←Matrix.mul_assoc A,hA,Matrix.mul_assoc]

theorem swapMatrix_P (P Q : CMatrix I I) (hP : P*P=1) (hQP : Q*P=-(P*Q)) :
    swapMatrix P Q * radiationOp P=controlOp xMatrix * swapMatrix P Q := by
  have hp := controlled_commutes_radiation P P rfl
  have hq := controlled_anticommutes_radiation Q P hQP
  have ha := controlled_absorbs_x P hP
  have hh := controlH_radiation P
  have hz := controlH_z P
  have h := intertwine_mul ha (intertwine_mul hz (intertwine_mul hq (intertwine_mul hh hp)))
  simpa only [swapMatrix,Matrix.mul_assoc] using h

theorem swapMatrix_Q (P Q : CMatrix I I) (hQ : Q*Q=1) (hPQ : P*Q=-(Q*P)) :
    swapMatrix P Q * radiationOp Q=controlOp zMatrix * swapMatrix P Q := by
  have hp := controlled_anticommutes_radiation P Q hPQ
  have hq := controlled_absorbs_x Q hQ
  have hz := controlH_z Q
  have hx := controlH_x (I:=I)
  have hc := controlled_commutes_z P
  have h := intertwine_mul hc (intertwine_mul hx (intertwine_mul hq (intertwine_mul hz hp)))
  simpa only [swapMatrix,Matrix.mul_assoc] using h

theorem swapMatrix_commutes (P Q R : CMatrix I I) (hp : P*R=R*P) (hq : Q*R=R*Q) :
    swapMatrix P Q * radiationOp R=radiationOp R * swapMatrix P Q := by
  have h1 := controlled_commutes_radiation P R hp
  have h2 := controlH_radiation R
  have h3 := controlled_commutes_radiation Q R hq
  have h := intertwine_mul h1 (intertwine_mul h2 (intertwine_mul h3 (intertwine_mul h2 h1)))
  simpa only [swapMatrix,Matrix.mul_assoc] using h

variable {W : Type*} [Fintype W] [DecidableEq W]

def encodedSwapWord (p q : Pauli W) : List (CliffordGate (ControlWires W)) :=
  controlledWord p ++ [.single .h controlWire] ++ controlledWord q ++
    [.single .h controlWire] ++ controlledWord p

theorem encodedSwapWord_bound (p q : Pauli W) :
    (encodedSwapWord p q).length≤12*Fintype.card W+5 := by
  have hp := controlledWord_bound p
  have hq := controlledWord_bound q
  simp only [encodedSwapWord,List.length_append,List.length_singleton]
  omega

theorem encodedSwapWord_matrix (p q : Pauli W) :
    relocate controlChart (cliffordCircuitMatrix (encodedSwapWord p q))=
      swapMatrix p.matrix q.matrix := by
  simp only [encodedSwapWord,cliffordCircuit_append,relocate_mul,controlledWord_matrix,
    cliffordCircuitMatrix,Matrix.one_mul,single_control_matrix,swapMatrix,controlH,controlOp,
    Matrix.mul_assoc]

theorem encodedSwapWord_isometry (p q : Pauli W) :
    IsEncoding (swapMatrix p.matrix q.matrix) := by
  rw [←encodedSwapWord_matrix]
  exact relocate_isometry _ _ (cliffordCircuit_isClifford _).1

/-- Derived square identities for the actual signed Hermitian Pauli frame. -/
theorem hermitian_pauli_square (p : Pauli W) (hp : p.matrixᴴ=p.matrix) :
    p.matrix*p.matrix=1 := by
  have hh := p.isometry
  change p.matrixᴴ*p.matrix=1 at hh
  simpa only [hp] using hh

/-- Actual native-word conjugations, not a supplied encoded-SWAP semantic field. -/
theorem encodedSwapWord_conjugates (p q : Pauli W)
    (hp : p.matrixᴴ=p.matrix) (hq : q.matrixᴴ=q.matrix)
    (hpq : p.matrix*q.matrix=-(q.matrix*p.matrix)) :
    swapMatrix p.matrix q.matrix * radiationOp p.matrix * (swapMatrix p.matrix q.matrix)ᴴ=
      controlOp xMatrix ∧
    swapMatrix p.matrix q.matrix * radiationOp q.matrix * (swapMatrix p.matrix q.matrix)ᴴ=
      controlOp zMatrix := by
  have hqp : q.matrix*p.matrix=-(p.matrix*q.matrix) := by rw [hpq]; simp
  have hu : swapMatrix p.matrix q.matrix * (swapMatrix p.matrix q.matrix)ᴴ=1 :=
    Matrix.mul_eq_one_comm.mp (encodedSwapWord_isometry p q)
  constructor
  · rw [swapMatrix_P _ _ (hermitian_pauli_square p hp) hqp,Matrix.mul_assoc,hu,Matrix.mul_one]
  · rw [swapMatrix_Q _ _ (hermitian_pauli_square q hq) hpq,Matrix.mul_assoc,hu,Matrix.mul_one]

theorem encodedSwapWord_preserves (p q : Pauli W) (R : CMatrix (Basis W) (Basis W))
    (hp : p.matrix*R=R*p.matrix) (hq : q.matrix*R=R*q.matrix) :
    swapMatrix p.matrix q.matrix * radiationOp R * (swapMatrix p.matrix q.matrix)ᴴ=
      radiationOp R := by
  have hu : swapMatrix p.matrix q.matrix * (swapMatrix p.matrix q.matrix)ᴴ=1 :=
    Matrix.mul_eq_one_comm.mp (encodedSwapWord_isometry p q)
  rw [swapMatrix_commutes _ _ _ hp hq,Matrix.mul_assoc,hu,Matrix.mul_one]

theorem one_paid_control_wire : Fintype.card (ControlWires W)=Fintype.card W+1 := by
  simp only [ControlWires,Fintype.card_sum,Fintype.card_unit]

def encodedSwapProgram (p q : Pauli W) : List (MultiInstruction (ControlWires W)) :=
  gateInstructions ((encodedSwapWord p q).map ofCliffordGate)

theorem encodedSwapProgram_bill (p q : Pauli W) :
    multiGateCount (encodedSwapProgram p q)≤12*Fintype.card W+5 ∧
    multiMeasurementRounds (encodedSwapProgram p q)=0 ∧
    multiTCount (encodedSwapProgram p q)=0 := by
  have ht : ((encodedSwapWord p q).map (fun g=>(ofCliffordGate g).tCost)).sum=0 := by
    simp only [ofCliffordGate_no_T,List.map_const',List.sum_replicate,smul_zero]
  simp only [encodedSwapProgram,gateInstructions_gateCount,List.length_map,
    gateInstructions_measurementRounds,gateInstructions_TCount,List.map_map,Function.comp_def]
  exact ⟨encodedSwapWord_bound p q,trivial,ht⟩

#print axioms swapMatrix_P
#print axioms swapMatrix_Q
#print axioms swapMatrix_commutes
#print axioms encodedSwapWord_matrix
#print axioms encodedSwapWord_bound
#print axioms encodedSwapWord_conjugates
#print axioms encodedSwapProgram_bill
#print axioms encodedSwapWord_preserves
end SixBirdsBH.Decoding.ControlledPauli
