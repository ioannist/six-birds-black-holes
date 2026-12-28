import SixBirdsBH.Decoding.MultiAncilla.Sequence

/-! Derived global operator applications of the actual lifted pair word.
Every other fresh control remains a spectator, including already extracted
outputs. All maps below are literal named-wire embeddings. -/
noncomputable section
open scoped BigOperators Matrix Kronecker
namespace SixBirdsBH.Decoding.MultiAncilla
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Decoding
open SixBirdsBH.Decoding.ControlledPauli

variable {W D : Type*} [Fintype W] [DecidableEq W] [Fintype D] [DecidableEq D]

def restrictPair (d : D) (a : Basis (W ⊕ D)) : Basis (W ⊕ Unit) :=
  Sum.elim (fun w => a (.inl w)) (fun _ => a (.inr d))

def restrictOther (d : D) (a : Basis (W ⊕ D)) : Basis (OtherControls d) :=
  fun e => a (.inr e.val)

theorem pairOperator_entry (d : D)
    (M : CMatrix (Basis (W ⊕ Unit)) (Basis (W ⊕ Unit))) (a b : Basis (W ⊕ D)) :
    pairOperator d M a b = M (restrictPair d a) (restrictPair d b) *
      (if restrictOther d a = restrictOther d b then 1 else 0) := by
  have he (v : Basis (W ⊕ D)) :
      sumBasisEquiv (W ⊕ Unit) (OtherControls d)
        ((wireBasisEquiv (pairChart (W:=W) d).symm).symm v) =
      (restrictPair d v, restrictOther d v) := by
    apply Prod.ext
    · funext q
      cases q with
      | inl w => rfl
      | inr u => cases u; rfl
    · funext e
      rfl
  change (M ⊗ₖ (1 : CMatrix (Basis (OtherControls d)) _))
      (sumBasisEquiv (W ⊕ Unit) (OtherControls d)
        ((wireBasisEquiv (pairChart (W:=W) d).symm).symm a))
      (sumBasisEquiv (W ⊕ Unit) (OtherControls d)
        ((wireBasisEquiv (pairChart (W:=W) d).symm).symm b)) = _
  rw [he a, he b, Matrix.kronecker_apply, Matrix.one_apply]

def localRadiation (M : CMatrix (Basis W) (Basis W)) :
    CMatrix (Basis (W ⊕ Unit)) (Basis (W ⊕ Unit)) :=
  tensorOnSum M (1 : CMatrix (Basis Unit) (Basis Unit))

def globalRadiation (M : CMatrix (Basis W) (Basis W)) :
    CMatrix (Basis (W ⊕ D)) (Basis (W ⊕ D)) :=
  tensorOnSum M (1 : CMatrix (Basis D) (Basis D))

theorem localRadiation_chart (M : CMatrix (Basis W) (Basis W)) :
    relocate controlChart (localRadiation M) = radiationOp M := by
  ext ⟨a,u⟩ ⟨b,v⟩
  have hu : ((fun _ : Unit => a) = fun _ : Unit => b) ↔ a = b := by
    constructor
    · intro h; exact congrFun h ()
    · intro h; subst b; rfl
  change M u v * (if (fun _ : Unit => a) = (fun _ : Unit => b) then 1 else 0) =
    (if a = b then 1 else 0) * M u v
  simp only [hu]
  exact mul_comm _ _

theorem pairOperator_radiation (d : D) (M : CMatrix (Basis W) (Basis W)) :
    pairOperator d (localRadiation M) = globalRadiation (D:=D) M := by
  ext a b
  rw [pairOperator_entry]
  have hu : ((fun _ : Unit => a (.inr d)) = fun _ : Unit => b (.inr d)) ↔
      a (.inr d) = b (.inr d) := by
    constructor
    · intro h; exact congrFun h ()
    · intro h; rw [h]
  have hd : ((fun e : D => a (.inr e)) = fun e => b (.inr e)) ↔
      a (.inr d) = b (.inr d) ∧ restrictOther d a = restrictOther d b := by
    constructor
    · intro h
      exact ⟨congrFun h d, funext (fun e => congrFun h e.val)⟩
    · rintro ⟨h, ho⟩
      funext e
      by_cases he : e = d
      · subst e; exact h
      · exact congrFun ho ⟨e, he⟩
  change (M (fun w => a (.inl w)) (fun w => b (.inl w)) *
      (if (fun _ : Unit => a (.inr d)) = (fun _ : Unit => b (.inr d)) then 1 else 0)) *
      (if restrictOther d a = restrictOther d b then 1 else 0) =
    M (fun w => a (.inl w)) (fun w => b (.inl w)) *
      (if (fun e : D => a (.inr e)) = (fun e => b (.inr e)) then 1 else 0)
  simp only [hu, hd]
  by_cases hb : a (.inr d) = b (.inr d) <;>
    by_cases ho : restrictOther d a = restrictOther d b <;> simp [hb, ho]

def axisGate (zAxis : Bool) : SingleClifford := if zAxis then .z else .x
def axisMatrix (zAxis : Bool) : CMatrix Qubit Qubit := if zAxis then zMatrix else xMatrix

def localAxis (zAxis : Bool) : CMatrix (Basis (W ⊕ Unit)) (Basis (W ⊕ Unit)) :=
  (CliffordGate.single (axisGate zAxis) controlWire).matrix

def globalAxis (zAxis : Bool) (d : D) : CMatrix (Basis (W ⊕ D)) (Basis (W ⊕ D)) :=
  (CliffordGate.single (axisGate zAxis) (.inr d)).matrix

theorem localAxis_chart (b : Bool) :
    relocate (controlChart (W:=W)) (localAxis b) = controlOp (axisMatrix b) := by
  cases b
  · simpa [localAxis, axisGate, axisMatrix, controlOp, SingleClifford.matrix] using
      single_control_matrix (W:=W) SingleClifford.x
  · simpa [localAxis, axisGate, axisMatrix, controlOp, SingleClifford.matrix] using
      single_control_matrix (W:=W) SingleClifford.z

theorem pairOperator_axis (b : Bool) (d : D) :
    pairOperator (W:=W) d (localAxis b) = globalAxis b d := by
  have hw : liftPairWord (W:=W) d [CliffordGate.single (axisGate b) (controlWire (W:=W))] =
      [CliffordGate.single (axisGate b) (.inr d)] := by
    simp [liftPairWord, CliffordGate.map, pairChart, splitControl, controlWire]
  have h := liftPairWord_matrix (W:=W) d [CliffordGate.single (axisGate b) controlWire]
  rw [hw] at h
  simpa only [cliffordCircuitMatrix, Matrix.one_mul, localAxis, globalAxis] using h.symm

def complementOperator (d : D)
    (N : CMatrix (Basis (OtherControls d)) (Basis (OtherControls d))) :
    CMatrix (Basis (W ⊕ D)) (Basis (W ⊕ D)) :=
  relocate (wireBasisEquiv (pairChart (W:=W) d).symm)
    (tensorOnSum (1 : CMatrix (Basis (W ⊕ Unit)) _) N)

theorem pairOperator_complement_commute (d : D)
    (M : CMatrix (Basis (W ⊕ Unit)) (Basis (W ⊕ Unit)))
    (N : CMatrix (Basis (OtherControls d)) (Basis (OtherControls d))) :
    pairOperator d M * complementOperator d N = complementOperator d N * pairOperator d M := by
  unfold pairOperator complementOperator
  rw [← relocate_mul, ← relocate_mul, ← tensorOnSum_mul, ← tensorOnSum_mul]
  simp

theorem globalAxis_complement (b : Bool) (d e : D) (hed : e ≠ d) :
    globalAxis (W:=W) b e = complementOperator d
      (CliffordGate.single (axisGate b) (⟨e, hed⟩ : OtherControls d)).matrix := by
  let word := [CliffordGate.single (axisGate b) (⟨e, hed⟩ : OtherControls d)]
  have hw : (word.map (CliffordGate.map
      (Function.Embedding.inr : OtherControls d ↪ ((W ⊕ Unit) ⊕ OtherControls d)))).map
        (CliffordGate.map (pairChart (W:=W) d).symm.toEmbedding) =
      [CliffordGate.single (axisGate b) (.inr e)] := by
    simp [word, CliffordGate.map, pairChart, splitControl]
  have h := cliffordWord_map_equiv (pairChart (W:=W) d).symm
    (word.map (CliffordGate.map
      (Function.Embedding.inr : OtherControls d ↪ ((W ⊕ Unit) ⊕ OtherControls d))))
  rw [hw, cliffordWord_map_inr] at h
  simpa only [word, cliffordCircuitMatrix, Matrix.one_mul, globalAxis, complementOperator] using h

def pairUnitary (P Q : D → Pauli W) (d : D) :
    CMatrix (Basis (W ⊕ D)) (Basis (W ⊕ D)) :=
  cliffordCircuitMatrix (liftPairWord d (encodedSwapWord (P d) (Q d)))

theorem localSwap_P (p q : Pauli W) (hp : p.matrixᴴ = p.matrix)
    (hpq : p.matrix * q.matrix = -(q.matrix * p.matrix)) :
    cliffordCircuitMatrix (encodedSwapWord p q) * localRadiation p.matrix =
      localAxis false * cliffordCircuitMatrix (encodedSwapWord p q) := by
  have hqp : q.matrix * p.matrix = -(p.matrix * q.matrix) := by rw [hpq]; simp
  apply relocate_injective (controlChart (W:=W))
  simp only [relocate_mul, encodedSwapWord_matrix, localRadiation_chart,
    localAxis_chart, axisMatrix, Bool.false_eq_true, ↓reduceIte]
  exact swapMatrix_P _ _ (hermitian_pauli_square p hp) hqp

theorem localSwap_Q (p q : Pauli W) (hq : q.matrixᴴ = q.matrix)
    (hpq : p.matrix * q.matrix = -(q.matrix * p.matrix)) :
    cliffordCircuitMatrix (encodedSwapWord p q) * localRadiation q.matrix =
      localAxis true * cliffordCircuitMatrix (encodedSwapWord p q) := by
  apply relocate_injective (controlChart (W:=W))
  simp only [relocate_mul, encodedSwapWord_matrix, localRadiation_chart,
    localAxis_chart, axisMatrix, ↓reduceIte]
  exact swapMatrix_Q _ _ (hermitian_pauli_square q hq) hpq

theorem localSwap_commute (p q : Pauli W) (R : CMatrix (Basis W) (Basis W))
    (hp : p.matrix * R = R * p.matrix) (hq : q.matrix * R = R * q.matrix) :
    cliffordCircuitMatrix (encodedSwapWord p q) * localRadiation R =
      localRadiation R * cliffordCircuitMatrix (encodedSwapWord p q) := by
  apply relocate_injective (controlChart (W:=W))
  simp only [relocate_mul, encodedSwapWord_matrix, localRadiation_chart]
  exact swapMatrix_commutes _ _ _ hp hq

theorem pairUnitary_P (P Q : D → Pauli W) (d : D)
    (hp : (P d).matrixᴴ = (P d).matrix)
    (hpq : (P d).matrix * (Q d).matrix = -((Q d).matrix * (P d).matrix)) :
    pairUnitary P Q d * globalRadiation (D:=D) (P d).matrix =
      globalAxis false d * pairUnitary P Q d := by
  have h := congrArg (pairOperator (W:=W) d) (localSwap_P (P d) (Q d) hp hpq)
  rw [pairOperator_mul, pairOperator_mul, pairOperator_radiation, pairOperator_axis] at h
  simpa only [pairUnitary, liftPairWord_matrix] using h

theorem pairUnitary_Q (P Q : D → Pauli W) (d : D)
    (hq : (Q d).matrixᴴ = (Q d).matrix)
    (hpq : (P d).matrix * (Q d).matrix = -((Q d).matrix * (P d).matrix)) :
    pairUnitary P Q d * globalRadiation (D:=D) (Q d).matrix =
      globalAxis true d * pairUnitary P Q d := by
  have h := congrArg (pairOperator (W:=W) d) (localSwap_Q (P d) (Q d) hq hpq)
  rw [pairOperator_mul, pairOperator_mul, pairOperator_radiation, pairOperator_axis] at h
  simpa only [pairUnitary, liftPairWord_matrix] using h

theorem pairUnitary_commute_radiation (P Q : D → Pauli W) (d : D)
    (R : CMatrix (Basis W) (Basis W))
    (hp : (P d).matrix * R = R * (P d).matrix)
    (hq : (Q d).matrix * R = R * (Q d).matrix) :
    pairUnitary P Q d * globalRadiation (D:=D) R =
      globalRadiation (D:=D) R * pairUnitary P Q d := by
  have h := congrArg (pairOperator (W:=W) d) (localSwap_commute (P d) (Q d) R hp hq)
  rw [pairOperator_mul, pairOperator_mul, pairOperator_radiation] at h
  simpa only [pairUnitary, liftPairWord_matrix] using h

theorem pairUnitary_commute_other_axis (P Q : D → Pauli W) (b : Bool)
    (d e : D) (hde : d ≠ e) :
    pairUnitary P Q d * globalAxis b e = globalAxis b e * pairUnitary P Q d := by
  rw [globalAxis_complement b d e (Ne.symm hde), pairUnitary, liftPairWord_matrix]
  exact pairOperator_complement_commute _ _ _

end SixBirdsBH.Decoding.MultiAncilla

#print axioms SixBirdsBH.Decoding.MultiAncilla.pairOperator_radiation
#print axioms SixBirdsBH.Decoding.MultiAncilla.pairOperator_axis
#print axioms SixBirdsBH.Decoding.MultiAncilla.pairUnitary_P
#print axioms SixBirdsBH.Decoding.MultiAncilla.pairUnitary_Q
#print axioms SixBirdsBH.Decoding.MultiAncilla.pairUnitary_commute_radiation
#print axioms SixBirdsBH.Decoding.MultiAncilla.pairUnitary_commute_other_axis
