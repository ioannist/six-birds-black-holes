import SixBirdsBH.Evaporation.GeneratorRows

noncomputable section
open scoped Matrix Kronecker

namespace SixBirdsBH.Evaporation
open SixBirdsQGGR

theorem Pauli.ext_labels {W : Type*} {p q : Pauli W}
    (hr : p.phaseIndex=q.phaseIndex) (hx : ∀ w,p.x w=q.x w) (hz : ∀ w,p.z w=q.z w) : p=q := by
  have hx' := funext hx
  have hz' := funext hz
  cases p
  cases q
  cases hr
  cases hx'
  cases hz'
  rfl

def SingleClifford.updatePauli (g : SingleClifford) (p : Pauli Unit) : Pauli Unit :=
  let a := g.update (p.x ()) (p.z ())
  ⟨phaseAdd p.phaseIndex a.1,fun _ => a.2.1,fun _ => a.2.2⟩

theorem SingleClifford.updatePauli_matrix (g : SingleClifford) (p : Pauli Unit) :
    singleWireMatrix g hadamardCoefficient * p.matrix *
      (singleWireMatrix g hadamardCoefficient)ᴴ = (g.updatePauli p).matrix := by
  apply relocate_injective unitBasisEquiv
  rw [relocate_mul,relocate_mul,relocate_adjoint,unitPauli_matrix,unitPauli_matrix]
  simp only [singleWireMatrix,relocate_inverse]
  rw [Matrix.mul_smul,Matrix.smul_mul,g.conjugate_pauli _ hadamardCoefficient_norm,smul_smul]
  simp [SingleClifford.updatePauli,phase_add]

def cxUpdatePauli (p : Pauli Bool) : Pauli Bool :=
  ⟨p.phaseIndex,
    fun b => if b then p.x true ^^ p.x false else p.x false,
    fun b => if b then p.z true else p.z false ^^ p.z true⟩

theorem cxUpdatePauli_matrix (p : Pauli Bool) :
    cxWireMatrix * p.matrix * cxWireMatrixᴴ = (cxUpdatePauli p).matrix := by
  apply relocate_injective twoBasisEquiv
  rw [relocate_mul,relocate_mul,relocate_adjoint,twoPauli_matrix,twoPauli_matrix]
  simp only [cxWireMatrix,relocate_inverse,cxUpdatePauli,Bool.false_eq_true,↓reduceIte]
  rw [Matrix.mul_smul,Matrix.smul_mul,cxMatrix_conjugate_pauli]

variable {L V W : Type*} [Fintype L] [DecidableEq L]
  [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

theorem conjugate_tensor_left (M : CMatrix (Basis L) (Basis L))
    (p : Pauli (L ⊕ V)) (q : Pauli L)
    (hq : M*p.leftPart.matrix*Mᴴ=q.matrix) :
    tensorOnSum M (1 : CMatrix (Basis V) _) * p.matrix *
      (tensorOnSum M (1 : CMatrix (Basis V) _))ᴴ = (q.join p.rightPart).matrix := by
  apply relocate_injective (sumBasisEquiv L V)
  rw [relocate_mul,relocate_mul,relocate_adjoint,Pauli.split_matrix,Pauli.join_matrix]
  simp only [tensorOnSum,relocate_inverse]
  rw [Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul,hq]
  simp

theorem conjugate_relabel (e : L ≃ W) (M : CMatrix (Basis L) (Basis L))
    (p : Pauli W) (q : Pauli L)
    (hq : M*(p.relabel e.symm).matrix*Mᴴ=q.matrix) :
    relocate (wireBasisEquiv e) M * p.matrix * (relocate (wireBasisEquiv e) M)ᴴ =
      (q.relabel e).matrix := by
  have hp : relocate (wireBasisEquiv e) (p.relabel e.symm).matrix = p.matrix := by
    rw [Pauli.relabel_matrix]
    exact relocate_symm (wireBasisEquiv e).symm p.matrix
  have hh := congrArg (relocate (wireBasisEquiv e)) hq
  rw [relocate_mul,relocate_mul,relocate_adjoint,hp] at hh
  rwa [Pauli.relabel_matrix]

/-- Explicit signed update on named wires. The split/rejoin carries the full
phase on the active block and leaves every other bit unchanged. -/
def CliffordGate.updatePauli : CliffordGate W → Pauli W → Pauli W
  | .single g q,p =>
    let a := p.relabel (singleSplit q).symm
    ((g.updatePauli a.leftPart).join a.rightPart).relabel (singleSplit q)
  | .cx c t h,p =>
    let a := p.relabel (pairSplit c t h).symm
    ((cxUpdatePauli a.leftPart).join a.rightPart).relabel (pairSplit c t h)

/-- Direct selected-bit formula. CX uses control-first XZ order and needs
no extra phase; H/S/Sdg/X/Z use the signed local update table. -/
def CliffordGate.updateBits : CliffordGate W → Pauli W → Pauli W
  | .single g q,p =>
    let a := g.update (p.x q) (p.z q)
    ⟨phaseAdd p.phaseIndex a.1,
      fun w => if w=q then a.2.1 else p.x w,
      fun w => if w=q then a.2.2 else p.z w⟩
  | .cx c t _,p =>
    ⟨p.phaseIndex,fun w => if w=t then p.x t ^^ p.x c else p.x w,
      fun w => if w=c then p.z c ^^ p.z t else p.z w⟩

theorem CliffordGate.updatePauli_eq_updateBits (g : CliffordGate W) (p : Pauli W) :
    g.updatePauli p = g.updateBits p := by
  cases g with
  | single g q =>
    apply Pauli.ext_labels
    · apply Fin.ext
      simp [CliffordGate.updatePauli,CliffordGate.updateBits,SingleClifford.updatePauli,
        Pauli.relabel,Pauli.join,Pauli.leftPart,Pauli.rightPart,singleSplit,phaseAdd]
    · intro w
      by_cases h : w=q <;>
        simp [CliffordGate.updatePauli,CliffordGate.updateBits,SingleClifford.updatePauli,
          Pauli.relabel,Pauli.join,Pauli.leftPart,Pauli.rightPart,singleSplit,h]
    · intro w
      by_cases h : w=q <;>
        simp [CliffordGate.updatePauli,CliffordGate.updateBits,SingleClifford.updatePauli,
          Pauli.relabel,Pauli.join,Pauli.leftPart,Pauli.rightPart,singleSplit,h]
  | cx c t hct =>
    have htc : t ≠ c := Ne.symm hct
    apply Pauli.ext_labels
    · apply Fin.ext
      simp [CliffordGate.updatePauli,CliffordGate.updateBits,cxUpdatePauli,
        Pauli.relabel,Pauli.join,Pauli.leftPart,Pauli.rightPart,phaseAdd]
    · intro w
      by_cases hc : w=c <;> by_cases ht : w=t <;>
        simp_all [CliffordGate.updatePauli,CliffordGate.updateBits,cxUpdatePauli,
          Pauli.relabel,Pauli.join,Pauli.leftPart,Pauli.rightPart,pairSplit]
    · intro w
      by_cases hc : w=c <;> by_cases ht : w=t <;>
        simp_all [CliffordGate.updatePauli,CliffordGate.updateBits,cxUpdatePauli,
          Pauli.relabel,Pauli.join,Pauli.leftPart,Pauli.rightPart,pairSplit]

theorem CliffordGate.updatePauli_matrix (g : CliffordGate W) (p : Pauli W) :
    g.matrix*p.matrix*g.matrixᴴ = (g.updatePauli p).matrix := by
  cases g with
  | single g q =>
    apply conjugate_relabel
    exact conjugate_tensor_left _ _ _ (g.updatePauli_matrix _)
  | cx c t h =>
    apply conjugate_relabel
    exact conjugate_tensor_left _ _ _ (cxUpdatePauli_matrix _)

/-- Chronological signed tableau transport; no matrix or entropy is evaluated
by this recursive row construction. -/
def pauliAfter : List (CliffordGate W) → Pauli W → Pauli W
  | [],p => p
  | g::gs,p => pauliAfter gs (g.updatePauli p)

theorem pauliAfter_matrix (word : List (CliffordGate W)) (p : Pauli W) :
    cliffordCircuitMatrix word * p.matrix * (cliffordCircuitMatrix word)ᴴ =
      (pauliAfter word p).matrix := by
  induction word generalizing p with
  | nil => simp [cliffordCircuitMatrix,pauliAfter]
  | cons g gs ih =>
    change (cliffordCircuitMatrix gs*g.matrix)*p.matrix*
      (cliffordCircuitMatrix gs*g.matrix)ᴴ = _
    calc
      _ = cliffordCircuitMatrix gs*(g.matrix*p.matrix*g.matrixᴴ)*
          (cliffordCircuitMatrix gs)ᴴ := by
        simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]
      _ = (pauliAfter gs (g.updatePauli p)).matrix := by
        rw [g.updatePauli_matrix,ih]

def signedTableau (word : List (CliffordGate W)) (w : W) : Pauli W :=
  pauliAfter word (zGenerator w)

theorem signedTableau_recognized (word : List (CliffordGate W)) (w : W) :
    cliffordCircuitMatrix word*(zGenerator w).matrix*(cliffordCircuitMatrix word)ᴴ =
      (signedTableau word w).matrix := pauliAfter_matrix _ _

variable {R B : Type*} [Fintype R] [DecidableEq R] [Fintype B] [DecidableEq B]

/-- An unconditional row-span entropy return for the explicitly updated
signed tableau of any zero-input typed Clifford word. Packed elimination
and wire-order decoding are separate obligations. -/
theorem stabilizerRadiation_signedTableau_rank (word : List (CliffordGate (R ⊕ B))) :
    renyiTwoBits (stabilizerRadiation word) =
      (Fintype.card R - (Fintype.card (R ⊕ B) -
        Module.finrank (ZMod 2) (generatorRowSpan (signedTableau word))) : ℕ) :=
  stabilizerRadiation_generator_rank word _ (signedTableau_recognized word)

end SixBirdsBH.Evaporation
