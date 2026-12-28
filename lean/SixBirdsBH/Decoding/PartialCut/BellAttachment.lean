import SixBirdsBH.Evaporation.BellFactorization
import SixBirdsBH.Evaporation.StabilizerSymmetry
import SixBirdsBH.Recovery.CoherentSource

/-! Matrix-level Bell attachment used by the source-cleaning hinge.
Complex conjugation is retained: attaching the same Hermitian Y on both
halves would give eigenvalue -1. This lemma applies to arbitrary unitaries,
so it does not encode a Pauli decoder or source success as a premise. -/

noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder
namespace SixBirdsBH.Decoding.PartialCut
open SixBirdsQGGR SixBirdsBH.Evaporation
open SixBirdsBH.Recovery

variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]

theorem conjugate_bell_ket_fixed (U : CMatrix I I) (hU : IsEncoding U) :
    (U.map star ⊗ₖ U).mulVec (bellKet I) = bellKet I := by
  have hrows (a b : I) : (∑ i, star (U a i) * U b i) = if a = b then 1 else 0 := by
    have h := congrArg (fun M : CMatrix I I => M b a) (mul_eq_one_comm.mp hU)
    simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
      mul_comm, eq_comm] using h
  funext p
  rcases p with ⟨a,b⟩
  change (∑ ij : I × I, (star (U a ij.1) * U b ij.2) * bellKet I ij) = _
  rw [Fintype.sum_prod_type]
  calc
    (∑ i, ∑ j, (star (U a i) * U b j) * bellKet I (i,j)) =
        (∑ i, star (U a i) * U b i) * bellCoefficient I := by
      simp [bellKet, mul_ite, Finset.sum_mul]
    _ = bellKet I (a,b) := by rw [hrows]; simp [bellKet, ite_mul]

theorem conjugate_bell_density_left_fixed (U : CMatrix I I) (hU : IsEncoding U) :
    (U.map star ⊗ₖ U) * (bellDensity I).matrix = (bellDensity I).matrix := by
  have hv := conjugate_bell_ket_fixed U hU
  ext a b
  change (∑ j, (U.map star ⊗ₖ U) a j *
    (bellKet I j * star (bellKet I b))) = bellKet I a * star (bellKet I b)
  calc
    _ = ((U.map star ⊗ₖ U).mulVec (bellKet I)) a * star (bellKet I b) := by
      simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, mul_assoc]
    _ = _ := by rw [hv]

theorem conjugate_bell_density_symmetry (U : CMatrix I I) (hU : IsEncoding U) :
    (U.map star ⊗ₖ U) * (bellDensity I).matrix * (U.map star ⊗ₖ U)ᴴ =
      (bellDensity I).matrix := by
  have hl := conjugate_bell_density_left_fixed U hU
  have hr := congrArg Matrix.conjTranspose hl
  simp only [Matrix.conjTranspose_mul, (bellDensity I).positive.isHermitian.eq] at hr
  rw [hl, hr]

section OriginalSource

variable {D F Z : Type*} [Fintype D] [DecidableEq D]
  [Fintype F] [DecidableEq F] [Fintype Z] [DecidableEq Z]

/-- Explicit original source chart, with physical diary and reference in the
first Bell pair and physical formation and E_F in the second Bell pair. -/
def originalInputChart :
    (Basis (ClassicalWires D F Z) × Basis (D ⊕ F)) ≃
      (((Basis D × Basis D) × Basis Z) × (Basis F × Basis F)) where
  toFun p := ((((fun d => p.1 (.inl d)), (fun d => p.2 (.inl d))),
    (fun z => p.1 (.inr (.inr z)))),
    ((fun f => p.1 (.inr (.inl f))), (fun f => p.2 (.inr f))))
  invFun p := (Sum.elim p.1.1.1 (Sum.elim p.2.1 p.1.2),
    Sum.elim p.1.1.2 p.2.2)
  left_inv p := by
    apply Prod.ext
    · funext w
      rcases w with d | f | z <;> rfl
    · funext w
      cases w <;> rfl
  right_inv _ := rfl

/-- Equality of the full original density, including E_F; no source state or
Bell factorization is supplied as a hypothesis. -/
theorem original_input_chart :
    (coherentInitial (D:=D) (F:=F) (Z:=Z)).reindex originalInputChart =
      ((bellDensity (Basis D)).tensor (basisState (zeroWord Z))).tensor
        (bellDensity (Basis F)) := by
  apply density_ext
  ext a b
  rfl

def originalBellAttachment (UD : CMatrix (Basis D) (Basis D))
    (UF : CMatrix (Basis F) (Basis F)) (z : Z → Bool) :
    CMatrix (Basis (ClassicalWires D F Z) × Basis (D ⊕ F))
      (Basis (ClassicalWires D F Z) × Basis (D ⊕ F)) :=
  relocate originalInputChart.symm
    (((UD.map star ⊗ₖ UD) ⊗ₖ (zPauli z).matrix) ⊗ₖ (UF.map star ⊗ₖ UF))

theorem original_bell_attachment_left_fixed
    (UD : CMatrix (Basis D) (Basis D)) (hD : IsEncoding UD)
    (UF : CMatrix (Basis F) (Basis F)) (hF : IsEncoding UF) (z : Z → Bool) :
    originalBellAttachment UD UF z * (coherentInitial (D:=D) (F:=F) (Z:=Z)).matrix =
      (coherentInitial (D:=D) (F:=F) (Z:=Z)).matrix := by
  have hρ := congrArg Density.matrix (original_input_chart (D:=D) (F:=F) (Z:=Z))
  change relocate originalInputChart (coherentInitial (D:=D) (F:=F) (Z:=Z)).matrix = _ at hρ
  apply relocate_injective originalInputChart
  rw [relocate_mul, hρ]
  simp only [originalBellAttachment, relocate_inverse]
  change (((UD.map star ⊗ₖ UD) ⊗ₖ (zPauli z).matrix) ⊗ₖ (UF.map star ⊗ₖ UF)) *
      (((bellDensity (Basis D)).matrix ⊗ₖ (basisState (zeroWord Z)).matrix) ⊗ₖ
        (bellDensity (Basis F)).matrix) = _
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    conjugate_bell_density_left_fixed UD hD, zPauli_zero_left,
    conjugate_bell_density_left_fixed UF hF]
  rfl

/-- Actual source Bell attachment, with blank Z fixing and both untouched
reference registers explicit. This is the direct source symmetry input for
the supported-Pauli reference-label lemma after physical transport. -/
theorem original_bell_attachment_symmetry
    (UD : CMatrix (Basis D) (Basis D)) (hD : IsEncoding UD)
    (UF : CMatrix (Basis F) (Basis F)) (hF : IsEncoding UF) (z : Z → Bool) :
    originalBellAttachment UD UF z * (coherentInitial (D:=D) (F:=F) (Z:=Z)).matrix *
      (originalBellAttachment UD UF z)ᴴ = (coherentInitial (D:=D) (F:=F) (Z:=Z)).matrix := by
  have hρ := congrArg Density.matrix (original_input_chart (D:=D) (F:=F) (Z:=Z))
  change relocate originalInputChart (coherentInitial (D:=D) (F:=F) (Z:=Z)).matrix = _ at hρ
  apply relocate_injective originalInputChart
  rw [relocate_mul, relocate_mul, relocate_adjoint, hρ]
  simp only [originalBellAttachment, relocate_inverse]
  change (((UD.map star ⊗ₖ UD) ⊗ₖ (zPauli z).matrix) ⊗ₖ (UF.map star ⊗ₖ UF)) *
      (((bellDensity (Basis D)).matrix ⊗ₖ (basisState (zeroWord Z)).matrix) ⊗ₖ
        (bellDensity (Basis F)).matrix) *
      ((((UD.map star ⊗ₖ UD) ⊗ₖ (zPauli z).matrix) ⊗ₖ (UF.map star ⊗ₖ UF)))ᴴ = _
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    conjugate_bell_density_symmetry UD hD, zPauli_zero_conjugate,
    conjugate_bell_density_symmetry UF hF]
  rfl

theorem qubitPauli_star_entry (x z : Bool) (a b : Qubit) :
    star (qubitPauli x z a b) = qubitPauli x z a b := by
  cases x <;> cases z <;> fin_cases a <;> fin_cases b <;>
    norm_num [qubitPauli, xMatrix, zMatrix, Matrix.mul_apply,
      Matrix.one_apply, Fin.sum_univ_succ]

def rawPauli {W : Type*} (p : Pauli W) : Pauli W := ⟨0, p.x, p.z⟩

theorem rawPauli_matrix_real {W : Type*} [Fintype W] [DecidableEq W] (p : Pauli W) :
    (rawPauli p).matrix.map star = (rawPauli p).matrix := by
  ext a b
  simp only [rawPauli, Pauli.matrix, phase, Fin.val_zero, pow_zero, one_smul,
    Matrix.map_apply, FiniteTensor.matrix_apply]
  change (starRingEnd ℂ) (∏ w, qubitPauli (p.x w) (p.z w) (a w) (b w)) = _
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro w _
  exact qubitPauli_star_entry _ _ _ _

def inputDiaryPauli (p : Pauli (ClassicalWires D F Z)) : Pauli D :=
  ⟨0, fun d => p.x (.inl d), fun d => p.z (.inl d)⟩

def inputFormationPauli (p : Pauli (ClassicalWires D F Z)) : Pauli F :=
  ⟨0, fun f => p.x (.inr (.inl f)), fun f => p.z (.inr (.inl f))⟩

/-- Physical labels are p's labels; environment labels copy the diary and
formation labels. The overall phase is chosen explicitly, not inferred from
density symmetry. Its later role is cleaning necessity only. -/
def inputAttachedPauli (p : Pauli (ClassicalWires D F Z)) :
    Pauli (ClassicalWires D F Z ⊕ (D ⊕ F)) where
  phaseIndex := 0
  x := Sum.elim p.x (Sum.elim (fun d => p.x (.inl d))
    (fun f => p.x (.inr (.inl f))))
  z := Sum.elim p.z (Sum.elim (fun d => p.z (.inl d))
    (fun f => p.z (.inr (.inl f))))

theorem input_attached_pauli_matrix (p : Pauli (ClassicalWires D F Z))
    (hblank : ∀ z : Z, p.x (.inr (.inr z)) = false) :
    relocate (sumBasisEquiv (ClassicalWires D F Z) (D ⊕ F)) (inputAttachedPauli p).matrix =
      originalBellAttachment (inputDiaryPauli p).matrix (inputFormationPauli p).matrix
        (fun z => p.z (.inr (.inr z))) := by
  have hD : (inputDiaryPauli p).matrix.map star = (inputDiaryPauli p).matrix :=
    rawPauli_matrix_real (inputDiaryPauli p)
  have hF : (inputFormationPauli p).matrix.map star = (inputFormationPauli p).matrix :=
    rawPauli_matrix_real (inputFormationPauli p)
  apply relocate_injective originalInputChart
  simp only [originalBellAttachment, relocate_inverse, hD, hF]
  ext a b
  simp [relocate, originalInputChart, sumBasisEquiv, inputAttachedPauli,
    inputDiaryPauli, inputFormationPauli, Pauli.matrix, zPauli, phase,
    FiniteTensor.matrix, Fintype.prod_sum_type, Matrix.kronecker_apply, hblank]
  <;> ring

/-- Actual original full-source Pauli attachment. It preserves arbitrary
formation entanglement with E_F and carries the exact copied Ref bits. -/
theorem input_attached_pauli_source_symmetry (p : Pauli (ClassicalWires D F Z))
    (hblank : ∀ z : Z, p.x (.inr (.inr z)) = false) :
    let M := relocate (sumBasisEquiv (ClassicalWires D F Z) (D ⊕ F)) (inputAttachedPauli p).matrix
    M * (coherentInitial (D:=D) (F:=F) (Z:=Z)).matrix * Mᴴ =
      (coherentInitial (D:=D) (F:=F) (Z:=Z)).matrix := by
  dsimp only
  rw [input_attached_pauli_matrix p hblank]
  exact original_bell_attachment_symmetry _ (inputDiaryPauli p).isometry
    _ (inputFormationPauli p).isometry _

/-- The explicit doubled-XZ phase convention earns a +1 left relation,
stronger than conjugation symmetry and suitable for final Bell recovery. -/
theorem input_attached_pauli_source_left_fixed (p : Pauli (ClassicalWires D F Z))
    (hblank : ∀ z : Z, p.x (.inr (.inr z)) = false) :
    relocate (sumBasisEquiv (ClassicalWires D F Z) (D ⊕ F)) (inputAttachedPauli p).matrix *
      (coherentInitial (D:=D) (F:=F) (Z:=Z)).matrix =
        (coherentInitial (D:=D) (F:=F) (Z:=Z)).matrix := by
  rw [input_attached_pauli_matrix p hblank]
  exact original_bell_attachment_left_fixed _ (inputDiaryPauli p).isometry
    _ (inputFormationPauli p).isometry _

end OriginalSource

end SixBirdsBH.Decoding.PartialCut

#print axioms SixBirdsBH.Decoding.PartialCut.conjugate_bell_density_symmetry
#print axioms SixBirdsBH.Decoding.PartialCut.original_bell_attachment_symmetry
#print axioms SixBirdsBH.Decoding.PartialCut.input_attached_pauli_source_symmetry
#print axioms SixBirdsBH.Decoding.PartialCut.input_attached_pauli_source_left_fixed
