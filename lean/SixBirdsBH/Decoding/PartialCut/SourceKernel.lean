import SixBirdsBH.Decoding.PartialCut.BellAttachment
import SixBirdsBH.Decoding.PartialCut.SupportedSymmetry
import SixBirdsBH.Recovery.FormationEncoding
import SixBirdsBH.Evaporation.SignedTableau

/-! Actual original-source kernel theorem for partial-cut cleaning.
The previous private leaves are frozen and imported from private checked
oleans. No decoder, desired source symmetry or binary symplectic action is
supplied as an extra premise of the final source theorem. -/

noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder
namespace SixBirdsBH.Decoding.PartialCut
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery

variable {D F Z : Type*} [Fintype D] [DecidableEq D]
  [Fintype F] [DecidableEq F] [Fintype Z] [DecidableEq Z]

theorem input_attached_join (p : Pauli (ClassicalWires D F Z)) :
    inputAttachedPauli p = (rawPauli p).join
      ((inputDiaryPauli p).join (inputFormationPauli p)) := by
  rfl

/-- The actual signed physical image, with unchanged Ref and E_F labels. -/
def evolvedAttached (word : List (CliffordGate (ClassicalWires D F Z)))
    (p : Pauli (ClassicalWires D F Z)) :
    Pauli (ClassicalWires D F Z ⊕ (D ⊕ F)) :=
  (pauliAfter word (rawPauli p)).join
    ((inputDiaryPauli p).join (inputFormationPauli p))

theorem evolved_attached_matrix
    (word : List (CliffordGate (ClassicalWires D F Z)))
    (p : Pauli (ClassicalWires D F Z)) :
    relocate (sumBasisEquiv (ClassicalWires D F Z) (D ⊕ F)) (evolvedAttached word p).matrix =
      (cliffordCircuitMatrix word ⊗ₖ (1 : CMatrix (Basis (D ⊕ F)) (Basis (D ⊕ F)))) *
        relocate (sumBasisEquiv (ClassicalWires D F Z) (D ⊕ F)) (inputAttachedPauli p).matrix *
        (cliffordCircuitMatrix word ⊗ₖ (1 : CMatrix (Basis (D ⊕ F)) (Basis (D ⊕ F))))ᴴ := by
  rw [evolvedAttached, Pauli.join_matrix, input_attached_join, Pauli.join_matrix,
    ← pauliAfter_matrix]
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  simp only [Matrix.one_mul, Matrix.mul_one]

variable {n : ℕ} {order : ClassicalWires D F Z ≃ Fin n}

/-- Injectivity is earned from the existing original-source success theorem. -/
theorem source_success_operator_injective (S : LegalSchedule order)
    (c : EvaporationClock n) (J : Finset (ClassicalWires D F Z))
    (hs : CoherentSuccess S c J) :
    Function.Injective (encodedOperator (referenceAccess (coherentScheduleState S c J))) := by
  intro P Q hPQ
  apply coherent_physical_relation_preservation S c J hs P Q
  rw [← accessEncodingChannel_response, ← accessEncodingChannel_response]
  exact hPQ

/-- Actual physical transport of the constructed source symmetry. The
untouched reference includes BOTH Ref_D and E_F. -/
theorem evolved_attached_source_symmetry (S : LegalSchedule order)
    (c : EvaporationClock n) (p : Pauli (ClassicalWires D F Z))
    (hblank : ∀ z : Z, p.x (.inr (.inr z)) = false) :
    let M := relocate (sumBasisEquiv (ClassicalWires D F Z) (D ⊕ F))
      (evolvedAttached (S.compiled c.val) p).matrix
    M * (S.state (coherentInitial (D:=D) (F:=F) (Z:=Z)) c.val).matrix * Mᴴ =
      (S.state (coherentInitial (D:=D) (F:=F) (Z:=Z)) c.val).matrix := by
  dsimp only
  let U := S.cumulative c.val ⊗ₖ (1 : CMatrix (Basis (D ⊕ F)) (Basis (D ⊕ F)))
  let P := relocate (sumBasisEquiv (ClassicalWires D F Z) (D ⊕ F)) (inputAttachedPauli p).matrix
  let ρ := coherentInitial (D:=D) (F:=F) (Z:=Z)
  have hU : Uᴴ * U = 1 :=
    local_product_isometry _ 1 (S.cumulative_isClifford c.val).1 (by simp [IsEncoding])
  have hP : P * ρ.matrix * Pᴴ = ρ.matrix := input_attached_pauli_source_symmetry p hblank
  rw [evolved_attached_matrix, S.compiled_matrix]
  change (U * P * Uᴴ) * (U * ρ.matrix * Uᴴ) * (U * P * Uᴴ)ᴴ = U * ρ.matrix * Uᴴ
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  calc
    _ = U * (P * ((Uᴴ * U) * ρ.matrix * (Uᴴ * U)) * Pᴴ) * Uᴴ := by noncomm_ring
    _ = U * (P * ρ.matrix * Pᴴ) * Uᴴ := by rw [hU]; simp only [Matrix.one_mul, Matrix.mul_one]
    _ = _ := by rw [hP]

def sourceKernelChart (A : Finset (ClassicalWires D F Z)) :=
  (sumBasisEquiv (ClassicalWires D F Z) (D ⊕ F)).symm.trans
    ((wireBasisEquiv (coherentRCAWires A)).trans rcaBasisChart)

def sourceKernelState (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) :=
  (S.state (coherentInitial (D:=D) (F:=F) (Z:=Z)) c.val).reindex
    (sourceKernelChart (accessSet (order:=order) c J))

theorem source_kernel_state_return (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) :
    (sourceKernelState S c J).reindex
      (Equiv.prodCongr (Equiv.refl (Basis D))
        (Equiv.prodCongr (Equiv.refl (Basis (Selected (accessSet (order:=order) c J))))
          (coherentComplementSplit (accessSet (order:=order) c J)))) =
      coherentScheduleState S c J := by
  classical
  unfold sourceKernelState coherentScheduleState
  rw [density_reindex_trans]
  congr 1
  exact coherent_rca_diagram _

theorem source_kernel_reference_return (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) :
    referenceAccess (sourceKernelState S c J) = referenceAccess (coherentScheduleState S c J) := by
  classical
  have h := congrArg referenceAccess (source_kernel_state_return S c J)
  rw [referenceAccess_complement_reindex] at h
  exact h

def evolvedAtRCA (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (p : Pauli (ClassicalWires D F Z)) :=
  (evolvedAttached (S.compiled c.val) p).relabel
    (coherentRCAWires (accessSet (order:=order) c J))

theorem evolved_at_rca_matrix (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (p : Pauli (ClassicalWires D F Z)) :
    relocate rcaBasisChart (evolvedAtRCA S c J p).matrix =
      relocate (sourceKernelChart (accessSet (order:=order) c J))
        (relocate (sumBasisEquiv (ClassicalWires D F Z) (D ⊕ F))
          (evolvedAttached (S.compiled c.val) p).matrix) := by
  classical
  have hc : (sumBasisEquiv (ClassicalWires D F Z) (D ⊕ F)).trans
      (sourceKernelChart (accessSet (order:=order) c J)) =
      (wireBasisEquiv (coherentRCAWires (accessSet (order:=order) c J))).trans rcaBasisChart := by
    apply Equiv.ext
    intro w
    simp [sourceKernelChart]
  rw [evolvedAtRCA, Pauli.relabel_matrix, relocate_trans, relocate_trans, hc]

theorem evolved_at_rca_source_symmetry (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (p : Pauli (ClassicalWires D F Z))
    (hblank : ∀ z : Z, p.x (.inr (.inr z)) = false) :
    relocate rcaBasisChart (evolvedAtRCA S c J p).matrix * (sourceKernelState S c J).matrix *
      (relocate rcaBasisChart (evolvedAtRCA S c J p).matrix)ᴴ = (sourceKernelState S c J).matrix := by
  have h := congrArg (relocate (sourceKernelChart (accessSet (order:=order) c J)))
    (evolved_attached_source_symmetry S c p hblank)
  rw [relocate_mul, relocate_mul, relocate_adjoint] at h
  change _ * (sourceKernelState S c J).matrix * _ = (sourceKernelState S c J).matrix at h
  rwa [← evolved_at_rca_matrix S c J p] at h

/-- Original-source kernel theorem: successful coherent access forbids any
input Pauli with blank-X zero and no evolved access support from carrying a
nontrivial diary label. All formation labels and E_F remain inaccessible. -/
theorem successful_source_kernel_diary_trivial (S : LegalSchedule order)
    (c : EvaporationClock n) (J : Finset (ClassicalWires D F Z))
    (hs : CoherentSuccess S c J) (p : Pauli (ClassicalWires D F Z))
    (hblank : ∀ z : Z, p.x (.inr (.inr z)) = false)
    (haccess : ∀ a ∈ accessSet (order:=order) c J,
      (pauliAfter (S.compiled c.val) (rawPauli p)).x a = false ∧
      (pauliAfter (S.compiled c.val) (rawPauli p)).z a = false) :
    ∀ d : D, p.x (.inl d) = false ∧ p.z (.inl d) = false := by
  have hinj : Function.Injective (encodedOperator (referenceAccess (sourceKernelState S c J))) := by
    rw [source_kernel_reference_return]
    exact source_success_operator_injective S c J hs
  have hp : (evolvedAtRCA S c J p).rightPart.TrivialBits := by
    constructor
    · intro a
      simpa [evolvedAtRCA, Pauli.rightPart, Pauli.relabel, coherentRCAWires,
        evolvedAttached, Pauli.join] using (haccess a.val a.property).1
    · intro a
      simpa [evolvedAtRCA, Pauli.rightPart, Pauli.relabel, coherentRCAWires,
        evolvedAttached, Pauli.join] using (haccess a.val a.property).2
  have ht := actual_supported_pauli_reference_trivial (sourceKernelState S c J) hinj
    (evolvedAtRCA S c J p) hp (evolved_at_rca_source_symmetry S c J p hblank)
  intro d
  constructor
  · simpa [evolvedAtRCA, Pauli.leftPart, Pauli.relabel, coherentRCAWires,
      evolvedAttached, Pauli.join, inputDiaryPauli] using ht.1 d
  · simpa [evolvedAtRCA, Pauli.leftPart, Pauli.relabel, coherentRCAWires,
      evolvedAttached, Pauli.join, inputDiaryPauli] using ht.2 d

end SixBirdsBH.Decoding.PartialCut

#print axioms SixBirdsBH.Decoding.PartialCut.source_success_operator_injective
#print axioms SixBirdsBH.Decoding.PartialCut.evolved_attached_matrix
#print axioms SixBirdsBH.Decoding.PartialCut.evolved_attached_source_symmetry
#print axioms SixBirdsBH.Decoding.PartialCut.evolved_at_rca_source_symmetry
#print axioms SixBirdsBH.Decoding.PartialCut.successful_source_kernel_diary_trivial
