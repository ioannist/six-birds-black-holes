import SixBirdsBH.Recovery.ReferenceSymmetry
import SixBirdsBH.Recovery.MaximallyMixedFactor
import SixBirdsBH.Evaporation.StabilizerSymmetry
import SixBirdsBH.Evaporation.StabilizerCut

noncomputable section
open scoped BigOperators Matrix Kronecker
namespace SixBirdsBH.Recovery
open SixBirdsQGGR SixBirdsBH.Evaporation
variable {R A C : Type*} [Fintype R] [DecidableEq R] [Fintype A] [DecidableEq A]
  [Fintype C] [DecidableEq C]

/-- Whole stabilizer wires are grouped RC first, then Access. -/
def rcaBasisChart : Basis ((R ⊕ C) ⊕ A) ≃ (Basis R × (Basis A × Basis C)) where
  toFun w := ((fun r => w (.inl (.inl r))),((fun a => w (.inr a)),(fun c => w (.inl (.inr c)))))
  invFun p := Sum.elim (Sum.elim p.1 p.2.2) p.2.1
  left_inv w := by funext q; rcases q with r | a; cases r <;> rfl; rfl
  right_inv _ := rfl

def stabilizerTripartite (word : List (CliffordGate ((R ⊕ C) ⊕ A))) :
    Density (Basis R × (Basis A × Basis C)) := (circuitZeroDensity word).reindex rcaBasisChart

theorem rca_complement_chart : (rcaBasisChart (R:=R) (A:=A) (C:=C)).trans referenceComplement=
    (sumBasisEquiv (R ⊕ C) A).trans (Equiv.prodCongr (sumBasisEquiv R C) (Equiv.refl _)) := by
  apply Equiv.ext
  intro w
  rfl

theorem stabilizer_complement_return (word : List (CliffordGate ((R ⊕ C) ⊕ A))) :
    complementJoint (stabilizerTripartite word)=(stabilizerRadiation word).reindex (sumBasisEquiv R C) := by
  unfold complementJoint stabilizerTripartite stabilizerRadiation
  rw [density_reindex_trans,rca_complement_chart,← density_reindex_trans,density_marginal_reindex_prod]

/-- RC-supported signed Paulis act as a product on Ref and Complement and
identity on Access, with the original phase retained on the reference factor. -/
theorem rca_pauli_local (p : Pauli ((R ⊕ C) ⊕ A)) (hp : p.rightPart.TrivialBits) :
    relocate rcaBasisChart p.matrix=p.leftPart.leftPart.matrix ⊗ₖ
      ((1 : CMatrix (Basis A) _) ⊗ₖ p.leftPart.rightPart.matrix) := by
  have h1 := Pauli.split_matrix p
  rw [rightPauli_identity p hp] at h1
  have h2 := Pauli.split_matrix p.leftPart
  ext ⟨r,a,c⟩ ⟨s,b,d⟩
  have hh := congrArg (fun M => M (Sum.elim r c,a) (Sum.elim s d,b)) h1
  have hg := congrArg (fun M => M (r,c) (s,d)) h2
  simp only [relocate,Matrix.submatrix_apply,sumBasisEquiv,Equiv.coe_fn_symm_mk,
    Matrix.kronecker_apply] at hh hg
  change p.matrix (Sum.elim (Sum.elim r c) a) (Sum.elim (Sum.elim s d) b)=_
  rw [hh,hg]
  simp only [Matrix.kronecker_apply]
  ring

theorem rca_unitary_assoc (U : CMatrix (Basis R) _) (V : CMatrix (Basis C) _) :
    relocate (Equiv.prodAssoc (Basis R) (Basis A) (Basis C)).symm
      (U ⊗ₖ ((1 : CMatrix (Basis A) _) ⊗ₖ V))=
      (U ⊗ₖ (1 : CMatrix (Basis A) _)) ⊗ₖ V := by
  ext ⟨⟨r,a⟩,c⟩ ⟨⟨s,b⟩,d⟩
  simp [relocate,Matrix.kronecker_apply,mul_assoc]

/-- RC stabilizer symmetry induces a reference-only symmetry of the actual
Ref/Access marginal; the whole complement is traced using an actual isometry. -/
theorem supported_reference_symmetry (word : List (CliffordGate ((R ⊕ C) ⊕ A)))
    (z : ((R ⊕ C) ⊕ A) → Bool) (hz : z∈supportedZ word) :
    referenceEncode (referenceAccess (stabilizerTripartite word))
      (stabilizerFamily word z).leftPart.leftPart.matrix (stabilizerFamily word z).leftPart.leftPart.isometry=
      referenceAccess (stabilizerTripartite word) := by
  let p := stabilizerFamily word z
  have hp : p.rightPart.TrivialBits := (Finset.mem_filter.mp hz).2
  have h := congrArg (relocate (rcaBasisChart (R:=R) (A:=A) (C:=C)))
    (stabilizerFamily_density_symmetry word z)
  rw [relocate_mul,relocate_mul,relocate_adjoint,rca_pauli_local p hp] at h
  change (p.leftPart.leftPart.matrix ⊗ₖ ((1 : CMatrix (Basis A) _) ⊗ₖ p.leftPart.rightPart.matrix))*
    (stabilizerTripartite word).matrix*
    (p.leftPart.leftPart.matrix ⊗ₖ ((1 : CMatrix (Basis A) _) ⊗ₖ p.leftPart.rightPart.matrix))ᴴ=
      (stabilizerTripartite word).matrix at h
  have hh := congrArg (fun M => partialTraceRight
    (relocate (Equiv.prodAssoc (Basis R) (Basis A) (Basis C)).symm M)) h
  dsimp only at hh
  rw [relocate_mul,relocate_mul,relocate_adjoint,rca_unitary_assoc,
    partialTraceRight_local_isometry _ _ p.leftPart.rightPart.isometry] at hh
  apply density_ext
  exact hh

theorem supported_reference_trivial (word : List (CliffordGate ((R ⊕ C) ⊕ A)))
    (hinj : Function.Injective (encodedOperator (referenceAccess (stabilizerTripartite word))))
    (z : ((R ⊕ C) ⊕ A) → Bool) (hz : z∈supportedZ word) :
    (stabilizerFamily word z).leftPart.leftPart.TrivialBits :=
  pauli_scalar_trivial _ (reference_symmetry_scalar _ hinj _ _ (supported_reference_symmetry word z hz))

theorem stabilizer_complement_expansion (word : List (CliffordGate ((R ⊕ C) ⊕ A))) :
    (complementJoint (stabilizerTripartite word)).matrix=(Fintype.card (Basis (R ⊕ C)) : ℂ)⁻¹ •
      ∑ z∈supportedZ word,(stabilizerFamily word z).leftPart.leftPart.matrix ⊗ₖ
        (stabilizerFamily word z).leftPart.rightPart.matrix := by
  rw [stabilizer_complement_return]
  change relocate (sumBasisEquiv R C) (stabilizerRadiation word).matrix=_
  rw [stabilizerRadiation_expansion,relocate_smul,relocate_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro z _
  exact Pauli.split_matrix _

private theorem identity_kronecker_sum {T : Type*} (s : Finset T)
    (M : T → CMatrix (Basis C) (Basis C)) :
    (1 : CMatrix (Basis R) (Basis R)) ⊗ₖ (∑ t∈s,M t)=∑ t∈s,(1 : CMatrix (Basis R) (Basis R)) ⊗ₖ M t := by
  ext ⟨r,c⟩ ⟨s,d⟩
  simp [Matrix.kronecker_apply,Matrix.sum_apply,Finset.mul_sum]

/-- On a genuine Clifford-prepared source, injective logical response forces
whole-complement decoupling. No purity/rank/decoder premise is supplied. -/
theorem stabilizer_injective_decoupled (word : List (CliffordGate ((R ⊕ C) ⊕ A)))
    (hinj : Function.Injective (encodedOperator (referenceAccess (stabilizerTripartite word)))) :
    Decoupled (stabilizerTripartite word) := by
  let H : CMatrix (Basis C) _ := (Fintype.card (Basis (R ⊕ C)) : ℂ)⁻¹ •
    ∑ z∈supportedZ word,phase (stabilizerFamily word z).leftPart.leftPart.phaseIndex •
      (stabilizerFamily word z).leftPart.rightPart.matrix
  have he : (complementJoint (stabilizerTripartite word)).matrix=(1 : CMatrix (Basis R) _) ⊗ₖ H := by
    rw [stabilizer_complement_expansion]
    simp only [H,Matrix.kronecker_smul,identity_kronecker_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro z hz
    rw [Pauli.matrix_of_trivial _ (supported_reference_trivial word hinj z hz),Matrix.smul_kronecker]
  exact ⟨_,density_identity_tensor_factor _ H he⟩

end SixBirdsBH.Recovery
