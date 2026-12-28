import SixBirdsBH.Limits.UniformPurity.Observable
import SixBirdsBH.Access.MonogamyMarginals
import SixBirdsBH.Evaporation.ScheduleCuts

/-! Actual physical-cut observable/partial-trace return. No supplied marginal
or radiation moment is a premise. Pending focused kernel receipt. -/
noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder
namespace SixBirdsBH.Limits.UniformPurity
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Access
open SixBirdsBH.Evaporation.GeneratorFaithfulness
open SixBirdsBH.Evaporation.UniformNormalizerChannels
open SixBirdsBH.Evaporation.FinalChannelSource
variable {P R H : Type*} [Fintype P] [DecidableEq P]
  [Fintype R] [DecidableEq R] [Fintype H] [DecidableEq H]

def channelDensity (C : PhysicalNormalizerChannel P) (ρ : Density (Basis P)) : Density (Basis P) :=
  ρ.encode (cliffordCircuitMatrix (channelWord C)) (cliffordCircuit_isClifford _).1

theorem channelDensity_matrix (C : PhysicalNormalizerChannel P) (ρ : Density (Basis P)) :
    (channelDensity C ρ).matrix=C.val ρ.matrix := by
  exact congrArg (fun D : PhysicalNormalizerChannel P=>D.val ρ.matrix) (channelWord_channel C)

def cutRadiation (cut : P ≃ R ⊕ H) (C : PhysicalNormalizerChannel P) (ρ : Density (Basis P)) :
    Density (Basis R) := ((channelDensity C ρ).reindex (cutBasisEquiv cut)).marginalRight

/-- An ACTUAL signed physical Pauli, obtained by tensoring the radiation
Pauli with identity on the hole and relabeling the declared physical wires. -/
def cutObservablePauli (cut : P ≃ R ⊕ H) (s : R→Fin 4) : Pauli P :=
  ((tensorPauli s).join (tensorPauli (fun _ : H=>0))).relabel cut.symm

theorem cutObservable_matrix (cut : P ≃ R ⊕ H) (s : R→Fin 4) :
    relocate (cutBasisEquiv cut) (cutObservablePauli cut s).matrix=
      pauliTensor s ⊗ₖ (1 : CMatrix (Basis H) _) := by
  unfold cutObservablePauli
  rw [Pauli.relabel_matrix]
  unfold cutBasisEquiv
  rw [← relocate_trans]
  rw [show wireBasisEquiv cut.symm=(wireBasisEquiv cut).symm from rfl,relocate_inverse]
  rw [Pauli.join_matrix,tensorPauli_matrix,tensorPauli_matrix,pauli_tensor_zero]

theorem cutObservable_hermitian (cut : P ≃ R ⊕ H) (s : R→Fin 4) :
    (cutObservablePauli cut s).matrixᴴ=(cutObservablePauli cut s).matrix := by
  apply relocate_injective (cutBasisEquiv cut)
  rw [relocate_adjoint,cutObservable_matrix,Matrix.conjTranspose_kronecker,
    pauli_tensor_hermitian,Matrix.conjTranspose_one]

theorem cutObservable_noncentral (cut : P ≃ R ⊕ H) (s : R→Fin 4) (hs:s≠fun _=>0) :
    (cutObservablePauli cut s).binary≠0 := by
  intro hb
  have ht := (cutObservablePauli cut s).binary_zero_iff.mp hb
  apply tensorPauli_noncentral s hs
  apply (tensorPauli s).binary_zero_iff.mpr
  constructor
  · intro r
    have h := ht.1 (cut.symm (.inl r))
    simpa [cutObservablePauli,Pauli.relabel,Pauli.join,Function.comp_apply] using h
  · intro r
    have h := ht.2 (cut.symm (.inl r))
    simpa [cutObservablePauli,Pauli.relabel,Pauli.join,Function.comp_apply] using h

/-- Original partial trace in the ACTUAL cut chart, retaining all complex
coefficients and the signed physical pullback. -/
theorem cut_coefficient_return (cut : P ≃ R ⊕ H) (C : PhysicalNormalizerChannel P)
    (ρ : Density (Basis P)) (s : R→Fin 4) :
    Matrix.trace (pauliTensor s*(cutRadiation cut C ρ).matrix)=
      Matrix.trace ((cutObservablePauli cut s).matrix*C.val ρ.matrix) := by
  unfold cutRadiation
  rw [← left_effect_trace]
  rw [← cutObservable_matrix cut s]
  change Matrix.trace (relocate (cutBasisEquiv cut) (cutObservablePauli cut s).matrix *
    relocate (cutBasisEquiv cut) (channelDensity C ρ).matrix)=_
  rw [← relocate_mul,relocate_trace,channelDensity_matrix]

/-- No radiation-moment assumption: it is RETURNED from the derived physical
Pauli mean through the actual partial trace, on every physical cut. -/
theorem radiation_noncentral_coefficient (cut : P ≃ R ⊕ H) (ρ : Density (Basis P))
    (s : R→Fin 4) (hs:s≠fun _=>0) :
    (∑ C : PhysicalNormalizerChannel P,(uniformChannelLaw (W:=P)).mass C*
      (Matrix.trace (pauliTensor s*(cutRadiation cut C ρ).matrix)).re^2)=
        ((Fintype.card (Basis P) : ℝ)*purity ρ-1)/
          ((Fintype.card (Basis P) : ℝ)^2-1) := by
  simp_rw [cut_coefficient_return]
  exact actual_pauli_coefficient ρ _ (cutObservable_hermitian cut s)
    (cutObservable_noncentral cut s hs)

#print axioms channelDensity_matrix
#print axioms cutObservable_matrix
#print axioms cutObservable_hermitian
#print axioms cutObservable_noncentral
#print axioms cut_coefficient_return
#print axioms radiation_noncentral_coefficient
end SixBirdsBH.Limits.UniformPurity
