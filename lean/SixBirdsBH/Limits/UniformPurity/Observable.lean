import SixBirdsBH.Limits.UniformPurity.Coefficient

/-! UNCHECKED until focused receipt. Pull the already derived tensor moment
back to ANY actual Hermitian noncentral Pauli, for cut-observable transport. -/
noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder
namespace SixBirdsBH.Limits.UniformPurity
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Access
open SixBirdsBH.Decoding.PartialCut
open SixBirdsBH.Evaporation.GeneratorFaithfulness
open SixBirdsBH.Evaporation.UniformNormalizerChannels
variable {W : Type*} [Fintype W] [DecidableEq W]

def pauliCoordinates (p : Pauli W) : W→Fin 4 :=
  fun w=>if p.x w then (if p.z w then 2 else 1) else (if p.z w then 3 else 0)

theorem pauliCoordinates_binary (p : Pauli W) :
    (tensorPauli (pauliCoordinates p)).binary=p.binary := by
  apply Prod.ext <;> funext w
  all_goals cases hx:p.x w <;> cases hz:p.z w <;>
    simp [Pauli.binary,pauliCoordinates,tensorPauli,tensorXBit,tensorZBit,hx,hz]

theorem pauliCoordinates_nonzero (p : Pauli W) (hn:p.binary≠0) :
    pauliCoordinates p≠fun _=>0 := by
  intro he
  have h := pauliCoordinates_binary p
  rw [he] at h
  apply hn
  rw [← h]
  apply Prod.ext <;> funext w <;>
    simp [Pauli.binary,tensorPauli,tensorXBit,tensorZBit,bitValue]

theorem complex_actual_pauli_coefficient (M : CMatrix (Basis W) (Basis W)) (p : Pauli W)
    (hp:p.matrixᴴ=p.matrix) (hn:p.binary≠0) :
    squaredMoment M p.matrix=
      ((Fintype.card (Basis W) : ℂ)*Matrix.trace (M*M)-(Matrix.trace M)^2)/
        ((Fintype.card (Basis W) : ℂ)^2-1) := by
  classical
  have hW : Nonempty W := by
    by_contra he
    apply hn
    apply Prod.ext <;> funext w <;> exact (he ⟨w⟩).elim
  let c : W := Classical.choice hW
  have hs := pauliCoordinates_nonzero p hn
  calc
    _=squaredMoment M (pauliTensor (pauliCoordinates p)) := by
      rw [← tensorPauli_matrix]
      exact noncentral_squared_moment_equal c M p _ hp (tensorPauli_hermitian _)
        hn (tensorPauli_noncentral _ hs)
    _=_ := complex_noncentral_coefficient M _ hs

def observableSquaredMoment (ρ : Density (Basis W)) (P : CMatrix (Basis W) (Basis W)) : ℝ :=
  ∑ C : PhysicalNormalizerChannel W,
    (uniformChannelLaw (W:=W)).mass C*(Matrix.trace (P*C.val ρ.matrix)).re^2

theorem observableSquaredMoment_cast (ρ : Density (Basis W)) (P : CMatrix (Basis W) (Basis W))
    (hP:Pᴴ=P) : (observableSquaredMoment ρ P : ℂ)=squaredMoment ρ.matrix P := by
  unfold observableSquaredMoment squaredMoment
  push_cast
  apply Finset.sum_congr rfl
  intro C _
  rw [hermitian_trace_product_real _ _ hP (channel_hermitian C ρ.matrix ρ.positive.isHermitian.eq)]

theorem actual_pauli_coefficient (ρ : Density (Basis W)) (p : Pauli W)
    (hp:p.matrixᴴ=p.matrix) (hn:p.binary≠0) :
    observableSquaredMoment ρ p.matrix=
      ((Fintype.card (Basis W) : ℝ)*purity ρ-1)/
        ((Fintype.card (Basis W) : ℝ)^2-1) := by
  have h := complex_actual_pauli_coefficient ρ.matrix p hp hn
  have hpur : Matrix.trace (ρ.matrix*ρ.matrix)=(purity ρ : ℂ) :=
    (hermitian_trace_product_real _ _ ρ.positive.isHermitian.eq ρ.positive.isHermitian.eq).symm
  rw [← observableSquaredMoment_cast ρ p.matrix hp,ρ.trace_one,hpur] at h
  norm_num only [one_pow] at h
  exact_mod_cast h

#print axioms pauliCoordinates_binary
#print axioms pauliCoordinates_nonzero
#print axioms complex_actual_pauli_coefficient
#print axioms observableSquaredMoment_cast
#print axioms actual_pauli_coefficient
end SixBirdsBH.Limits.UniformPurity
