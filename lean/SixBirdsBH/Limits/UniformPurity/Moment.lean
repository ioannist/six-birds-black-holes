import SixBirdsBH.Limits.UniformPurity.Parseval
import SixBirdsBH.Limits.UniformPurity.Transitive
import SixBirdsBH.Evaporation.FinalChannelSource.Channels

/-! DRAFT ONLY: no compiler receipt yet. Direct physical-channel-law hinge.
No group action record, orbit cardinality, 2-design or moment assumption. -/
noncomputable section
open scoped BigOperators Matrix Kronecker
namespace SixBirdsBH.Limits.UniformPurity
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Access
open SixBirdsBH.Evaporation.GeneratorFaithfulness
open SixBirdsBH.Evaporation.UniformNormalizerChannels
open SixBirdsBH.Evaporation.FinalChannelSource
variable {W : Type*} [Fintype W] [DecidableEq W]

/-- A source-independent observable and an arbitrary complex physical input.
The real density specialization is a later interpretation of this same sum. -/
def squaredMoment (M P : CMatrix (Basis W) (Basis W)) : ℂ :=
  ∑ C : PhysicalNormalizerChannel W,
    ((uniformChannelLaw (W:=W)).mass C : ℂ)*(Matrix.trace (P*C.val M))^2

/-- Reindex actual finite uniform physical channels by the already earned
left-translation bijection. No uniform-word or constant-fiber premise. -/
theorem squaredMoment_left_translation (A : PhysicalNormalizerChannel W)
    (M P : CMatrix (Basis W) (Basis W)) :
    squaredMoment M P=∑ C : PhysicalNormalizerChannel W,
      ((uniformChannelLaw (W:=W)).mass C : ℂ)*
        (Matrix.trace (P*(channelMul A C).val M))^2 := by
  unfold squaredMoment
  simp_rw [uniformChannel_mass]
  exact (Equiv.sum_comp (channelLeftEquiv A)
    (fun C : PhysicalNormalizerChannel W=>
      (((Fintype.card (PhysicalNormalizerChannel W) : ℝ)⁻¹ : ℝ) : ℂ)*
        (Matrix.trace (P*C.val M))^2)).symm

/-- FIRST SOURCE-LAW ENDPOINT: every noncentral signed Hermitian Pauli has
EXACTLY the same squared coefficient average under the owned actual uniform
physical normalizer channel law, for EVERY complex input matrix. -/
theorem noncentral_squared_moment_equal (c : W) (M : CMatrix (Basis W) (Basis W))
    (p q : Pauli W) (hp:p.matrixᴴ=p.matrix) (hq:q.matrixᴴ=q.matrix)
    (hnp:p.binary≠0) (hnq:q.binary≠0) :
    squaredMoment M p.matrix=squaredMoment M q.matrix := by
  obtain ⟨word,hw⟩ := actual_noncentral_transitive c p q hp hq hnp hnq
  let U := cliffordCircuitMatrix word
  let A := normalizerChannel U (cliffordCircuit_isClifford word)
  symm
  rw [squaredMoment_left_translation A]
  unfold squaredMoment
  apply Finset.sum_congr rfl
  intro C _
  have ht : Matrix.trace (q.matrix*(channelMul A C).val M)=
      Matrix.trace (p.matrix*C.val M) := by
    rw [channelMul_apply]
    change Matrix.trace (q.matrix*conjugate U (C.val M))=_
    rw [← hw,← conjugate_mul U (cliffordCircuit_isClifford word).1,
      trace_conjugate U _ (cliffordCircuit_isClifford word).1]
  rw [ht]

#print axioms squaredMoment_left_translation
#print axioms noncentral_squared_moment_equal
end SixBirdsBH.Limits.UniformPurity
