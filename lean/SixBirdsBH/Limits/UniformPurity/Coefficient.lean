import SixBirdsBH.Limits.UniformPurity.Moment
import SixBirdsBH.Limits.UniformPurity.Codec

/-! UNCHECKED DRAFT. The common coefficient is DERIVED by summing the actual
uniform-channel means and Parseval, keeping the identity separate. No moment,
codec, orbit coverage, or group-cardinality conclusion is a premise. -/
noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder
namespace SixBirdsBH.Limits.UniformPurity
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Access
open SixBirdsBH.Evaporation.GeneratorFaithfulness
open SixBirdsBH.Evaporation.UniformNormalizerChannels
open SixBirdsBH.Evaporation.FinalChannelSource
variable {W : Type*} [Fintype W] [DecidableEq W]

theorem channel_trace (C : PhysicalNormalizerChannel W) (M : CMatrix (Basis W) (Basis W)) :
    Matrix.trace (C.val M)=Matrix.trace M := by
  have h := congrArg (fun D : PhysicalNormalizerChannel W=>D.val M) (channelWord_channel C)
  change conjugate (cliffordCircuitMatrix (channelWord C)) M=C.val M at h
  rw [← h,trace_conjugate _ _ (cliffordCircuit_isClifford _).1]

theorem channel_square_trace (C : PhysicalNormalizerChannel W) (M : CMatrix (Basis W) (Basis W)) :
    Matrix.trace (C.val M*C.val M)=Matrix.trace (M*M) := by
  have h := congrArg (fun D : PhysicalNormalizerChannel W=>D.val M) (channelWord_channel C)
  change conjugate (cliffordCircuitMatrix (channelWord C)) M=C.val M at h
  rw [← h,trace_square_conjugate _ _ (cliffordCircuit_isClifford _).1]

theorem channel_hermitian (C : PhysicalNormalizerChannel W) (M : CMatrix (Basis W) (Basis W))
    (hM:Mᴴ=M) : (C.val M)ᴴ=C.val M := by
  have h := congrArg (fun D : PhysicalNormalizerChannel W=>D.val M) (channelWord_channel C)
  change conjugate (cliffordCircuitMatrix (channelWord C)) M=C.val M at h
  rw [← h]
  simp only [conjugate,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,hM,
    Matrix.mul_assoc]

theorem tensor_squared_moment_equal (M : CMatrix (Basis W) (Basis W)) (s t : W→Fin 4)
    (hs:s≠fun _=>0) (ht:t≠fun _=>0) :
    squaredMoment M (pauliTensor s)=squaredMoment M (pauliTensor t) := by
  classical
  have hW : Nonempty W := by
    by_contra he
    apply hs
    funext w
    exact (he ⟨w⟩).elim
  let c : W := Classical.choice hW
  rw [← tensorPauli_matrix s,← tensorPauli_matrix t]
  exact noncentral_squared_moment_equal c M _ _
    (tensorPauli_hermitian s) (tensorPauli_hermitian t)
    (tensorPauli_noncentral s hs) (tensorPauli_noncentral t ht)

theorem uniform_channel_complex_total :
    (∑ C : PhysicalNormalizerChannel W,((uniformChannelLaw (W:=W)).mass C : ℂ))=1 := by
  exact_mod_cast (uniformChannelLaw (W:=W)).total

/-- Central identity is evaluated separately, not put in the noncentral orbit. -/
theorem identity_squared_moment (M : CMatrix (Basis W) (Basis W)) :
    squaredMoment M (pauliTensor (fun _ : W=>0))=(Matrix.trace M)^2 := by
  simp only [squaredMoment,pauli_tensor_zero,Matrix.one_mul,channel_trace]
  rw [← Finset.sum_mul,uniform_channel_complex_total,one_mul]

theorem sum_tensor_squared_moments (M : CMatrix (Basis W) (Basis W)) :
    (∑ s : W→Fin 4,squaredMoment M (pauliTensor s))=
      (Fintype.card (Basis W) : ℂ)*Matrix.trace (M*M) := by
  unfold squaredMoment
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum,complex_pauli_parseval,channel_square_trace]
  rw [← Finset.sum_mul,uniform_channel_complex_total,one_mul]

/-- Sum of actual derived moments: one identity and exactly card(labels)-1
identical noncentral contributions. No count of Clifford channels is used. -/
theorem sum_tensor_moments_split (M : CMatrix (Basis W) (Basis W)) (s : W→Fin 4)
    (hs:s≠fun _=>0) :
    (∑ t : W→Fin 4,squaredMoment M (pauliTensor t))=
      ((Fintype.card (W→Fin 4) : ℂ)-1)*squaredMoment M (pauliTensor s)+(Matrix.trace M)^2 := by
  have hpoint (t : W→Fin 4) : squaredMoment M (pauliTensor t)=
      squaredMoment M (pauliTensor s)+
        (if t=(fun _=>0) then (Matrix.trace M)^2-squaredMoment M (pauliTensor s) else 0) := by
    by_cases ht:t=(fun _=>0)
    · subst t
      rw [identity_squared_moment]
      simp only [if_pos rfl,if_true]
      ring
    · rw [tensor_squared_moment_equal M t s ht hs]
      simp [ht]
  calc
    _=(∑ t : W→Fin 4,(squaredMoment M (pauliTensor s)+
        (if t=(fun _=>0) then (Matrix.trace M)^2-squaredMoment M (pauliTensor s) else 0))) := by
      apply Finset.sum_congr rfl
      intro t _
      exact hpoint t
    _=(Fintype.card (W→Fin 4) : ℂ)*squaredMoment M (pauliTensor s)+
        ((Matrix.trace M)^2-squaredMoment M (pauliTensor s)) := by
      simp [Finset.sum_add_distrib]
    _=_ := by ring

/-- Main algebraic source-law return for EVERY complex physical input M.
The only observable guard excludes the identity tensor label. -/
theorem complex_noncentral_coefficient (M : CMatrix (Basis W) (Basis W)) (s : W→Fin 4)
    (hs:s≠fun _=>0) :
    squaredMoment M (pauliTensor s)=
      ((Fintype.card (Basis W) : ℂ)*Matrix.trace (M*M)-(Matrix.trace M)^2)/
        ((Fintype.card (Basis W) : ℂ)^2-1) := by
  classical
  letI : Nontrivial (W→Fin 4) := ⟨⟨s,(fun _=>0),hs⟩⟩
  have hc : Fintype.card (W→Fin 4)≠1 := ne_of_gt Fintype.one_lt_card
  have hd : (Fintype.card (W→Fin 4) : ℂ)-1≠0 := by
    intro he
    apply hc
    have he' : (Fintype.card (W→Fin 4) : ℂ)=1 := sub_eq_zero.mp he
    exact_mod_cast he'
  rw [tensor_label_card,Nat.cast_pow] at hd
  have h := sum_tensor_moments_split M s hs
  rw [sum_tensor_squared_moments,tensor_label_card,Nat.cast_pow] at h
  apply (eq_div_iff hd).2
  linear_combination -h

def densitySquaredMoment (ρ : Density (Basis W)) (s : W→Fin 4) : ℝ :=
  ∑ C : PhysicalNormalizerChannel W,
    (uniformChannelLaw (W:=W)).mass C*(Matrix.trace (pauliTensor s*C.val ρ.matrix)).re^2

theorem densitySquaredMoment_cast (ρ : Density (Basis W)) (s : W→Fin 4) :
    (densitySquaredMoment ρ s : ℂ)=squaredMoment ρ.matrix (pauliTensor s) := by
  unfold densitySquaredMoment squaredMoment
  push_cast
  apply Finset.sum_congr rfl
  intro C _
  rw [hermitian_trace_product_real _ _ (pauli_tensor_hermitian s)
    (channel_hermitian C ρ.matrix ρ.positive.isHermitian.eq)]

/-- DENSITY ENDPOINT: actual uniform physical-channel average of each
nonidentity Hermitian tensor-Pauli squared coefficient; no moment premise. -/
theorem density_noncentral_coefficient (ρ : Density (Basis W)) (s : W→Fin 4)
    (hs:s≠fun _=>0) :
    densitySquaredMoment ρ s=
      ((Fintype.card (Basis W) : ℝ)*purity ρ-1)/
        ((Fintype.card (Basis W) : ℝ)^2-1) := by
  have h := complex_noncentral_coefficient ρ.matrix s hs
  have hp : Matrix.trace (ρ.matrix*ρ.matrix)=(purity ρ : ℂ) := by
    exact (hermitian_trace_product_real _ _ ρ.positive.isHermitian.eq
      ρ.positive.isHermitian.eq).symm
  rw [← densitySquaredMoment_cast,ρ.trace_one,hp] at h
  norm_num only [one_pow] at h
  exact_mod_cast h

#print axioms channel_trace
#print axioms channel_square_trace
#print axioms channel_hermitian
#print axioms tensor_squared_moment_equal
#print axioms identity_squared_moment
#print axioms sum_tensor_squared_moments
#print axioms sum_tensor_moments_split
#print axioms complex_noncentral_coefficient
#print axioms densitySquaredMoment_cast
#print axioms density_noncentral_coefficient
end SixBirdsBH.Limits.UniformPurity
