import SixBirdsBH.Evaporation.FrameSynthesis.Return

noncomputable section
open scoped BigOperators Matrix
namespace SixBirdsBH.Evaporation.UniformNormalizerChannels
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
open SixBirdsBH.Decoding.PartialCut SixBirdsBH.Evaporation.GeneratorFaithfulness
open SixBirdsBH.Evaporation.NormalizerFrames SixBirdsBH.Evaporation.FrameSynthesis
variable {W : Type*} [Fintype W] [DecidableEq W]

theorem phase_injective : Function.Injective phase := by
  intro r s h
  have hr := congrArg Complex.re h
  have hi := congrArg Complex.im h
  fin_cases r <;> fin_cases s
  all_goals first | rfl | (norm_num [phase,pow_succ] at hr <;> norm_num [phase,pow_succ] at hi)

/-- Actual matrices determine ALL signed Pauli data, including the i phase.
The empty wire type still has four distinct scalar Pauli matrices. -/
theorem pauli_matrix_injective : Function.Injective (Pauli.matrix (W:=W)) := by
  intro p q h
  obtain ⟨hx,hz⟩ := Pauli.bits_of_matrix_eq p q h
  let t : Pauli W := ⟨0,p.x,p.z⟩
  have ht : t.matrix≠0 := pauli_matrix_nonzero t
  have hp : p.matrix=phase p.phaseIndex • t.matrix := by
    simp [Pauli.matrix,t,phase,smul_smul]
  have hq : q.matrix=phase q.phaseIndex • t.matrix := by
    simp [Pauli.matrix,t,phase,smul_smul,hx,hz]
  rw [hp,hq] at h
  have he : phase p.phaseIndex=phase q.phaseIndex := (smul_left_injective ℂ ht) h
  exact Pauli.ext_labels (phase_injective he) (congrFun hx) (congrFun hz)

/-- Finite syntax, not an assumed finite quotient or an enumerated census. -/
def pauliEncodingEquiv : Pauli W ≃ Fin 4 × ((W→Bool) × (W→Bool)) where
  toFun p := (p.phaseIndex,(p.x,p.z))
  invFun p := ⟨p.1,p.2.1,p.2.2⟩
  left_inv p := by cases p; rfl
  right_inv p := by rcases p with ⟨r,x,z⟩; rfl

/-- Exported as a definition to avoid installing a competing global instance. -/
def pauliFintype : Fintype (Pauli W) := Fintype.ofEquiv _ pauliEncodingEquiv.symm

def SignedFrame (W : Type*) [Fintype W] [DecidableEq W] :=
  {rows : FrameIndex W→Pauli W // ValidSignedFrame rows}

instance signedFrameFintype : Fintype (SignedFrame W) := by
  classical
  letI := pauliFintype (W:=W)
  exact inferInstanceAs (Fintype {rows : FrameIndex W→Pauli W // ValidSignedFrame rows})

instance signedFrameDecidableEq : DecidableEq (SignedFrame W) := Classical.decEq _

theorem canonical_frame_valid : ValidSignedFrame (inputAxis (W:=W)) := by
  apply actual_images_valid_frame 1 (by simp [IsEncoding])
  intro i
  simp [conjugate]

def canonicalSignedFrame : SignedFrame W := ⟨inputAxis,canonical_frame_valid⟩

instance signedFrameNonempty : Nonempty (SignedFrame W) := ⟨canonicalSignedFrame⟩

#print axioms phase_injective
#print axioms pauli_matrix_injective
#print axioms canonical_frame_valid
end SixBirdsBH.Evaporation.UniformNormalizerChannels
