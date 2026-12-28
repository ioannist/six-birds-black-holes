import SixBirdsBH.Decoding.Noisy.NoisySource
import SixBirdsBH.Decoding.Noisy.PhaseNoiseLaw
import SixBirdsBH.Decoding.Noisy.CodeReturn

/-! Original unprepared C1 noisy-source recovery. The actual full complex source mixture, complete Kraus Frobenius budget and diagonal parallelogram identity prove the exact optimum; the literal empty native circuit attains it. Authored by Control, independently Source-reviewed by Tightness.
Working source SHA256 06ecae4e0562de5d4bed9794554545526b277be02f42e8183cb6f46f08f7443e. -/
noncomputable section
set_option maxHeartbeats 2000000
open scoped BigOperators Matrix Kronecker
namespace SixBirdsBH.Decoding.Noisy.C1Return
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Decoding
open SixBirdsBH.Research.WeakNoisyOriginal SixBirdsBH.Research.PhaseNoiseOptimality
open SixBirdsBH.Decoding.Counting.Fidelity SixBirdsBH.Adequacy

variable {K : Type*} [Fintype K]

private theorem normSq_plus_minus (a b : ℂ) :
    Complex.normSq (a+b)+Complex.normSq (a-b)=
      2*(Complex.normSq a+Complex.normSq b) := by
  simp only [Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im]
  ring

/-- The two actual orthogonal Bell error inputs share one COMPLETE Kraus
budget, without a rank restriction or a supplied norm bound. -/
theorem unprepared_two_phase_sum_le_one (M : KrausFamily Qubit Qubit K) :
    oneBellFidelity ((M.withReference Qubit).apply (oneEncodedBell [])) +
      oneBellFidelity ((M.withReference Qubit).apply (oneEncodedBell [.z])) ≤ 1 := by
  have hpair (k : K) :
      Complex.normSq (Matrix.trace (M.op k*oneWordMatrix [])) +
        Complex.normSq (Matrix.trace (M.op k*oneWordMatrix [.z])) ≤
          2*frobeniusSq (M.op k) := by
    simp only [oneWordMatrix,Matrix.one_mul,Matrix.mul_one,OneGate.matrix]
    have ht : Matrix.trace (M.op k)=(M.op k) 0 0+(M.op k) 1 1 := by
      simp [Matrix.trace,Fin.sum_univ_succ,Qubit]
    have hz : Matrix.trace (M.op k*zMatrix)=(M.op k) 0 0-(M.op k) 1 1 := by
      simp [Matrix.trace,Matrix.mul_apply,zMatrix,Fin.sum_univ_succ,Qubit,sub_eq_add_neg]
    have hn : frobeniusSq (M.op k)=
        Complex.normSq ((M.op k) 0 0)+Complex.normSq ((M.op k) 0 1)+
        Complex.normSq ((M.op k) 1 0)+Complex.normSq ((M.op k) 1 1) := by
      simp [frobeniusSq,Fin.sum_univ_succ,Qubit,add_assoc]
    rw [ht,hz,hn,normSq_plus_minus]
    linarith [Complex.normSq_nonneg ((M.op k) 0 1),Complex.normSq_nonneg ((M.op k) 1 0)]
  have hs := Finset.sum_le_sum (fun k (_ : k ∈ Finset.univ)=>hpair k)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,kraus_frobenius_sum M] at hs
  rw [encoded_bell_channel_trace,encoded_bell_channel_trace]
  linarith

private theorem actual_channel_decomposition (M : KrausFamily Qubit Qubit K) :
    oneBellFidelity ((M.withReference Qubit).apply (qubitInput false)) =
      noisyQ*oneBellFidelity ((M.withReference Qubit).apply (oneEncodedBell [])) +
        noisyP*oneBellFidelity ((M.withReference Qubit).apply (oneEncodedBell [.z])) := by
  change (Matrix.trace ((bellDensity Qubit).matrix *
    krausMap (M.withReference Qubit).op (qubitInput false).matrix)).re = _
  rw [noisy_early_mixture]
  simp only [noisyPreparation,Bool.false_eq_true,if_false,List.nil_append]
  rw [krausMap_add,krausMap_smul,krausMap_smul,Matrix.mul_add,
    Matrix.mul_smul,Matrix.mul_smul,Matrix.trace_add,Matrix.trace_smul,Matrix.trace_smul]
  simp only [Complex.add_re,smul_eq_mul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero,oneBellFidelity,KrausFamily.apply]

/-- Identity fidelity is the actual noisy optimum candidate, not an assumed
score or an input-mixture field. The erroneous phase branch is orthogonal. -/
theorem actual_identity_fidelity : oneBellFidelity (qubitInput false)=noisyQ := by
  have hbell : oneEncodedBell []=bellDensity Qubit := by
    exact oneRun_nil (bellDensity Qubit)
  have hz : oneBellFidelity (oneEncodedBell [.z])=0 := by
    norm_num [oneBellFidelity,Matrix.trace,Matrix.mul_apply,Fintype.sum_prod_type,
      Fin.sum_univ_succ,Qubit,oneEncodedBell_entry,bell_density_entry,
      oneWordMatrix,OneGate.matrix,zMatrix,Matrix.one_apply]
  have h := actual_channel_decomposition (oneWordChannel [])
  change oneBellFidelity (oneRun [] (qubitInput false)) =
    noisyQ*oneBellFidelity (oneRun [] (oneEncodedBell []))+
      noisyP*oneBellFidelity (oneRun [] (oneEncodedBell [.z])) at h
  simpa only [oneRun_nil,hbell,hz,bell_fidelity_one,mul_one,mul_zero,add_zero] using h

private theorem majority : 0≤noisyP ∧ noisyP≤noisyQ ∧ noisyQ+noisyP=1 := by
  refine ⟨le_of_lt noisy_weights_probability.2.1,?_,noisy_weights_probability.2.2⟩
  have hn := Real.sqrt_nonneg (2 : ℝ)
  dsimp [noisyQ,noisyP]
  linarith

/-- Every complete local channel on the original emitted diary has score at
most cos²(π/8), including arbitrary finite ancilla/Kraus mechanisms. -/
theorem every_channel_le (M : KrausFamily Qubit Qubit K) :
    oneBellFidelity ((M.withReference Qubit).apply (qubitInput false))≤noisyQ := by
  have hs := unprepared_two_phase_sum_le_one M
  have hu := pure_fidelity_upper (bellDensity Qubit)
    ((M.withReference Qubit).apply (oneEncodedBell [])) ⟨_,rfl⟩
  change oneBellFidelity ((M.withReference Qubit).apply (oneEncodedBell []))≤1 at hu
  have ha := mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr majority.2.1)
  have hb := mul_le_mul_of_nonneg_left hs majority.1
  rw [actual_channel_decomposition]
  nlinarith

/-- Exact attained all-channel optimum on the derived actual C.1 cut1 state.
The existing noisy_weight_cos_square identifies noisyQ with cos²(π/8). -/
theorem actual_optimum :
    (∀ (K : Type*) [Fintype K] (M : KrausFamily Qubit Qubit K),
      oneBellFidelity ((M.withReference Qubit).apply (qubitInput false))≤noisyQ) ∧
      oneBellFidelity (oneRun [] (qubitInput false))=noisyQ := by
  refine ⟨fun K _ M=>every_channel_le M,?_⟩
  rw [oneRun_nil,actual_identity_fidelity]

/-- Exact quantum recovery is impossible at this clock, at any channel cost. -/
theorem no_exact_channel (M : KrausFamily Qubit Qubit K) :
    (M.withReference Qubit).apply (qubitInput false)≠bellDensity Qubit := by
  intro h
  have hu := every_channel_le M
  rw [h,bell_fidelity_one] at hu
  linarith [noisy_weights_probability.2.1,noisy_weights_probability.2.2]

/-- Empty word, original physical output, zero fresh ancillas at EVERY cap. -/
def identityCode (cap : ℕ) : QuantumCode Unit Unit cap 0 :=
  ⟨⟨⟨0,by omega⟩,⟨[],(mem_multiBoundedWords _ _).mpr (by simp [multiDepth])⟩,
    {()},fun _=>()⟩,singletonWireEquiv ()⟩

/-- The actual zero-gate native witness attains the all-channel optimum.
No input/output Hilbert-space permutation is substituted for the Unit chart. -/
theorem identity_code_return (cap : ℕ) :
    quantumCodeRun (identityCode cap) (unitInput false)=unitInput false ∧
      quantumBellFidelity (quantumCodeRun (identityCode cap) (unitInput false))=noisyQ := by
  have he : quantumCodeRun (identityCode cap) (unitInput false)=unitInput false := by
    change singletonQuantumOutput 0 () (unitInput false)=unitInput false
    exact singleton_no_ancilla_output _
  refine ⟨he,?_⟩
  rw [he,unit_bell_fidelity_chart,unitInput_qubit_return]
  exact actual_identity_fidelity

theorem identity_code_bill (cap : ℕ) :
    (identityCode cap).1.1.val=0 ∧
      multiGateDepth (identityCode cap).1.2.1.val=0 ∧
      multiMeasurementRounds (identityCode cap).1.2.1.val=0 ∧
      multiDepth (identityCode cap).1.2.1.val=0 ∧
      (identityCode cap).1.2.2.1={()} :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

end SixBirdsBH.Decoding.Noisy.C1Return
