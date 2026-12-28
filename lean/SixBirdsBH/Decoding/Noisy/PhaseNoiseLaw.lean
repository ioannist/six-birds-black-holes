import SixBirdsBH.Decoding.Counting.Fidelity
import SixBirdsBH.Adequacy.QuantumLinear
import SixBirdsBH.Recovery.ChannelComposition
import SixBirdsBH.Recovery.ResponseObstruction
import SixBirdsBH.Decoding.OneWireRecovery
import SixBirdsQGGR.Foundation.Frobenius

/-! Exact optimal recovery for a two-branch H/ZH Bell mixture. All finite complete Kraus decoders obey the majority-weight bound and the literal H decoder attains it. Original physical source applicability requires a full complex matrix return. Historical proof adapted and repaired by Control; independent Source review P3_PHASE_NOISE_LAW_SOURCE_REVIEW_v01.md.
Working source SHA256 4a88172e9c1760400e6f7d28070e2fe157430f3a8eca524d014fa073ba1eb5aa. -/
noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder
namespace SixBirdsBH.Research.PhaseNoiseOptimality
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Decoding
open SixBirdsBH.Adequacy SixBirdsBH.Decoding.Counting.Fidelity

variable {K : Type*} [Fintype K]

/-- Constructed normalized PSD density, including both endpoint mixtures. -/
def phaseMixture (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    Density (Qubit × Qubit) :=
  Density.mix q hq0 hq1 (oneEncodedBell [.h]) (oneEncodedBell [.h,.z])

private theorem normSq_pair_le (a b : ℂ) :
    Complex.normSq (a+b) ≤ 2*(Complex.normSq a+Complex.normSq b) := by
  have hr := sq_nonneg (a.re-b.re)
  have hi := sq_nonneg (a.im-b.im)
  simp only [Complex.normSq_apply,Complex.add_re,Complex.add_im]
  nlinarith

/-- Bell overlap of one Kraus summand is its squared trace amplitude/4.
No normalization of this individual summand is assumed. -/
private theorem bell_summand_trace (A : CMatrix Qubit Qubit) (w : List OneGate) :
    (Matrix.trace ((bellDensity Qubit).matrix *
      (((1 : CMatrix Qubit Qubit) ⊗ₖ A) * (oneEncodedBell w).matrix *
        ((1 : CMatrix Qubit Qubit) ⊗ₖ A)ᴴ))).re =
      (1/4 : ℝ)*Complex.normSq (Matrix.trace (A*oneWordMatrix w)) := by
  norm_num [Matrix.trace,Matrix.mul_apply,Fintype.sum_prod_type,Fin.sum_univ_succ,
    Qubit,Matrix.kronecker_apply,Matrix.one_apply,Matrix.conjTranspose_apply,
    bell_density_entry,oneEncodedBell_entry,Complex.normSq_apply,
    Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,
    Complex.star_def]
  ring

/-- Full original entangled H/ZH states, arbitrary finite complete Kraus map. -/
theorem encoded_bell_channel_trace (M : KrausFamily Qubit Qubit K)
    (w : List OneGate) :
    oneBellFidelity ((M.withReference Qubit).apply (oneEncodedBell w)) =
      (1/4 : ℝ)*∑ k,Complex.normSq (Matrix.trace (M.op k*oneWordMatrix w)) := by
  change (Matrix.trace ((bellDensity Qubit).matrix *
    (∑ k,((1 : CMatrix Qubit Qubit) ⊗ₖ M.op k) *
      (oneEncodedBell w).matrix * ((1 : CMatrix Qubit Qubit) ⊗ₖ M.op k)ᴴ))).re = _
  rw [Matrix.mul_sum,Matrix.trace_sum,Complex.re_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  exact bell_summand_trace (M.op k) w

/-- Derived from complete ordinary trace=2, never a supplied norm budget. -/
theorem kraus_frobenius_sum (M : KrausFamily Qubit Qubit K) :
    ∑ k,frobeniusSq (M.op k) = 2 := by
  simp_rw [frobeniusSq_trace]
  rw [← Complex.re_sum,← Matrix.trace_sum,M.complete]
  norm_num [Matrix.trace,Matrix.one_apply,Fin.sum_univ_succ,Qubit]

/-- The explicit chronological order identity needed by the off-diagonal trace. -/
theorem phase_word_order :
    oneWordMatrix [.h,.z] = oneWordMatrix [.h]*xMatrix := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [oneWordMatrix,OneGate.matrix,SingleClifford.matrix,xMatrix,zMatrix,
      Matrix.mul_apply,Fin.sum_univ_succ]

theorem phase_trace_offdiagonal (A : CMatrix Qubit Qubit) :
    Matrix.trace (A*oneWordMatrix [.h,.z]) =
      (A*oneWordMatrix [.h]) 0 1+(A*oneWordMatrix [.h]) 1 0 := by
  rw [phase_word_order,← Matrix.mul_assoc]
  simp [Matrix.trace,Matrix.mul_apply,Fin.sum_univ_succ,Qubit,xMatrix]

/-- Two orthogonal error branches share one channel's complete Kraus budget. -/
theorem two_phase_fidelity_sum_le_one (M : KrausFamily Qubit Qubit K) :
    oneBellFidelity ((M.withReference Qubit).apply (oneEncodedBell [.h])) +
      oneBellFidelity ((M.withReference Qubit).apply (oneEncodedBell [.h,.z])) ≤ 1 := by
  have hbudget : ∑ k,frobeniusSq (M.op k*oneWordMatrix [.h]) = 2 := by
    have h := kraus_frobenius_sum ((oneWordChannel [.h]).comp M)
    change (∑ k : Unit × K,frobeniusSq (M.op k.2*oneWordMatrix [.h]))=2 at h
    simpa only [Fintype.sum_prod_type,Fintype.sum_unique] using h
  have hpair (k : K) :
      Complex.normSq (Matrix.trace (M.op k*oneWordMatrix [.h])) +
        Complex.normSq (Matrix.trace (M.op k*oneWordMatrix [.h,.z])) ≤
          2*frobeniusSq (M.op k*oneWordMatrix [.h]) := by
    rw [phase_trace_offdiagonal]
    have hdiag := normSq_pair_le ((M.op k*oneWordMatrix [.h]) 0 0)
      ((M.op k*oneWordMatrix [.h]) 1 1)
    have hoff := normSq_pair_le ((M.op k*oneWordMatrix [.h]) 0 1)
      ((M.op k*oneWordMatrix [.h]) 1 0)
    have htrace : Matrix.trace (M.op k*oneWordMatrix [.h]) =
        (M.op k*oneWordMatrix [.h]) 0 0+(M.op k*oneWordMatrix [.h]) 1 1 := by
      simp [Matrix.trace,Fin.sum_univ_succ,Qubit]
    have hnorm : frobeniusSq (M.op k*oneWordMatrix [.h]) =
        Complex.normSq ((M.op k*oneWordMatrix [.h]) 0 0)+
        Complex.normSq ((M.op k*oneWordMatrix [.h]) 0 1)+
        Complex.normSq ((M.op k*oneWordMatrix [.h]) 1 0)+
        Complex.normSq ((M.op k*oneWordMatrix [.h]) 1 1) := by
      simp [frobeniusSq,Fin.sum_univ_succ,Qubit,add_assoc]
    rw [htrace,hnorm]
    linarith [hdiag,hoff]
  have hsum := Finset.sum_le_sum (fun k (_ : k ∈ Finset.univ) => hpair k)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,hbudget] at hsum
  rw [encoded_bell_channel_trace,encoded_bell_channel_trace]
  linarith

theorem phase_mixture_local_fidelity (M : KrausFamily Qubit Qubit K)
    (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    oneBellFidelity ((M.withReference Qubit).apply (phaseMixture q hq0 hq1)) =
      q*oneBellFidelity ((M.withReference Qubit).apply (oneEncodedBell [.h])) +
      (1-q)*oneBellFidelity ((M.withReference Qubit).apply (oneEncodedBell [.h,.z])) := by
  change (Matrix.trace ((bellDensity Qubit).matrix *
    krausMap (M.withReference Qubit).op
      (q • (oneEncodedBell [.h]).matrix + (1-q) • (oneEncodedBell [.h,.z]).matrix))).re = _
  have hsmul (c : ℝ) (P : CMatrix (Qubit × Qubit) (Qubit × Qubit)) :
      krausMap (M.withReference Qubit).op (c • P) =
        c • krausMap (M.withReference Qubit).op P := by
    simpa only [Complex.coe_smul] using
      krausMap_smul (M.withReference Qubit).op (c : ℂ) P
  rw [krausMap_add,hsmul,hsmul,Matrix.mul_add,
    Matrix.mul_smul,Matrix.mul_smul,Matrix.trace_add,Matrix.trace_smul,Matrix.trace_smul]
  simp only [Complex.add_re,Complex.smul_re,smul_eq_mul,
    oneBellFidelity,KrausFamily.apply]

/-- Exact upper bound, including q=p=1/2 and p=0; no desired score premise. -/
theorem phase_mixture_local_bound (M : KrausFamily Qubit Qubit K)
    (q p : ℝ) (hp : 0 ≤ p) (hpq : p ≤ q) (hs : q+p=1) :
    oneBellFidelity ((M.withReference Qubit).apply
      (phaseMixture q (le_trans hp hpq) (by linarith))) ≤ q := by
  have hsum := two_phase_fidelity_sum_le_one M
  have hunit := pure_fidelity_upper (bellDensity Qubit)
    ((M.withReference Qubit).apply (oneEncodedBell [.h])) ⟨_,rfl⟩
  change oneBellFidelity ((M.withReference Qubit).apply (oneEncodedBell [.h])) ≤ 1 at hunit
  have hu := mul_le_mul_of_nonneg_left hunit (sub_nonneg.mpr hpq)
  have hv := mul_le_mul_of_nonneg_left hsum hp
  rw [phase_mixture_local_fidelity]
  nlinarith

/-- The same literal H decoder attains the bound on both full mixture branches. -/
theorem phase_mixture_h_attains (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    oneBellFidelity (oneRun [.h] (phaseMixture q hq0 hq1)) = q := by
  have h0 : oneRun [.h] (oneEncodedBell [.h]) = bellDensity Qubit := by
    simpa only [oneInverseWord,List.reverse_cons,List.reverse_nil,List.nil_append,
      List.map_singleton,OneGate.inverse] using one_inverse_recovery [.h]
  have h1 : oneBellFidelity (oneRun [.h] (oneEncodedBell [.h,.z])) = 0 := by
    rw [oneRun,encoded_bell_channel_trace]
    norm_num [oneWordChannel,isometryFamily,oneWordMatrix,OneGate.matrix,
      SingleClifford.matrix,xMatrix,zMatrix,Matrix.trace,Matrix.mul_apply,
      Fin.sum_univ_succ,Qubit,Complex.normSq_apply]
  change oneBellFidelity (((oneWordChannel [.h]).withReference Qubit).apply
    (phaseMixture q hq0 hq1)) = _
  rw [phase_mixture_local_fidelity]
  change q*oneBellFidelity (oneRun [.h] (oneEncodedBell [.h])) +
    (1-q)*oneBellFidelity (oneRun [.h] (oneEncodedBell [.h,.z])) = q
  rw [h0,bell_fidelity_one,h1]
  ring

/-- Actual-source adapter. The input premise is equality of EVERY complex
matrix entry, not an assumed answer/fidelity or a source surrogate. The physical
host owner must prove it from its original fullRef/E_F source/cut independently. -/
theorem full_matrix_source_return (ρ : Density (Qubit × Qubit))
    (q p : ℝ) (hp : 0 ≤ p) (hpq : p ≤ q) (hs : q+p=1)
    (hρ : ρ.matrix = q • (oneEncodedBell [.h]).matrix + p • (oneEncodedBell [.h,.z]).matrix) :
    (∀ (K : Type*) [Fintype K] (M : KrausFamily Qubit Qubit K),
      oneBellFidelity ((M.withReference Qubit).apply ρ) ≤ q) ∧
      oneBellFidelity (oneRun [.h] ρ) = q := by
  have he : ρ = phaseMixture q (le_trans hp hpq) (by linarith) := by
    apply density_ext
    change ρ.matrix = q • (oneEncodedBell [.h]).matrix +
      (1-q) • (oneEncodedBell [.h,.z]).matrix
    have hp' : p=1-q := by linarith
    simpa only [hp'] using hρ
  rw [he]
  exact ⟨fun K _ M => phase_mixture_local_bound M q p hp hpq hs,
    phase_mixture_h_attains q _ _⟩

end SixBirdsBH.Research.PhaseNoiseOptimality
