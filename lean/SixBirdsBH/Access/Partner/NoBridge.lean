import SixBirdsBH.Access.MonogamyMarginals
import SixBirdsBH.Instruments.MatchedRecords

/-! Canonical source-restricted NO support theorem. Author /root/control_memory_return.
Root checked the constructive source factorization and proof elaboration.
Exact rank-two NO support and early-marginal domination. The fixed source is
formation A=I/2 independently tensor Bell_BC, in the AB,C chart. No all-input
Bell correctness is imposed on its refinements. The coarse full PHYSICAL
branch must equal F rho F; matching outcome probabilities alone is insufficient.
Original encoded-CD/native/cost adapters remain separate. No E_F statement. -/
noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder
namespace SixBirdsBH.P3SourceRestrictedNoBridge
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
  SixBirdsBH.Instruments SixBirdsBH.Access

abbrev ABC := (Qubit × Qubit) × Qubit

def traceAB (P : CMatrix ABC ABC) : CMatrix Qubit Qubit :=
  fun c d=>∑ ab : Qubit × Qubit,P (ab,c) (ab,d)

/-- Rational scaled embedding: sqrt(2) F(|i>_A tensor Bell_BC).
No square root or chosen unknown source block is used in its definition. -/
def V0 : CMatrix ABC Qubit := fun p i=>
  (if p.1.1=i ∧ p.1.2=p.2 then 1 else 0)-
    (1/2:ℂ)*(if p.1.1=p.1.2 ∧ p.2=i then 1 else 0)

def noProjector : CMatrix ABC ABC :=
  1-((bellDensity Qubit).matrix ⊗ₖ (1 : CMatrix Qubit Qubit))
def source : Density ABC :=
  ((maximallyMixed Qubit).tensor (bellDensity Qubit)).reindex
    (Equiv.prodAssoc Qubit Qubit Qubit).symm
def coarseNo : CMatrix ABC ABC := noProjector*source.matrix*noProjector
def rangeProjector : CMatrix ABC ABC := (2/3:ℂ) • (V0*V0ᴴ)

theorem V0_gram : V0ᴴ*V0=(3/2:ℂ) • (1 : CMatrix Qubit Qubit) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [V0,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.smul_apply,
      Matrix.one_apply,Fintype.sum_prod_type,Fin.sum_univ_succ,Qubit]
    <;> norm_num [starRingEnd_apply]

private def sourceEmbedding : CMatrix ABC Qubit :=
  fun p i => if p.1.1=i ∧ p.1.2=p.2 then 1 else 0

private theorem source_gram : source.matrix=(1/4:ℂ) •
    (sourceEmbedding*sourceEmbeddingᴴ) := by
  ext ⟨⟨a,b⟩,c⟩ ⟨⟨d,e⟩,f⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    fin_cases d <;> fin_cases e <;> fin_cases f <;>
    norm_num [source,Density.reindex,Density.tensor,maximallyMixed,
      Matrix.diagonal_apply,bell_density_entry,sourceEmbedding,Matrix.mul_apply,
      Matrix.conjTranspose_apply,Matrix.kronecker_apply,Matrix.smul_apply,
      Fintype.sum_prod_type,Fin.sum_univ_succ,Qubit,starRingEnd_apply]

private theorem no_source_embedding : noProjector*sourceEmbedding=V0 := by
  ext ⟨⟨a,b⟩,c⟩ i
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases i <;>
    norm_num [noProjector,sourceEmbedding,V0,bell_density_entry,
      Matrix.mul_apply,Matrix.sub_apply,Matrix.kronecker_apply,Matrix.one_apply,
      Fintype.sum_prod_type,Fin.sum_univ_succ,Qubit,starRingEnd_apply]

/-- Full source/NO output, factored through the actual source embedding. -/
theorem coarseNo_gram : coarseNo=(1/4:ℂ) • (V0*V0ᴴ) := by
  have hF : noProjectorᴴ=noProjector := by
    simp [noProjector,Matrix.conjTranspose_kronecker,(bellDensity Qubit).positive.isHermitian.eq]
  rw [coarseNo,source_gram,Matrix.mul_smul,Matrix.smul_mul]
  congr 1
  calc
    _=(noProjector*sourceEmbedding)*(noProjector*sourceEmbedding)ᴴ := by
      rw [Matrix.conjTranspose_mul,hF]
      simp only [Matrix.mul_assoc]
    _=_ := by rw [no_source_embedding]

/-- Complex off-diagonal units are retained with their original orientation:
E01 maps to -E01/2, rather than to -E10/2. -/
theorem early_marginal_formula (M : CMatrix Qubit Qubit) :
    traceAB (V0*M*V0ᴴ)=Matrix.trace M • (1 : CMatrix Qubit Qubit)-(1/2:ℂ) • M := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [traceAB,V0,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.trace,
      Matrix.one_apply,Matrix.sub_apply,Matrix.smul_apply,Fintype.sum_prod_type,
      Fin.sum_univ_succ,Qubit] <;> ring

theorem encoded_trace (M : CMatrix Qubit Qubit) :
    Matrix.trace (V0*M*V0ᴴ)=(3/2:ℂ)*Matrix.trace M := by
  calc
    _=Matrix.trace (V0ᴴ*(V0*M)) := Matrix.trace_mul_comm _ _
    _=Matrix.trace ((V0ᴴ*V0)*M) := by rw [Matrix.mul_assoc]
    _=_ := by rw [V0_gram,Matrix.smul_mul,Matrix.one_mul,Matrix.trace_smul] <;> rfl

private def spin : CMatrix Qubit Qubit := !![0,-1;1,0]
private theorem qubit_trace_gap (M : CMatrix Qubit Qubit) (hM : M.PosSemidef) :
    (Matrix.trace M • (1 : CMatrix Qubit Qubit)-M).PosSemidef := by
  have he : Matrix.trace M • (1 : CMatrix Qubit Qubit)-M=spin*Mᵀ*spinᴴ := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [spin,Matrix.trace,Matrix.mul_apply,Matrix.conjTranspose_apply,
        Matrix.transpose_apply,Matrix.one_apply,Matrix.smul_apply,Matrix.sub_apply,
        Matrix.vecMul,dotProduct,Fin.sum_univ_succ,Qubit] <;> ring
  rw [he]
  exact hM.transpose.mul_mul_conjTranspose_same spin

private theorem range_hermitian : rangeProjectorᴴ=rangeProjector := by
  simp [rangeProjector,Matrix.conjTranspose_smul,Matrix.conjTranspose_mul]

private theorem range_times_V0 : rangeProjector*V0=V0 := by
  rw [rangeProjector,Matrix.smul_mul,Matrix.mul_assoc,V0_gram,
    Matrix.mul_smul,Matrix.mul_one,smul_smul]
  norm_num

private theorem range_idempotent : rangeProjector*rangeProjector=rangeProjector := by
  change rangeProjector*((2/3:ℂ) • (V0*V0ᴴ))=rangeProjector
  rw [Matrix.mul_smul,← Matrix.mul_assoc,range_times_V0]
  rfl

private theorem coarse_range : coarseNo=(3/8:ℂ) • rangeProjector := by
  rw [coarseNo_gram,rangeProjector,smul_smul]
  norm_num

/-- PSD domination by the actual coarse physical output EARNS the support. -/
theorem fine_no_support (τ : CMatrix ABC ABC) (hτ : τ.PosSemidef)
    (hres : (coarseNo-τ).PosSemidef) : rangeProjector*τ*rangeProjector=τ := by
  let Q : CMatrix ABC ABC := 1-rangeProjector
  have hQ : Qᴴ=Q := by simp [Q,range_hermitian]
  have hzero : Q*coarseNo*Q=0 := by
    rw [coarse_range,Matrix.mul_smul,Matrix.smul_mul]
    have hp : Q*rangeProjector=0 := by
      simp [Q,Matrix.sub_mul,range_idempotent]
    rw [hp,Matrix.zero_mul,smul_zero]
  have ha : (Q*τ*Q).PosSemidef := by
    simpa only [hQ] using hτ.mul_mul_conjTranspose_same Q
  have hn : (-(Q*τ*Q)).PosSemidef := by
    have h := hres.mul_mul_conjTranspose_same Q
    simpa only [hQ,Matrix.mul_sub,Matrix.sub_mul,hzero,zero_sub] using h
  have ht : Matrix.trace (Q*τ*Q)=0 := le_antisymm
    (by
      have h := hn.trace_nonneg
      rw [Matrix.trace_neg] at h
      exact neg_nonneg.mp h)
    ha.trace_nonneg
  have hz : Q*τ*Q=0 := ha.trace_eq_zero_iff.mp ht
  have hl : Q*τ=0 := positive_sandwich_zero τ Q hτ (by rw [hQ]; exact hz)
  have hp : rangeProjector*τ=τ := by
    dsimp only [Q] at hl
    rw [Matrix.sub_mul,Matrix.one_mul] at hl
    exact (sub_eq_zero.mp hl).symm
  have hr : τ*rangeProjector=τ := by
    simpa only [Matrix.conjTranspose_mul,range_hermitian,hτ.isHermitian.eq] using
      congrArg Matrix.conjTranspose hp
  rw [hp,hr]

theorem supported_encoding (τ : CMatrix ABC ABC) (hτ : τ.PosSemidef)
    (hs : rangeProjector*τ*rangeProjector=τ) :
    ∃ M : CMatrix Qubit Qubit,M.PosSemidef ∧ τ=V0*M*V0ᴴ := by
  let M : CMatrix Qubit Qubit := (4/9:ℂ) • (V0ᴴ*τ*V0)
  have hm : M.PosSemidef :=
    (hτ.conjTranspose_mul_mul_same V0).smul (show (0:ℂ)≤4/9 by norm_num [Complex.le_def])
  refine ⟨M,hm,?_⟩
  calc
    τ=rangeProjector*τ*rangeProjector := hs.symm
    _=(4/9:ℂ) • ((V0*V0ᴴ)*τ*(V0*V0ᴴ)) := by
      simp only [rangeProjector,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
      norm_num
    _=V0*M*V0ᴴ := by
      dsimp only [M]
      rw [Matrix.mul_smul,Matrix.smul_mul]
      congr 1
      simp only [Matrix.mul_assoc]

/-- Sharp dimension-two lower bound for every positive supported fine NO
state, including arbitrary intrinsic refinement noise and complex coherence. -/
theorem supported_early_domination (τ : CMatrix ABC ABC) (hτ : τ.PosSemidef)
    (hs : rangeProjector*τ*rangeProjector=τ) :
    (traceAB τ-(Matrix.trace τ/3) • (1 : CMatrix Qubit Qubit)).PosSemidef := by
  obtain ⟨M,hM,rfl⟩ := supported_encoding τ hτ hs
  have he : traceAB (V0*M*V0ᴴ)-
      (Matrix.trace (V0*M*V0ᴴ)/3) • (1 : CMatrix Qubit Qubit)=
      (1/2:ℂ) • (Matrix.trace M • (1 : CMatrix Qubit Qubit)-M) := by
    rw [early_marginal_formula,encoded_trace]
    ext i j
    simp [Matrix.sub_apply,Matrix.smul_apply]
    ring
  rw [he]
  exact (qubit_trace_gap M hM).smul (show (0:ℂ)≤1/2 by norm_num [Complex.le_def])

/-- The actual source-faithful coarse full-output contract supplies hres for
each refinement branch; no all-input sharp Bell effect identity is required. -/
theorem fine_no_early_domination (τ : CMatrix ABC ABC) (hτ : τ.PosSemidef)
    (hres : (coarseNo-τ).PosSemidef) :
    (traceAB τ-(Matrix.trace τ/3) • (1 : CMatrix Qubit Qubit)).PosSemidef :=
  supported_early_domination τ hτ (fine_no_support τ hτ hres)

end SixBirdsBH.P3SourceRestrictedNoBridge
