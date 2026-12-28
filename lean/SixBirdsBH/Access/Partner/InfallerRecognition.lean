import SixBirdsBH.Access.Partner.PhysicalF37

/-! Canonical P3.F37 supporting construction. Author /root/control_memory_return.
Proof bodies elaborated by Root; reviewed and checked before adoption.
Actual Bell-FIRST zero-error recovery from a LOCAL infaller outcome and the
fixed exterior full-Z record earns all-input sharp Bell coarsening of that
infaller instrument. The strictly positive original z=(0,0) slice calibrates
ALL four Bell inputs. readBell and N are fixed before the diary input.

This does not identify Bell-FIRST success with original F37 factorization or
recognize the original full admissible class. That physical bridge remains
separate. No successful-decoding condition is made an admission definition. -/
noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder
namespace SixBirdsBH.P3InfallerRecognition
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
  SixBirdsBH.Instruments SixBirdsBH.Decoding SixBirdsBH.Access
open SixBirdsBH.Exploration.PartnerHistory

def bellState (b : BellOutcome) : Density BellOutcome :=
  (basisState b).encode bellBasisUnitary bell_basis_isometry
theorem bellState_matrix (b : BellOutcome) : (bellState b).matrix=bellPOVM.effect b := rfl

variable {O Ω K : Type*} [Fintype O] [DecidableEq O]
  [Fintype Ω] [DecidableEq Ω] [Fintype K]

/-- The actual local rectangular instrument, with CD physically untouched. -/
def localLift (N : Instrument BellOutcome O Ω K) :
    Instrument Quad (O × EarlyZOutcome) Ω K where
  op a k := N.op a k ⊗ₖ (1 : CMatrix EarlyZOutcome EarlyZOutcome)
  complete := by
    simp only [Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul,Matrix.one_mul]
    ext ⟨i,z⟩ ⟨j,w⟩
    simp only [Matrix.sum_apply,Matrix.kronecker_apply]
    simp_rw [← Finset.sum_mul]
    have h := congrArg (fun P : CMatrix BellOutcome BellOutcome=>P i j) N.complete
    simp only [Matrix.sum_apply] at h
    rw [h]
    change ((1 : CMatrix BellOutcome BellOutcome) ⊗ₖ
      (1 : CMatrix EarlyZOutcome EarlyZOutcome)) (i,z) (j,w)=_
    rw [Matrix.one_kronecker_one]

private theorem localLift_tensor_branch (N : Instrument BellOutcome O Ω K)
    (a : Ω) (P : CMatrix BellOutcome BellOutcome)
    (Q : CMatrix EarlyZOutcome EarlyZOutcome) :
    (localLift N).branch a (P ⊗ₖ Q)=(N.branch a P) ⊗ₖ Q := by
  simp only [Instrument.branch,krausMap,localLift,Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one,← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]
  ext ⟨o,z⟩ ⟨p,w⟩
  simp only [Matrix.sum_apply,Matrix.kronecker_apply,Finset.sum_mul]

/-- The disjoint full-Z round and the local infaller Kraus operator commute
even with rectangular output. Thus baseInstrument then localLift is an actual
Bell-FIRST calibration with the prescribed local infaller/exterior records. -/
theorem local_Z_order (N : Instrument BellOutcome O Ω K) (a : Ω) (k : K)
    (z : EarlyZOutcome) :
    ((1 : CMatrix O O) ⊗ₖ (basisState z).matrix)*
        (N.op a k ⊗ₖ (1 : CMatrix EarlyZOutcome EarlyZOutcome))=
      (N.op a k ⊗ₖ (1 : CMatrix EarlyZOutcome EarlyZOutcome))*
        ((1 : CMatrix BellOutcome BellOutcome) ⊗ₖ (basisState z).matrix) := by
  rw [← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul]
  simp

def bellFirstLocal (N : Instrument BellOutcome O Ω K) :=
  baseInstrument.comp (localLift N)

/-- The full post-calibration quantum branch is derived from the ACTUAL
original-source block, including the zero off-diagonal-Z branches. -/
theorem original_calibration_branch (N : Instrument BellOutcome O Ω K)
    (d : Bool) (b : BellOutcome) (z : EarlyZOutcome) (a : Ω) :
    (bellFirstLocal N).branch ((b,z),a) (preparedPhysical d).matrix=
      (if z.1=z.2 then (1/8:ℂ) else 0) •
        ((N.branch a (bellState b).matrix) ⊗ₖ (basisState z).matrix) := by
  rw [bellFirstLocal,Instrument.comp_branch,actual_base_branch,original_base_source_block]
  have hlin (c : ℂ) (P : CMatrix Quad Quad) :
      (localLift N).branch a (c • P)=c • (localLift N).branch a P := by
    simp only [Instrument.branch,krausMap,Matrix.mul_smul,Matrix.smul_mul,Finset.smul_sum]
  rw [hlin]
  change _ • (localLift N).branch a
    (bellPOVM.effect b ⊗ₖ (basisState z).matrix)=_
  rw [localLift_tensor_branch,bellState_matrix]

theorem original_calibration_probability (N : Instrument BellOutcome O Ω K)
    (d : Bool) (b : BellOutcome) (z : EarlyZOutcome) (a : Ω) :
    (bellFirstLocal N).probability ((b,z),a) (preparedPhysical d)=
      (if z.1=z.2 then (1/8:ℝ) else 0)*N.probability a (bellState b) := by
  unfold Instrument.probability
  rw [original_calibration_branch,Matrix.trace_smul,Matrix.trace_kronecker,
    (basisState z).trace_one,mul_one]
  by_cases hz : z.1=z.2 <;> simp [hz,Complex.mul_re]

/-- ALL four Bell states have the SAME strictly positive calibration factor
at the SAME exterior record. There is no conditioning by a zero probability. -/
theorem positive_slice_probability (N : Instrument BellOutcome O Ω K)
    (d : Bool) (b : BellOutcome) (a : Ω) :
    (bellFirstLocal N).probability ((b,((0,0):EarlyZOutcome)),a) (preparedPhysical d)=
      (1/8:ℝ)*N.probability a (bellState b) := by
  rw [original_calibration_probability,if_pos rfl]

private theorem wrong_kraus_zero (N : Instrument BellOutcome O Ω K)
    (a : Ω) (b : BellOutcome) (hp : N.probability a (bellState b)=0) (k : K) :
    N.op a k*bellPOVM.effect b=0 := by
  let B := bellPOVM.effect b
  have hB : Bᴴ=B := (bellPOVM.positive b).isHermitian.eq
  have hBB : B*B=B := bell_povm_projective b
  let T (j : K) := N.op a j*B
  have he (j : K) : T j*(T j)ᴴ=N.op a j*B*(N.op a j)ᴴ := by
    dsimp only [T]
    rw [Matrix.conjTranspose_mul,hB]
    calc
      _=N.op a j*(B*B)*(N.op a j)ᴴ := by simp only [Matrix.mul_assoc]
      _=_ := by rw [hBB]
  have hz : ∑ j,T j*(T j)ᴴ=0 := by
    simp_rw [he]
    exact N.zero_probability_branch a (bellState b) hp
  have ht : (∑ j,Matrix.trace (T j*(T j)ᴴ))=0 := by
    rw [← Matrix.trace_sum,hz,Matrix.trace_zero]
  apply Matrix.trace_mul_conjTranspose_self_eq_zero_iff.mp
  exact (Finset.sum_eq_zero_iff_of_nonneg
    (fun j _=>(Matrix.posSemidef_self_mul_conjTranspose (T j)).trace_nonneg)).mp
      ht k (Finset.mem_univ k)

private theorem basis_mul {I : Type*} [Fintype I] [DecidableEq I] (a b : I) :
    (basisState a).matrix*(basisState b).matrix=
      if a=b then (basisState a).matrix else 0 := by
  by_cases h : a=b
  · subst b
    rw [if_pos rfl]
    exact (basisState_hasPureKet a).idempotent
  · ext i j
    simp [basisState,Density.pure,Matrix.vecMulVec,Matrix.mul_apply,h,eq_comm]

private theorem bell_mul (a b : BellOutcome) :
    bellPOVM.effect a*bellPOVM.effect b=if a=b then bellPOVM.effect a else 0 := by
  change (bellBasisUnitary*(basisState a).matrix*bellBasisUnitaryᴴ)*
    (bellBasisUnitary*(basisState b).matrix*bellBasisUnitaryᴴ)=_
  calc
    _=bellBasisUnitary*((basisState a).matrix*(bellBasisUnitaryᴴ*bellBasisUnitary)*
      (basisState b).matrix)*bellBasisUnitaryᴴ := by noncomm_ring
    _=_ := by
      rw [bell_basis_isometry,Matrix.mul_one,basis_mul]
      split_ifs <;> simp [bellPOVM,rotatePOVM,basisPOVM]

/-- No conclusion about original F37 factorization is used here: hp is the
explicit operational success test for the actual Bell-FIRST experiment. A
single original d suffices, because z00 calibrates the entire Bell basis. -/
theorem bellFirst_success_forces_right_support
    (N : Instrument BellOutcome O Ω K)
    (readBell : Ω × EarlyZOutcome → BellOutcome) (d : Bool)
    (hp : ∀ (b : BellOutcome) (z : EarlyZOutcome) (a : Ω),
      b≠readBell (a,z) →
        (bellFirstLocal N).probability ((b,z),a) (preparedPhysical d)=0) :
    ∀ (a : Ω) (k : K),
      N.op a k=N.op a k*bellPOVM.effect (readBell (a,((0,0):EarlyZOutcome))) := by
  have hwrong (a : Ω) (b : BellOutcome)
      (hb : b≠readBell (a,((0,0):EarlyZOutcome))) :
      N.probability a (bellState b)=0 := by
    have h := hp b (0,0) a hb
    rw [positive_slice_probability] at h
    exact (mul_eq_zero.mp h).resolve_left (by norm_num)
  intro a k
  calc
    _=N.op a k*(∑ b,bellPOVM.effect b) := by rw [bellPOVM.complete,Matrix.mul_one]
    _=∑ b,N.op a k*bellPOVM.effect b := Matrix.mul_sum _ _ _
    _=_ := by
      apply Finset.sum_eq_single (readBell (a,((0,0):EarlyZOutcome)))
      · intro b _ hb
        exact wrong_kraus_zero N a b (hwrong a b hb) k
      · simp

/-- The earned label is g(a)=readBell(a,z00), fixed before the source.
Its all-input grouped Gram effect is EXACTLY the full Bell projector. -/
theorem bellFirst_success_forces_sharp_coarsening
    (N : Instrument BellOutcome O Ω K)
    (readBell : Ω × EarlyZOutcome → BellOutcome) (d : Bool)
    (hp : ∀ (b : BellOutcome) (z : EarlyZOutcome) (a : Ω),
      b≠readBell (a,z) →
        (bellFirstLocal N).probability ((b,z),a) (preparedPhysical d)=0) :
    ∀ b : BellOutcome,
      (∑ a,if readBell (a,((0,0):EarlyZOutcome))=b then
        (∑ k,(N.op a k)ᴴ*N.op a k) else 0)=bellPOVM.effect b := by
  have hs := bellFirst_success_forces_right_support N readBell d hp
  intro b
  let B := bellPOVM.effect b
  have hB : Bᴴ=B := (bellPOVM.positive b).isHermitian.eq
  have hcol (a : Ω) (k : K) : N.op a k*B=
      if readBell (a,((0,0):EarlyZOutcome))=b then N.op a k else 0 := by
    by_cases ha : readBell (a,((0,0):EarlyZOutcome))=b
    · rw [if_pos ha]
      simpa only [B,ha] using (hs a k).symm
    · rw [if_neg ha]
      calc
        _=(N.op a k*bellPOVM.effect (readBell (a,((0,0):EarlyZOutcome))))*B := by rw [← hs a k]
        _=0 := by rw [Matrix.mul_assoc,bell_mul,if_neg ha,Matrix.mul_zero]
  have hgram (a : Ω) (k : K) : B*((N.op a k)ᴴ*N.op a k)*B=
      if readBell (a,((0,0):EarlyZOutcome))=b then (N.op a k)ᴴ*N.op a k else 0 := by
    calc
      _=(N.op a k*B)ᴴ*(N.op a k*B) := by
        rw [Matrix.conjTranspose_mul,hB]
        simp only [Matrix.mul_assoc]
      _=_ := by rw [hcol]; split_ifs <;> simp
  have ht := congrArg (fun P : CMatrix BellOutcome BellOutcome=>B*P*B) N.complete
  have hBB : B*B=B := bell_povm_projective b
  simp only [Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_one,hBB] at ht
  simp_rw [hgram] at ht
  simpa only [Finset.sum_ite_irrel,Finset.sum_const_zero] using ht

end SixBirdsBH.P3InfallerRecognition
