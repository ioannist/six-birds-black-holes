import SixBirdsBH.Recovery.DecouplingNecessary
import SixBirdsBH.Recovery.MeasurePrepare

/-! Two necessary conditions for actual finite physical recovery.
No Clifford/catalog restriction, recovery sufficiency or decoder cost claim.
Source author self-review only; Root owns compilation and independent review. -/
noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder
namespace SixBirdsBH.Recovery
open SixBirdsQGGR SixBirdsBH.Evaporation

section Quantum
variable {A K : Type*} [Fintype A] [DecidableEq A] [Fintype K] [DecidableEq K]

private def channelDilation (E : KrausFamily Qubit A K) : Density (Qubit × (A × K)) :=
  ((bellDensity Qubit).encode
    ((1 : CMatrix Qubit Qubit) ⊗ₖ E.stinespringMatrix)
    (local_product_isometry _ _ (by simp [IsEncoding]) E.stinespring_isometry)).reindex
      (Equiv.prodCongr (Equiv.refl Qubit) (Equiv.prodComm K A))

private def channelAmplitude (E : KrausFamily Qubit A K) (r : Qubit) (a : A) (i : K) : ℂ :=
  bellCoefficient Qubit * E.op i a r

private theorem qubit_bell_square :
    bellCoefficient Qubit * star (bellCoefficient Qubit)=(1/2 : ℂ) := by
  simpa [Qubit] using bellCoefficient_sq Qubit

private theorem channel_dilation_pure (E : KrausFamily Qubit A K) :
    (channelDilation E).matrix=
      Matrix.vecMulVec (fun p => channelAmplitude E p.1 p.2.1 p.2.2)
        (star (fun p => channelAmplitude E p.1 p.2.1 p.2.2)) := by
  let U : CMatrix (Qubit × (K × A)) (Qubit × Qubit) :=
    (1 : CMatrix Qubit Qubit) ⊗ₖ E.stinespringMatrix
  have hv : U *ᵥ bellKet Qubit=
      fun p : Qubit × (K × A) => bellCoefficient Qubit * E.op p.2.1 p.2.2 p.1 := by
    funext p
    rcases p with ⟨r,i,a⟩
    simp [U,Matrix.mulVec,dotProduct,Matrix.kronecker_apply,Matrix.one_apply,
      Fintype.sum_prod_type,bellKet,KrausFamily.stinespringMatrix,ite_mul,mul_ite,mul_comm]
  have hp : U * Matrix.vecMulVec (bellKet Qubit) (star (bellKet Qubit)) * Uᴴ=
      Matrix.vecMulVec (U *ᵥ bellKet Qubit) (star (U *ᵥ bellKet Qubit)) := by
    rw [Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,Matrix.star_mulVec]
  change (U * Matrix.vecMulVec (bellKet Qubit) (star (bellKet Qubit)) * Uᴴ).submatrix
    (Equiv.prodCongr (Equiv.refl Qubit) (Equiv.prodComm K A)).symm
    (Equiv.prodCongr (Equiv.refl Qubit) (Equiv.prodComm K A)).symm = _
  rw [hp,hv]
  rfl

private theorem channel_amplitude_product (E : KrausFamily Qubit A K)
    (r s : Qubit) (a b : A) (i j : K) :
    channelAmplitude E r a i * star (channelAmplitude E s b j)=
      (1/2 : ℂ) * (E.op i a r * star (E.op j b s)) := by
  unfold channelAmplitude
  rw [star_mul]
  calc
    _ = (bellCoefficient Qubit * star (bellCoefficient Qubit)) *
      (E.op i a r * star (E.op j b s)) := by ring
    _ = _ := by rw [qubit_bell_square]

private theorem channel_dilation_access (E : KrausFamily Qubit A K) :
    referenceAccess (channelDilation E)=
      (E.withReference Qubit).apply (bellDensity Qubit) := by
  apply density_ext
  ext ⟨r,a⟩ ⟨s,b⟩
  rw [referenceAccess_entry _ (channelAmplitude E) (channel_dilation_pure E),
    E.withReference_entry]
  simp_rw [channel_amplitude_product]
  apply Finset.sum_congr rfl
  intro i _
  simp [bell_density_entry,ite_and,ite_mul,mul_ite,Qubit] <;> ring

private theorem channel_dilation_complement (E : KrausFamily Qubit A K)
    (r s : Qubit) (i j : K) :
    (complementJoint (channelDilation E)).matrix (r,i) (s,j)=
      (1/2 : ℂ) * ((E.op j)ᴴ * E.op i) s r := by
  rw [complementJoint_entry _ (channelAmplitude E) (channel_dilation_pure E)]
  simp_rw [channel_amplitude_product]
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  ring

/-- Perfect recovery of the actual complete channel's referenced Bell source
forces every input Gram to be scalar. All inaccessible channel outcomes stay
in K; the complement indices are explicitly transposed before readout. -/
theorem coherent_recovery_gram_scalar (E : KrausFamily Qubit A K)
    (h : CoherentRecovery ((E.withReference Qubit).apply (bellDensity Qubit))) :
    ∀ i j : K, ∃ z : ℂ, (E.op i)ᴴ * E.op j=z • (1 : CMatrix Qubit Qubit) := by
  have hr : CoherentRecovery (referenceAccess (channelDilation E)) := by
    rw [channel_dilation_access]
    exact h
  obtain ⟨σ,hσ⟩ := pure_recovery_implies_decoupled (channelDilation E)
    (channelAmplitude E) (channel_dilation_pure E) hr
  intro i j
  refine ⟨σ.matrix j i,?_⟩
  ext r s
  have hc := congrArg (fun ρ : Density (Qubit × K) => ρ.matrix (s,j) (r,i)) hσ
  dsimp only at hc
  rw [channel_dilation_complement] at hc
  have he : (1/2 : ℂ) * ((E.op i)ᴴ * E.op j) r s=
      (1/2 : ℂ) * (if r=s then σ.matrix j i else 0) := by
    simpa [Density.tensor,Matrix.kronecker_apply,maximallyMixed,Matrix.diagonal_apply,
      Qubit,eq_comm,ite_mul,mul_ite] using hc
  have hg := mul_left_cancel₀ (by norm_num : (1/2 : ℂ)≠0) he
  by_cases hrs : r=s <;>
    simpa [Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,hrs] using hg
end Quantum

section Classical
variable {I Ω : Type*} [Fintype I] [DecidableEq I] [Fintype Ω]

private theorem positive_trace_zero_product (E P : CMatrix I I)
    (hE : E.PosSemidef) (hP : P.PosSemidef) (ht : Matrix.trace (E*P)=0) : E*P=0 := by
  obtain ⟨A,hA⟩ := Matrix.posSemidef_iff_eq_conjTranspose_mul_self.mp hE
  obtain ⟨B,hB⟩ := Matrix.posSemidef_iff_eq_conjTranspose_mul_self.mp hP
  have hAB : A*Bᴴ=0 := by
    apply Matrix.trace_mul_conjTranspose_self_eq_zero_iff.mp
    calc
      _ = Matrix.trace ((A*(Bᴴ*B))*Aᴴ) := by
        congr 1
        rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
        noncomm_ring
      _ = Matrix.trace ((Aᴴ*A)*(Bᴴ*B)) := Matrix.trace_mul_cycle A (Bᴴ*B) Aᴴ
      _ = 0 := by rw [← hA,← hB]; exact ht
  rw [hA,hB]
  calc
    (Aᴴ*A)*(Bᴴ*B)=Aᴴ*(A*Bᴴ)*B := by noncomm_ring
    _ = 0 := by rw [hAB,Matrix.mul_zero,Matrix.zero_mul]

private theorem complementary_effect_positive (M : FinitePOVM I Ω) (ω : Ω) :
    (1-M.effect ω).PosSemidef := by
  classical
  have hs := Finset.add_sum_erase Finset.univ M.effect (Finset.mem_univ ω)
  have he : 1-M.effect ω=∑ i ∈ Finset.univ.erase ω, M.effect i := by
    calc
      1-M.effect ω=(M.effect ω+∑ i ∈ Finset.univ.erase ω,M.effect i)-M.effect ω := by
        rw [hs,M.complete]
      _ = _ := by abel
  rw [he]
  exact Matrix.posSemidef_sum _ (fun i _ => M.positive i)

/-- An arbitrary POVM outcome certain on one density and impossible on the
other forces orthogonal supports. No projectivity, purity, Clifford, catalog
or postselection premise is used. -/
theorem certain_zero_povm_orthogonal (M : FinitePOVM I Ω) (ω : Ω)
    (ρ0 ρ1 : Density I) (h0 : outcomeProbability M ω ρ0=1)
    (h1 : outcomeProbability M ω ρ1=0) : ρ0.matrix*ρ1.matrix=0 := by
  classical
  have ht0 : Matrix.trace (M.effect ω*ρ0.matrix)=1 := by
    rw [trace_effect_real,h0]
    rfl
  have hcomp : Matrix.trace ((1-M.effect ω)*ρ0.matrix)=0 := by
    rw [Matrix.sub_mul,Matrix.one_mul,Matrix.trace_sub,ρ0.trace_one,ht0,sub_self]
  have hc : (1-M.effect ω)*ρ0.matrix=0 :=
    positive_trace_zero_product _ _ (complementary_effect_positive M ω) ρ0.positive hcomp
  have hl : M.effect ω*ρ0.matrix=ρ0.matrix := by
    rw [Matrix.sub_mul,Matrix.one_mul] at hc
    exact (sub_eq_zero.mp hc).symm
  have hr : ρ0.matrix*M.effect ω=ρ0.matrix := by
    have hh := congrArg Matrix.conjTranspose hl
    simpa only [Matrix.conjTranspose_mul,(M.positive ω).isHermitian.eq,
      ρ0.positive.isHermitian.eq] using hh
  have hz : M.effect ω*ρ1.matrix=0 := by
    apply positive_trace_zero_product _ _ (M.positive ω) ρ1.positive
    rw [trace_effect_real,h1]
    rfl
  calc
    ρ0.matrix*ρ1.matrix=(ρ0.matrix*M.effect ω)*ρ1.matrix := by rw [hr]
    _ = 0 := by rw [Matrix.mul_assoc,hz,Matrix.mul_zero]
end Classical

end SixBirdsBH.Recovery
