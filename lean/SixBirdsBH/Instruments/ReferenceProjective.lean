import SixBirdsBH.Instruments.Projective

noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder
namespace SixBirdsBH.Instruments
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
variable {R I Ω : Type*} [Fintype R] [DecidableEq R] [Fintype I] [DecidableEq I]
  [Fintype Ω] [DecidableEq Ω]

def localMarginal (ρ : Density (R × I)) : Density I :=
  (ρ.reindex (Equiv.prodComm R I)).marginalRight

def referencePOVM (M : FinitePOVM I Ω) : FinitePOVM (R × I) Ω where
  effect ω := (1 : CMatrix R R) ⊗ₖ M.effect ω
  positive ω := Matrix.PosSemidef.kronecker Matrix.PosSemidef.one (M.positive ω)
  complete := by
    ext ⟨r,i⟩ ⟨s,j⟩
    have hc := congrArg (fun P : CMatrix I I => P i j) M.complete
    simp only [Matrix.sum_apply] at hc
    simp only [Matrix.sum_apply,Matrix.kronecker_apply]
    rw [← Finset.mul_sum,hc]
    by_cases he : r=s <;> simp [Matrix.one_apply,he,Prod.mk.injEq]

theorem reference_povm_projective (M : FinitePOVM I Ω)
    (hM : ∀ ω,M.effect ω*M.effect ω=M.effect ω) (ω : Ω) :
    (referencePOVM (R:=R) M).effect ω*(referencePOVM (R:=R) M).effect ω=
      (referencePOVM (R:=R) M).effect ω := by
  change (1 ⊗ₖ M.effect ω)*(1 ⊗ₖ M.effect ω)=1 ⊗ₖ M.effect ω
  rw [← Matrix.mul_kronecker_mul,Matrix.one_mul,hM]

/-- No product or purity hypothesis: a local outcome probability is unchanged
by adjoining an inaccessible correlated reference/complement. -/
theorem reference_povm_probability (M : FinitePOVM I Ω) (ω : Ω) (ρ : Density (R × I)) :
    outcomeProbability (referencePOVM (R:=R) M) ω ρ=outcomeProbability M ω (localMarginal ρ) := by
  unfold outcomeProbability
  apply congrArg Complex.re
  simp only [referencePOVM,Matrix.trace,Matrix.diag,Matrix.mul_apply,Fintype.sum_prod_type,
    Matrix.kronecker_apply,Matrix.one_apply,ite_mul,zero_mul,one_mul,Finset.sum_ite_eq,
    Finset.mem_univ,if_true,localMarginal,Density.reindex,Density.marginalRight,partialTraceRight,
    Matrix.submatrix_apply,Equiv.prodComm_apply,Finset.mul_sum]
  simp only [Finset.sum_ite_irrel,Finset.sum_const_zero,Finset.sum_ite_eq',Finset.mem_univ,
    if_true,Equiv.prodComm_symm,Equiv.prodComm_apply]
  simp only [Finset.sum_ite_eq,Finset.mem_univ,ite_true,Prod.swap_prod_mk]
  change (∑ r : R,∑ i : I,∑ j : I,M.effect ω i j*ρ.matrix (r,j) (r,i))=
    ∑ i : I,∑ j : I,∑ r : R,M.effect ω i j*ρ.matrix (r,j) (r,i)
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  exact Finset.sum_comm

theorem reference_luders (M : FinitePOVM I Ω) (hM : ∀ ω,M.effect ω*M.effect ω=M.effect ω) :
    (luders M hM).withReference R=
      luders (referencePOVM (R:=R) M) (reference_povm_projective M hM) := rfl

/-- A certain projective local record retains the entire joint density,
including all inaccessible correlations, not merely the selected marginal. -/
theorem reference_certain_recorded (M : FinitePOVM I Ω)
    (hM : ∀ ω,M.effect ω*M.effect ω=M.effect ω) (ω : Ω) (ρ : Density (R × I))
    (hp : ∀ ψ,outcomeProbability M ψ (localMarginal ρ)=if ψ=ω then 1 else 0) :
    ((luders M hM).withReference R).recorded.apply ρ=(basisState ω).tensor ρ := by
  rw [reference_luders]
  apply luders_certain_recorded
  intro ψ
  rw [reference_povm_probability,hp]

/-- Every subsequent physical observation has its original law after a certain
partner record. The record remains a separate retained classical coordinate. -/
theorem reference_certain_continuation {O Ψ K : Type*} [Fintype O] [DecidableEq O]
    [Fintype Ψ] [DecidableEq Ψ] [Fintype K]
    (M : FinitePOVM I Ω) (hM : ∀ ω,M.effect ω*M.effect ω=M.effect ω)
    (ω : Ω) (ρ : Density (R × I))
    (hp : ∀ ψ,outcomeProbability M ψ (localMarginal ρ)=if ψ=ω then 1 else 0)
    (N : Instrument (R × I) O Ψ K) (ψ : Ω) (χ : Ψ) :
    (((luders M hM).withReference R).comp N).probability (ψ,χ) ρ=
      if ψ=ω then N.probability χ ρ else 0 := by
  have hb : ((luders M hM).withReference R).branch ψ ρ.matrix=
      if ψ=ω then ρ.matrix else 0 := by
    ext a b
    have he := congrArg (fun σ : Density (Ω × (R × I)) =>
      σ.matrix (ψ,a) (ψ,b)) (reference_certain_recorded M hM ω ρ hp)
    by_cases hψ : ψ=ω <;>
      simpa [Instrument.recorded_entry,Density.tensor,basisState,Density.pure,Matrix.vecMulVec,
        Matrix.kronecker_apply,hψ] using he
  rw [Instrument.probability,Instrument.comp_branch,hb]
  by_cases he : ψ=ω
  · simp [he,Instrument.probability]
  · simp [he,Instrument.branch,krausMap]

end SixBirdsBH.Instruments
