import SixBirdsBH.Instruments.Projective

noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder
namespace SixBirdsBH.Instruments
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
variable {I J Ω Ψ : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype Ω] [DecidableEq Ω] [Fintype Ψ] [DecidableEq Ψ]

def leftPOVM (M : FinitePOVM I Ω) : FinitePOVM (I × J) Ω where
  effect ω := M.effect ω ⊗ₖ (1 : CMatrix J J)
  positive ω := (M.positive ω).kronecker Matrix.PosSemidef.one
  complete := by
    ext ⟨i,a⟩ ⟨j,b⟩
    have h := congrArg (fun P : CMatrix I I => P i j) M.complete
    by_cases hij : i=j <;> by_cases hab : a=b <;>
      simpa [Matrix.sum_apply,Matrix.kronecker_apply,Finset.sum_mul,Prod.mk.injEq,
        Matrix.one_apply,ite_mul,mul_ite,hij,hab] using congrArg (fun z : ℂ => z*(1 : CMatrix J J) a b) h

def rightPOVM (N : FinitePOVM J Ψ) : FinitePOVM (I × J) Ψ where
  effect ψ := (1 : CMatrix I I) ⊗ₖ N.effect ψ
  positive ψ := Matrix.PosSemidef.one.kronecker (N.positive ψ)
  complete := by
    ext ⟨i,a⟩ ⟨j,b⟩
    have h := congrArg (fun P : CMatrix J J => P a b) N.complete
    by_cases hij : i=j <;> by_cases hab : a=b <;>
      simpa [Matrix.sum_apply,Matrix.kronecker_apply,Finset.mul_sum,Prod.mk.injEq,
        Matrix.one_apply,ite_mul,mul_ite,hij,hab] using congrArg (fun z : ℂ => (1 : CMatrix I I) i j*z) h

theorem leftPOVM_projective (M : FinitePOVM I Ω) (h : ∀ ω,M.effect ω*M.effect ω=M.effect ω) (ω : Ω) :
    (leftPOVM (J:=J) M).effect ω*(leftPOVM M).effect ω=(leftPOVM M).effect ω := by
  change (M.effect ω ⊗ₖ (1 : CMatrix J J))*(M.effect ω ⊗ₖ 1)=_
  rw [← Matrix.mul_kronecker_mul,h ω,Matrix.one_mul]
  rfl

theorem rightPOVM_projective (N : FinitePOVM J Ψ) (h : ∀ ψ,N.effect ψ*N.effect ψ=N.effect ψ) (ψ : Ψ) :
    (rightPOVM (I:=I) N).effect ψ*(rightPOVM N).effect ψ=(rightPOVM N).effect ψ := by
  change ((1 : CMatrix I I) ⊗ₖ N.effect ψ)*(1 ⊗ₖ N.effect ψ)=_
  rw [← Matrix.mul_kronecker_mul,h ψ,Matrix.one_mul]
  rfl

/-- Disjoint local projective tests have a constructed compatible joint
instrument. This algebraic compatibility is not an implementation cost bound. -/
theorem disjoint_effects_commute (M : FinitePOVM I Ω) (N : FinitePOVM J Ψ) (ω : Ω) (ψ : Ψ) :
    Commute ((leftPOVM (J:=J) M).effect ω) ((rightPOVM (I:=I) N).effect ψ) := by
  change (M.effect ω ⊗ₖ (1 : CMatrix J J))*((1 : CMatrix I I) ⊗ₖ N.effect ψ)=
    ((1 : CMatrix I I) ⊗ₖ N.effect ψ)*(M.effect ω ⊗ₖ (1 : CMatrix J J))
  rw [← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul]
  simp

theorem disjoint_joint_branch (M : FinitePOVM I Ω) (N : FinitePOVM J Ψ)
    (hM : ∀ ω,M.effect ω*M.effect ω=M.effect ω) (hN : ∀ ψ,N.effect ψ*N.effect ψ=N.effect ψ)
    (ω : Ω) (ψ : Ψ) (P : CMatrix (I × J) (I × J)) :
    ((luders (leftPOVM M) (leftPOVM_projective M hM)).comp
      (luders (rightPOVM N) (rightPOVM_projective N hN))).branch (ω,ψ) P=
        (M.effect ω ⊗ₖ N.effect ψ)*P*(M.effect ω ⊗ₖ N.effect ψ) := by
  rw [Instrument.comp_branch,luders_branch,luders_branch]
  change ((1 : CMatrix I I) ⊗ₖ N.effect ψ)*
    ((M.effect ω ⊗ₖ (1 : CMatrix J J))*P*(M.effect ω ⊗ₖ 1))*
      ((1 : CMatrix I I) ⊗ₖ N.effect ψ)=_
  calc
    _=(((1 : CMatrix I I) ⊗ₖ N.effect ψ)*(M.effect ω ⊗ₖ (1 : CMatrix J J)))*P*
      ((M.effect ω ⊗ₖ 1)*((1 : CMatrix I I) ⊗ₖ N.effect ψ)) := by noncomm_ring
    _=_ := by rw [← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul]; simp

end SixBirdsBH.Instruments
