import SixBirdsBH.Recovery.QuantumChannel

noncomputable section
open scoped BigOperators Matrix Kronecker
namespace SixBirdsBH.Recovery
open SixBirdsQGGR SixBirdsBH.Evaporation
variable {R A C : Type*} [Fintype R] [DecidableEq R] [Fintype A] [DecidableEq A]
  [Fintype C] [DecidableEq C]

def accessFirst : (R × (A × C)) ≃ (A × (R × C)) where
  toFun p := (p.2.1,(p.1,p.2.2))
  invFun p := (p.2.1,(p.1,p.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

def referenceComplement : (R × (A × C)) ≃ ((R × C) × A) where
  toFun p := ((p.1,p.2.2),p.2.1)
  invFun p := (p.1.1,(p.2,p.1.2))
  left_inv _ := rfl
  right_inv _ := rfl

def referenceAccess (ρ : Density (R × (A × C))) : Density (R × A) :=
  (ρ.reindex (Equiv.prodAssoc R A C).symm).marginalRight

def accessMarginal (ρ : Density (R × (A × C))) : Density A :=
  (ρ.reindex accessFirst).marginalRight

def complementJoint (ρ : Density (R × (A × C))) : Density (R × C) :=
  (ρ.reindex referenceComplement).marginalRight

def Decoupled [Nonempty R] (ρ : Density (R × (A × C))) : Prop :=
  ∃ σ : Density C,complementJoint ρ=(maximallyMixed R).tensor σ

def amplitudeMatrix (ψ : R → A → C → ℂ) : CMatrix A (R × C) := fun a rc => ψ rc.1 a rc.2

theorem accessMarginal_gram (ρ : Density (R × (A × C))) (ψ : R → A → C → ℂ)
    (hp : ρ.matrix=Matrix.vecMulVec (fun p => ψ p.1 p.2.1 p.2.2) (star (fun p => ψ p.1 p.2.1 p.2.2))) :
    (accessMarginal ρ).matrix=amplitudeMatrix ψ*(amplitudeMatrix ψ)ᴴ := by
  ext a b
  simp only [accessMarginal,Density.marginalRight,Density.reindex,partialTraceRight,
    Matrix.submatrix_apply,accessFirst,Equiv.coe_fn_symm_mk,hp,Matrix.vecMulVec_apply,
    Pi.star_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,amplitudeMatrix]

theorem referenceAccess_entry (ρ : Density (R × (A × C))) (ψ : R → A → C → ℂ)
    (hp : ρ.matrix=Matrix.vecMulVec (fun p => ψ p.1 p.2.1 p.2.2) (star (fun p => ψ p.1 p.2.1 p.2.2)))
    (r s : R) (a b : A) :
    (referenceAccess ρ).matrix (r,a) (s,b)=∑ c,ψ r a c*star (ψ s b c) := by
  change (∑ c,ρ.matrix (r,(a,c)) (s,(b,c)))= _
  simp only [hp,Matrix.vecMulVec_apply,Pi.star_apply]

theorem complementJoint_entry (ρ : Density (R × (A × C))) (ψ : R → A → C → ℂ)
    (hp : ρ.matrix=Matrix.vecMulVec (fun p => ψ p.1 p.2.1 p.2.2) (star (fun p => ψ p.1 p.2.1 p.2.2)))
    (r s : R) (c d : C) :
    (complementJoint ρ).matrix (r,c) (s,d)=∑ a,ψ r a c*star (ψ s a d) := by
  change (∑ a,ρ.matrix (r,(a,c)) (s,(a,d)))= _
  simp only [hp,Matrix.vecMulVec_apply,Pi.star_apply]

theorem KrausFamily.pure_input_entry {O K : Type*} [Fintype O] [DecidableEq O] [Fintype K]
    (M : KrausFamily A O K) (ρ : Density (R × (A × C))) (ψ : R → A → C → ℂ)
    (hp : ρ.matrix=Matrix.vecMulVec (fun p => ψ p.1 p.2.1 p.2.2) (star (fun p => ψ p.1 p.2.1 p.2.2)))
    (r s : R) (o p : O) :
    ((M.withReference R).apply (referenceAccess ρ)).matrix (r,o) (s,p)=
      ∑ k,∑ c,(∑ a,M.op k o a*ψ r a c)*star (∑ b,M.op k p b*ψ s b c) := by
  rw [M.withReference_entry]
  simp_rw [referenceAccess_entry ρ ψ hp]
  apply Finset.sum_congr rfl
  intro k _
  have hs (f : A → ℂ) : star (∑ b,f b)=∑ b,star (f b) :=
    map_sum (starRingEnd ℂ) f Finset.univ
  simp only [hs,star_mul,Finset.sum_mul,Finset.mul_sum]
  calc
    _ = ∑ a,∑ c,∑ b,M.op k o a*(ψ r a c*star (ψ s b c))*star (M.op k p b) := by
      apply Finset.sum_congr rfl
      intro a _
      exact Finset.sum_comm
    _ = ∑ c,∑ a,∑ b,M.op k o a*(ψ r a c*star (ψ s b c))*star (M.op k p b) := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro c _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      ring

end SixBirdsBH.Recovery
