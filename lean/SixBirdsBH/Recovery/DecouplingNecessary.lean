import SixBirdsBH.Recovery.DecouplingReturn
import SixBirdsBH.Recovery.ResponseObstruction

noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsBH.Recovery
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Prediction

namespace KrausFamily
variable {I O K : Type*} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O] [Fintype K]

def stinespringMatrix (M : KrausFamily I O K) : CMatrix (K × O) I := fun p a => M.op p.1 p.2 a

theorem stinespring_isometry (M : KrausFamily I O K) :
    (M.stinespringMatrix)ᴴ*M.stinespringMatrix=1 := by
  ext a b
  have h := congrArg (fun P : CMatrix I I => P a b) M.complete
  simpa [stinespringMatrix,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.sum_apply,
    Fintype.sum_prod_type] using h

theorem inner_preserved (M : KrausFamily I O K) (u v : I → ℂ) :
    (∑ k,∑ o,(∑ a,M.op k o a*u a)*star (∑ b,M.op k o b*v b))=
      ∑ a,u a*star (v a) := by
  calc
    _ = star (M.stinespringMatrix *ᵥ v) ⬝ᵥ (M.stinespringMatrix *ᵥ u) := by
      simp [dotProduct,Matrix.mulVec,stinespringMatrix,Fintype.sum_prod_type,mul_comm]
    _ = star v ⬝ᵥ u := by
      rw [Matrix.star_mulVec,Matrix.dotProduct_mulVec,Matrix.vecMul_vecMul,M.stinespring_isometry,Matrix.vecMul_one]
    _ = _ := by simp [dotProduct,mul_comm]
end KrausFamily

variable {R A C : Type*} [Fintype R] [DecidableEq R] [Nonempty R]
  [Fintype A] [DecidableEq A] [Fintype C] [DecidableEq C]

def decodedAmplitude {K : Type*} [Fintype K] (M : KrausFamily A R K)
    (ψ : R → A → C → ℂ) : CMatrix (R × R) (K × C) :=
  fun ro kc => ∑ a,M.op kc.1 ro.2 a*ψ ro.1 a kc.2

theorem decodedAmplitude_gram {K : Type*} [Fintype K] (M : KrausFamily A R K)
    (ρ : Density (R × (A × C))) (ψ : R → A → C → ℂ)
    (hp : ρ.matrix=Matrix.vecMulVec (fun p => ψ p.1 p.2.1 p.2.2) (star (fun p => ψ p.1 p.2.1 p.2.2))) :
    decodedAmplitude M ψ*(decodedAmplitude M ψ)ᴴ=
      ((M.withReference R).apply (referenceAccess ρ)).matrix := by
  ext ⟨r,o⟩ ⟨s,p⟩
  rw [M.pure_input_entry ρ ψ hp]
  simp [decodedAmplitude,Matrix.mul_apply,Matrix.conjTranspose_apply,Fintype.sum_prod_type]

theorem bell_projection_rows {J : Type*} [Fintype J] (T : CMatrix (R × R) J)
    (hT : T*Tᴴ=(bellDensity R).matrix) :
    ∃ ξ : J → ℂ,∀ (r o : R) (j : J),T (r,o) j=if r=o then ξ j else 0 := by
  have hid : (bellDensity R).matrix*(bellDensity R).matrix=(bellDensity R).matrix :=
    (show HasPureKet (bellDensity R) from ⟨_,rfl⟩).idempotent
  have hz : (1-(bellDensity R).matrix)*T=0 := by
    apply (Matrix.mul_self_mul_conjTranspose_eq_zero T (1-(bellDensity R).matrix)).mp
    rw [hT,Matrix.sub_mul,Matrix.one_mul,hid,sub_self]
  have he : T=(bellDensity R).matrix*T := by
    rw [Matrix.sub_mul,Matrix.one_mul] at hz
    exact sub_eq_zero.mp hz
  refine ⟨fun j => (Fintype.card R : ℂ)⁻¹*∑ s,T (s,s) j,?_⟩
  intro r o j
  have hh := congrArg (fun U : CMatrix (R × R) J => U (r,o) j) he
  dsimp only at hh
  rw [Matrix.mul_apply,Fintype.sum_prod_type] at hh
  simp_rw [bell_density_entry] at hh
  by_cases hr : r=o
  · simpa [hr,ite_and,ite_mul,← Finset.mul_sum] using hh
  · simpa [hr] using hh

/-- Recovery of the whole Bell state forces decoupling from the entire
untouched complement. This direction does not assume flatness or Clifford. -/
theorem pure_recovery_implies_decoupled (ρ : Density (R × (A × C)))
    (ψ : R → A → C → ℂ)
    (hp : ρ.matrix=Matrix.vecMulVec (fun p => ψ p.1 p.2.1 p.2.2) (star (fun p => ψ p.1 p.2.1 p.2.2)))
    (hr : CoherentRecovery (referenceAccess ρ)) : Decoupled ρ := by
  classical
  obtain ⟨k,M,hM⟩ := hr
  have hgram : decodedAmplitude M ψ*(decodedAmplitude M ψ)ᴴ=(bellDensity R).matrix := by
    rw [decodedAmplitude_gram M ρ ψ hp,hM]
  obtain ⟨ξ,hξ⟩ := bell_projection_rows (decodedAmplitude M ψ) hgram
  let z : C → C → ℂ := fun c d => ∑ l,ξ (l,c)*star (ξ (l,d))
  have hrc (r s : R) (c d : C) :
      (complementJoint ρ).matrix (r,c) (s,d)=if r=s then z c d else 0 := by
    rw [complementJoint_entry ρ ψ hp]
    rw [← M.inner_preserved (fun a => ψ r a c) (fun b => ψ s b d)]
    change (∑ l,∑ o,decodedAmplitude M ψ (r,o) (l,c)*star (decodedAmplitude M ψ (s,o) (l,d)))= _
    simp_rw [hξ]
    by_cases hrs : r=s
    · subst s
      simp [z,ite_mul,mul_ite]
    · have hterm (l : Fin k) (o : R) :
          (if r=o then ξ (l,c) else 0)*star (if s=o then ξ (l,d) else 0)=0 := by
        by_cases hro : r=o <;> by_cases hso : s=o <;> simp_all
      simp only [hterm,Finset.sum_const_zero,if_neg hrs]
  let σ : Density C := ((complementJoint ρ).reindex (Equiv.prodComm R C)).marginalRight
  have hs (c d : C) : σ.matrix c d=(Fintype.card R : ℂ)*z c d := by
    change (∑ r,(complementJoint ρ).matrix (r,c) (r,d))= _
    simp [hrc]
  refine ⟨σ,?_⟩
  apply density_ext
  ext ⟨r,c⟩ ⟨s,d⟩
  rw [hrc]
  have hn : (Fintype.card R : ℂ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  by_cases hrs : r=s <;>
    simp [Density.tensor,Matrix.kronecker_apply,maximallyMixed,Matrix.diagonal_apply,hrs,hs,hn]

variable {D F Z : Type*} {n : ℕ} [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]
  [Fintype Z] [DecidableEq Z] {order : ClassicalWires D F Z ≃ Fin n}

theorem coherent_schedule_decoupled_iff_recovery (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) :
    Decoupled (coherentScheduleState S c J) ↔
      CoherentRecovery (referenceAccess (coherentScheduleState S c J)) := by
  classical
  constructor
  · exact coherent_schedule_recovers_of_decoupled S c J
  · intro hr
    obtain ⟨v,hv⟩ := coherentScheduleState_pure S c J
    exact pure_recovery_implies_decoupled _ (fun r a t => v (r,(a,t))) hv hr

end SixBirdsBH.Recovery
