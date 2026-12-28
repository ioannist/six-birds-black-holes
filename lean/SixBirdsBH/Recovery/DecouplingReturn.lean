import SixBirdsBH.Recovery.FlatRecovery
import SixBirdsBH.Recovery.CoherentSource

noncomputable section
open scoped BigOperators Matrix Kronecker
namespace SixBirdsBH.Recovery
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Prediction
variable {R A C : Type*} [Fintype R] [DecidableEq R] [Nonempty R]
  [Fintype A] [DecidableEq A] [Fintype C] [DecidableEq C]

theorem goodRecovery_decoupled_action (ρ : Density (R × (A × C))) (ψ : R → A → C → ℂ)
    (hp : ρ.matrix=Matrix.vecMulVec (fun p => ψ p.1 p.2.1 p.2.2) (star (fun p => ψ p.1 p.2.1 p.2.2)))
    (α : ℝ) (σ : Density C) (hd : complementJoint ρ=(maximallyMixed R).tensor σ)
    (r s : R) (c t : C) :
    (∑ a,goodRecovery ψ α c s a*ψ r a t)=
      if r=s then inverseSqrt α*(Fintype.card R : ℂ)⁻¹*σ.matrix t c else 0 := by
  rw [goodRecovery_action ρ ψ hp,hd]
  simp [Density.tensor,Matrix.kronecker_apply,maximallyMixed,Matrix.diagonal_apply,
    mul_ite,ite_mul,mul_assoc]

/-- Constructed finite Kraus recovery, under decoupling and the derived
flat-access source law. No recovery channel is supplied as a hypothesis. -/
theorem flat_decoupled_recovers (ρ : Density (R × (A × C))) (ψ : R → A → C → ℂ)
    (hp : ρ.matrix=Matrix.vecMulVec (fun p => ψ p.1 p.2.1 p.2.2) (star (fun p => ψ p.1 p.2.1 p.2.2)))
    (α : ℝ) (hα : 0<α)
    (hf : (accessMarginal ρ).matrix*(accessMarginal ρ).matrix=α • (accessMarginal ρ).matrix)
    (hd : Decoupled ρ) : CoherentRecovery (referenceAccess ρ) := by
  classical
  obtain ⟨σ,hd⟩ := hd
  let r0 : R := Classical.choice inferInstance
  let M := flatRecoveryFamily ρ ψ hp α hα hf r0
  let out := (M.withReference R).apply (referenceAccess ρ)
  let w : C → C → ℂ := fun c t => inverseSqrt α*(Fintype.card R : ℂ)⁻¹*σ.matrix t c
  let z : ℂ := ∑ c,∑ t,w c t*star (w c t)
  have he (r s o p : R) : out.matrix (r,o) (s,p)=if r=o ∧ s=p then z else 0 := by
    rw [show out.matrix (r,o) (s,p)=
      ∑ k,∑ t,(∑ a,M.op k o a*ψ r a t)*star (∑ b,M.op k p b*ψ s b t) from
        M.pure_input_entry ρ ψ hp r s o p]
    rw [Fintype.sum_sum_type]
    change (∑ c : C,∑ t,(∑ a,goodRecovery ψ α c o a*ψ r a t)*
      star (∑ b,goodRecovery ψ α c p b*ψ s b t))+
      (∑ a0 : A,∑ t,(∑ a,unusedRecovery ρ α r0 a0 o a*ψ r a t)*
        star (∑ b,unusedRecovery ρ α r0 a0 p b*ψ s b t))= _
    simp_rw [goodRecovery_decoupled_action ρ ψ hp α σ hd,
      unusedRecovery_action ρ ψ hp α hα hf]
    by_cases hr : r=o <;> by_cases hs : s=p <;> simp [hr,hs,z,w]
  have ht : (Fintype.card R : ℂ)*z=1 := by
    have hh := out.trace_one
    simpa only [Matrix.trace,Matrix.diag,Fintype.sum_prod_type,he,and_self,
      Finset.sum_ite_eq',Finset.sum_ite_eq,Finset.mem_univ,if_true,Finset.sum_const,Finset.card_univ,
      nsmul_eq_mul] using hh
  have hn : (Fintype.card R : ℂ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  have hz : z=(Fintype.card R : ℂ)⁻¹ := by
    calc
      _ = (Fintype.card R : ℂ)⁻¹*((Fintype.card R : ℂ)*z) := by
        rw [← mul_assoc,inv_mul_cancel₀ hn,one_mul]
      _ = _ := by rw [ht,mul_one]
  apply coherent_of_family (referenceAccess ρ) M
  apply density_ext
  ext ⟨r,o⟩ ⟨s,p⟩
  change out.matrix (r,o) (s,p)=(bellDensity R).matrix (r,o) (s,p)
  rw [he,hz]
  by_cases hr : r=o <;> by_cases hs : s=p <;>
    simp [bellDensity,Density.pure,Matrix.vecMulVec,bellKet,hr,hs,bellCoefficient_sq]

variable {D F Z : Type*} {n : ℕ} [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]
  [Fintype Z] [DecidableEq Z] {order : ClassicalWires D F Z ≃ Fin n}

theorem coherent_schedule_recovers_of_decoupled (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (hd : Decoupled (coherentScheduleState S c J)) :
    CoherentRecovery (referenceAccess (coherentScheduleState S c J)) := by
  classical
  obtain ⟨v,hv⟩ := coherentScheduleState_pure S c J
  obtain ⟨α,hα,hflat⟩ := coherentScheduleState_flat S c J
  exact flat_decoupled_recovers _ (fun r a t => v (r,(a,t))) hv α hα hflat hd

end SixBirdsBH.Recovery
