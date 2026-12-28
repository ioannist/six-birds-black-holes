import SixBirdsBH.Recovery.CoherentCarrier

noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsBH.Recovery
open SixBirdsQGGR SixBirdsBH.Evaporation
variable {R A C : Type*} [Fintype R] [DecidableEq R] [Fintype A] [DecidableEq A]
  [Fintype C] [DecidableEq C]

def accessSupport (ρ : Density (R × (A × C))) (α : ℝ) : CMatrix A A :=
  α⁻¹ • (accessMarginal ρ).matrix

theorem accessSupport_action (ρ : Density (R × (A × C))) (α : ℝ) (hα : 0<α)
    (hf : (accessMarginal ρ).matrix*(accessMarginal ρ).matrix=α • (accessMarginal ρ).matrix) :
    accessSupport ρ α*(accessMarginal ρ).matrix=(accessMarginal ρ).matrix := by
  simp [accessSupport,Matrix.smul_mul,hf,smul_smul,ne_of_gt hα]

theorem accessSupport_square (ρ : Density (R × (A × C))) (α : ℝ) (hα : 0<α)
    (hf : (accessMarginal ρ).matrix*(accessMarginal ρ).matrix=α • (accessMarginal ρ).matrix) :
    accessSupport ρ α*accessSupport ρ α=accessSupport ρ α := by
  simp [accessSupport,Matrix.smul_mul,Matrix.mul_smul,hf,smul_smul,ne_of_gt hα]

theorem accessSupport_adjoint (ρ : Density (R × (A × C))) (α : ℝ) :
    (accessSupport ρ α)ᴴ=accessSupport ρ α := by
  simp [accessSupport,Matrix.conjTranspose_smul,(accessMarginal ρ).positive.isHermitian.eq]

theorem support_complement_gram (ρ : Density (R × (A × C))) (α : ℝ) (hα : 0<α)
    (hf : (accessMarginal ρ).matrix*(accessMarginal ρ).matrix=α • (accessMarginal ρ).matrix) :
    (1-accessSupport ρ α)ᴴ*(1-accessSupport ρ α)=1-accessSupport ρ α := by
  rw [Matrix.conjTranspose_sub,Matrix.conjTranspose_one,accessSupport_adjoint]
  have hs := accessSupport_square ρ α hα hf
  calc
    _ = 1-accessSupport ρ α-accessSupport ρ α+accessSupport ρ α*accessSupport ρ α := by noncomm_ring
    _ = _ := by rw [hs]; noncomm_ring

theorem support_complement_amplitude (ρ : Density (R × (A × C))) (ψ : R → A → C → ℂ)
    (hp : ρ.matrix=Matrix.vecMulVec (fun p => ψ p.1 p.2.1 p.2.2) (star (fun p => ψ p.1 p.2.1 p.2.2)))
    (α : ℝ) (hα : 0<α)
    (hf : (accessMarginal ρ).matrix*(accessMarginal ρ).matrix=α • (accessMarginal ρ).matrix) :
    (1-accessSupport ρ α)*amplitudeMatrix ψ=0 := by
  apply (Matrix.mul_self_mul_conjTranspose_eq_zero (amplitudeMatrix ψ) (1-accessSupport ρ α)).mp
  rw [← accessMarginal_gram ρ ψ hp,Matrix.sub_mul,Matrix.one_mul,accessSupport_action ρ α hα hf,sub_self]

def inverseSqrt (α : ℝ) : ℂ := ((Real.sqrt α : ℝ) : ℂ)⁻¹

theorem inverseSqrt_norm (α : ℝ) (hα : 0<α) :
    star (inverseSqrt α)*inverseSqrt α=((α⁻¹ : ℝ) : ℂ) := by
  simp only [inverseSqrt,map_inv₀,Complex.star_def,Complex.conj_ofReal]
  rw [← mul_inv,← pow_two,← Complex.ofReal_pow,Real.sq_sqrt (le_of_lt hα),Complex.ofReal_inv]

def goodRecovery (ψ : R → A → C → ℂ) (α : ℝ) (c : C) : CMatrix R A :=
  fun r a => inverseSqrt α*star (ψ r a c)

def unusedRecovery (ρ : Density (R × (A × C))) (α : ℝ) (r0 : R) (a0 : A) : CMatrix R A :=
  fun r a => if r=r0 then (1-accessSupport ρ α) a0 a else 0

theorem goodRecovery_complete (ρ : Density (R × (A × C))) (ψ : R → A → C → ℂ)
    (hp : ρ.matrix=Matrix.vecMulVec (fun p => ψ p.1 p.2.1 p.2.2) (star (fun p => ψ p.1 p.2.1 p.2.2)))
    (α : ℝ) (hα : 0<α) :
    ∑ c,(goodRecovery ψ α c)ᴴ*goodRecovery ψ α c=accessSupport ρ α := by
  have ht (r : R) (a b : A) (c : C) :
      star (goodRecovery ψ α c r a)*goodRecovery ψ α c r b=
        ((α⁻¹ : ℝ) : ℂ)*(ψ r a c*star (ψ r b c)) := by
    simp only [goodRecovery,star_mul,star_star]
    calc
      _ = (star (inverseSqrt α)*inverseSqrt α)*(ψ r a c*star (ψ r b c)) := by ring
      _ = _ := by rw [inverseSqrt_norm α hα]
  ext a b
  simp only [Matrix.sum_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,ht]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  rw [accessSupport,accessMarginal_gram ρ ψ hp]
  simp [Matrix.smul_apply,Complex.real_smul,smul_eq_mul,Matrix.mul_apply,
    Matrix.conjTranspose_apply,amplitudeMatrix,Fintype.sum_prod_type]

theorem unusedRecovery_complete (ρ : Density (R × (A × C))) (α : ℝ) (r0 : R) :
    ∑ a,(unusedRecovery ρ α r0 a)ᴴ*unusedRecovery ρ α r0 a=
      (1-accessSupport ρ α)ᴴ*(1-accessSupport ρ α) := by
  ext a b
  simp [unusedRecovery,Matrix.sum_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
    apply_ite,ite_mul,mul_ite,Matrix.one_apply,eq_comm]

def flatRecoveryFamily (ρ : Density (R × (A × C))) (ψ : R → A → C → ℂ)
    (hp : ρ.matrix=Matrix.vecMulVec (fun p => ψ p.1 p.2.1 p.2.2) (star (fun p => ψ p.1 p.2.1 p.2.2)))
    (α : ℝ) (hα : 0<α)
    (hf : (accessMarginal ρ).matrix*(accessMarginal ρ).matrix=α • (accessMarginal ρ).matrix)
    (r0 : R) : KrausFamily A R (C ⊕ A) where
  op := Sum.elim (goodRecovery ψ α) (unusedRecovery ρ α r0)
  complete := by
    simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr]
    rw [goodRecovery_complete ρ ψ hp α hα,unusedRecovery_complete,
      support_complement_gram ρ α hα hf]
    abel

theorem unusedRecovery_action (ρ : Density (R × (A × C))) (ψ : R → A → C → ℂ)
    (hp : ρ.matrix=Matrix.vecMulVec (fun p => ψ p.1 p.2.1 p.2.2) (star (fun p => ψ p.1 p.2.1 p.2.2)))
    (α : ℝ) (hα : 0<α)
    (hf : (accessMarginal ρ).matrix*(accessMarginal ρ).matrix=α • (accessMarginal ρ).matrix)
    (r0 r s : R) (a0 : A) (c : C) :
    (∑ a,unusedRecovery ρ α r0 a0 r a*ψ s a c)=0 := by
  have hm := congrArg (fun M : CMatrix A (R × C) => M a0 (s,c))
    (support_complement_amplitude ρ ψ hp α hα hf)
  by_cases hr : r=r0
  · simpa [unusedRecovery,hr,Matrix.mul_apply,amplitudeMatrix] using hm
  · simp [unusedRecovery,hr]

theorem goodRecovery_action (ρ : Density (R × (A × C))) (ψ : R → A → C → ℂ)
    (hp : ρ.matrix=Matrix.vecMulVec (fun p => ψ p.1 p.2.1 p.2.2) (star (fun p => ψ p.1 p.2.1 p.2.2)))
    (α : ℝ) (r s : R) (c t : C) :
    (∑ a,goodRecovery ψ α c s a*ψ r a t)=
      inverseSqrt α*(complementJoint ρ).matrix (r,t) (s,c) := by
  rw [complementJoint_entry ρ ψ hp,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  unfold goodRecovery
  ring

end SixBirdsBH.Recovery
