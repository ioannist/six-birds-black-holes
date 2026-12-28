import SixBirdsBH.Recovery.CatalogSeparation

noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsBH.Recovery
open SixBirdsQGGR SixBirdsBH.Evaporation
variable {I A D : Type*} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]

structure FinitePOVM (I D : Type*) [Fintype I] [DecidableEq I] [Fintype D] where
  effect : D → CMatrix I I
  positive : ∀ d,(effect d).PosSemidef
  complete : ∑ d,effect d=1

def outcomeProbability (M : FinitePOVM I D) (d : D) (ρ : Density I) : ℝ :=
  (Matrix.trace (M.effect d*ρ.matrix)).re

def DescriptiveRecovery (ρ : A → Density I) (read : A → D) : Prop :=
  ∀ a b,ρ a=ρ b → read a=read b

/-- A single measurement must recover the target on every input, including
every unknown formation label. None is an explicit unused failure outcome. -/
def OperationalClassicalRecovery (ρ : A → Density I) (read : A → D) : Prop :=
  ∃ M : FinitePOVM I (Option D),∀ a d,
    outcomeProbability M (some d) (ρ a)=if read a=d then 1 else 0

theorem operational_implies_descriptive (ρ : A → Density I) (read : A → D) :
    OperationalClassicalRecovery ρ read → DescriptiveRecovery ρ read := by
  rintro ⟨M,hM⟩ a b he
  have hA := hM a (read a)
  have hB := hM b (read a)
  rw [he] at hA
  by_contra hn
  simp only [ite_true] at hA
  rw [if_neg (Ne.symm hn)] at hB
  linarith

theorem descriptive_factor_on_image (ρ : A → Density I) (read : A → D)
    (h : DescriptiveRecovery ρ read) :
    ∃ decode : Set.range ρ → D,∀ a,decode ⟨ρ a,⟨a,rfl⟩⟩=read a := by
  let pick := fun r : Set.range ρ => Classical.choose r.property
  have hp (r : Set.range ρ) : ρ (pick r)=r.val := Classical.choose_spec r.property
  refine ⟨fun r => read (pick r),?_⟩
  intro a
  exact h _ a (hp ⟨ρ a,⟨a,rfl⟩⟩)

theorem outcomeProbability_uniform_mixture {F : Type*} [Fintype F]
    (M : FinitePOVM I D) (d : D) (ρ : Density I) (rows : F → Density I)
    (h : ρ.matrix=(Fintype.card F : ℂ)⁻¹ • ∑ f,(rows f).matrix) :
    outcomeProbability M d ρ=(Fintype.card F : ℝ)⁻¹ * ∑ f,outcomeProbability M d (rows f) := by
  have hc : (Fintype.card F : ℂ)⁻¹=(((Fintype.card F : ℝ)⁻¹ : ℝ) : ℂ) := by simp
  have ht : Matrix.trace (M.effect d*ρ.matrix)=
      (Fintype.card F : ℂ)⁻¹ * ∑ f,Matrix.trace (M.effect d*(rows f).matrix) := by
    rw [h,Matrix.mul_smul,Matrix.mul_sum,Matrix.trace_smul,Matrix.trace_sum]
    rfl
  have hr := congrArg Complex.re ht
  simpa only [outcomeProbability,hc,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero,Complex.re_sum] using hr

section OrthogonalFamily
variable {Q : Type*} [Fintype Q] [DecidableEq Q]
  (states : Q → Density I) (α : ℝ) (hα : 0<α)
  (hsq : ∀ q,(states q).matrix*(states q).matrix=α • (states q).matrix)
  (horth : ∀ q r,q≠r → (states q).matrix*(states r).matrix=0)

def supportProjection (q : Q) : CMatrix I I := α⁻¹ • (states q).matrix

include hα hsq horth

theorem supportProjection_positive (q : Q) : (supportProjection states α q).PosSemidef :=
  (states q).positive.smul (inv_nonneg.mpr (le_of_lt hα))

theorem supportProjection_action (q r : Q) :
    supportProjection states α q*(states r).matrix=if q=r then (states r).matrix else 0 := by
  unfold supportProjection
  rw [Matrix.smul_mul]
  by_cases he : q=r
  · subst r
    simp [hsq,smul_smul,mul_assoc,ne_of_gt hα]
  · rw [horth q r he,smul_zero,if_neg he]

theorem supportProjection_mul (q r : Q) :
    supportProjection states α q*supportProjection states α r=
      if q=r then supportProjection states α r else 0 := by
  unfold supportProjection
  rw [Matrix.mul_smul,Matrix.smul_mul]
  by_cases he : q=r
  · subst r
    simp [hsq,smul_smul,mul_assoc,ne_of_gt hα]
  · rw [horth q r he,smul_zero,smul_zero,if_neg he]

def totalSupport : CMatrix I I := ∑ q,supportProjection states α q

theorem totalSupport_square : totalSupport states α*totalSupport states α=totalSupport states α := by
  unfold totalSupport
  rw [Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro q _
  rw [Matrix.mul_sum]
  simp_rw [supportProjection_mul states α hα hsq horth]
  simp

theorem totalSupport_adjoint : (totalSupport states α)ᴴ=totalSupport states α := by
  unfold totalSupport
  rw [Matrix.conjTranspose_sum]
  apply Finset.sum_congr rfl
  intro q _
  exact (supportProjection_positive states α hα hsq horth q).isHermitian.eq

theorem unusedSupport_positive : (1-totalSupport states α).PosSemidef := by
  have he : (1-totalSupport states α)ᴴ*(1-totalSupport states α)=1-totalSupport states α := by
    rw [Matrix.conjTranspose_sub,Matrix.conjTranspose_one,totalSupport_adjoint states α hα hsq horth]
    calc
      _ = 1-totalSupport states α-totalSupport states α+totalSupport states α*totalSupport states α := by noncomm_ring
      _ = _ := by rw [totalSupport_square states α hα hsq horth]; noncomm_ring
  rw [← he]
  exact Matrix.posSemidef_conjTranspose_mul_self _

def orthogonalPOVM (label : Q → D) : FinitePOVM I (Option D) where
  effect
    | none => 1-totalSupport states α
    | some d => ∑ q,if label q=d then supportProjection states α q else 0
  positive d := by
    cases d with
    | none => exact unusedSupport_positive states α hα hsq horth
    | some d =>
      apply Matrix.posSemidef_sum
      intro q _
      split_ifs
      · exact supportProjection_positive states α hα hsq horth q
      · exact Matrix.PosSemidef.zero
  complete := by
    rw [Fintype.sum_option,Finset.sum_comm]
    simp [totalSupport]

theorem filteredSupport_square (pred : Q → Prop) [DecidablePred pred] :
    (∑ q,if pred q then supportProjection states α q else 0)*
      (∑ q,if pred q then supportProjection states α q else 0)=
        ∑ q,if pred q then supportProjection states α q else 0 := by
  rw [Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro q _
  rw [Matrix.mul_sum]
  simp only [ite_mul,mul_ite,Matrix.zero_mul,Matrix.mul_zero,
    supportProjection_mul states α hα hsq horth]
  rw [Finset.sum_eq_single q]
  · by_cases hp : pred q <;> simp [hp]
  · intro r _ hr
    simp [Ne.symm hr]
  · simp

theorem orthogonalPOVM_projective (label : Q → D) (d : Option D) :
    (orthogonalPOVM states α hα hsq horth label).effect d*
      (orthogonalPOVM states α hα hsq horth label).effect d=
        (orthogonalPOVM states α hα hsq horth label).effect d := by
  cases d with
  | none =>
    change (1-totalSupport states α)*(1-totalSupport states α)=1-totalSupport states α
    calc
      _ = 1-totalSupport states α-totalSupport states α+totalSupport states α*totalSupport states α := by noncomm_ring
      _ = _ := by rw [totalSupport_square states α hα hsq horth]; noncomm_ring
  | some d => exact filteredSupport_square states α hα hsq horth (fun q => label q=d)

omit hα hsq horth in
theorem projective_kraus_complete (M : FinitePOVM I D)
    (hM : ∀ d,M.effect d*M.effect d=M.effect d) : ∑ d,(M.effect d)ᴴ*M.effect d=1 := by
  calc
    _ = ∑ d,M.effect d := by
      apply Finset.sum_congr rfl
      intro d _
      rw [(M.positive d).isHermitian.eq,hM d]
    _ = 1 := M.complete

theorem orthogonalPOVM_returns (label : Q → D) (q : Q) (d : D) :
    outcomeProbability (orthogonalPOVM states α hα hsq horth label) (some d) (states q)=
      if label q=d then 1 else 0 := by
  have he : (∑ r,if label r=d then supportProjection states α r else 0)*(states q).matrix=
      if label q=d then (states q).matrix else 0 := by
    rw [Matrix.sum_mul]
    simp only [ite_mul,Matrix.zero_mul,supportProjection_action states α hα hsq horth]
    rw [Finset.sum_eq_single q]
    · simp
    · intro r _ hr
      simp [hr]
    · simp
  unfold outcomeProbability
  change (Matrix.trace ((∑ r,if label r=d then supportProjection states α r else 0)*(states q).matrix)).re= _
  rw [he]
  split_ifs <;> simp [(states q).trace_one]

end OrthogonalFamily
end SixBirdsBH.Recovery
