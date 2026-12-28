import SixBirdsBH.Recovery.ClassicalRecovery

noncomputable section
open scoped BigOperators Matrix
namespace SixBirdsBH.Recovery
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Prediction
variable {I A D F : Type*} [Fintype I] [DecidableEq I]

def catalogOverlap (ρ : A → Density I) (a b : A) : ℝ :=
  (Matrix.trace ((ρ a).matrix*(ρ b).matrix)).re

theorem flat_overlap_self (ρ : A → Density I) (α : ℝ)
    (hflat : ∀ a,(ρ a).matrix*(ρ a).matrix=α • (ρ a).matrix) (a : A) :
    catalogOverlap ρ a a=α := by
  unfold catalogOverlap
  rw [hflat,Matrix.trace_smul,(ρ a).trace_one]
  simp

theorem flat_overlap_nonnegative (ρ : A → Density I) (α : ℝ) (hα : 0<α)
    (hflat : ∀ a,(ρ a).matrix*(ρ a).matrix=α • (ρ a).matrix)
    (hpair : ∀ a b,ρ a=ρ b ∨ (ρ a).matrix*(ρ b).matrix=0) (a b : A) :
    0≤catalogOverlap ρ a b := by
  rcases hpair a b with he | he
  · have hc : catalogOverlap ρ a b=catalogOverlap ρ a a := by rw [catalogOverlap,← he]; rfl
    rw [hc,flat_overlap_self ρ α hflat]
    exact le_of_lt hα
  · simp [catalogOverlap,he]

theorem flat_overlap_zero_iff (ρ : A → Density I) (α : ℝ) (hα : 0<α)
    (hflat : ∀ a,(ρ a).matrix*(ρ a).matrix=α • (ρ a).matrix)
    (hpair : ∀ a b,ρ a=ρ b ∨ (ρ a).matrix*(ρ b).matrix=0) (a b : A) :
    catalogOverlap ρ a b=0 ↔ (ρ a).matrix*(ρ b).matrix=0 := by
  constructor
  · intro h
    rcases hpair a b with he | he
    · have hc : catalogOverlap ρ a b=catalogOverlap ρ a a := by rw [catalogOverlap,← he]; rfl
      rw [hc,flat_overlap_self ρ α hflat] at h
      exact False.elim (ne_of_gt hα h)
    · exact he
  · intro h
    simp [catalogOverlap,h]

section Uniform
variable [Fintype F] [Nonempty F]
  (ρ : D × F → Density I) (avg : D → Density I)
  (havg : ∀ d,(avg d).matrix=(Fintype.card F : ℂ)⁻¹ • ∑ f,(ρ (d,f)).matrix)

include havg

theorem uniform_class_overlap (d e : D) :
    (Matrix.trace ((avg d).matrix*(avg e).matrix)).re=
      (Fintype.card F : ℝ)⁻¹*(Fintype.card F : ℝ)⁻¹*
        ∑ f,∑ g,catalogOverlap ρ (d,f) (e,g) := by
  have hc : (Fintype.card F : ℂ)⁻¹=(((Fintype.card F : ℝ)⁻¹ : ℝ) : ℂ) := by simp
  have ht : Matrix.trace ((avg d).matrix*(avg e).matrix)=
      ((Fintype.card F : ℂ)⁻¹*(Fintype.card F : ℂ)⁻¹)*
        ∑ f,∑ g,Matrix.trace ((ρ (d,f)).matrix*(ρ (e,g)).matrix) := by
    rw [havg d,havg e,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
      Matrix.sum_mul]
    simp_rw [Matrix.mul_sum]
    rw [Matrix.trace_smul,Matrix.trace_sum]
    simp_rw [Matrix.trace_sum]
    rfl
  have hr := congrArg Complex.re ht
  simpa only [catalogOverlap,hc,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,mul_zero,add_zero,zero_add,sub_zero,Complex.re_sum] using hr

theorem uniform_classes_orthogonal_iff (α : ℝ) (hα : 0<α)
    (hflat : ∀ a,(ρ a).matrix*(ρ a).matrix=α • (ρ a).matrix)
    (hpair : ∀ a b,ρ a=ρ b ∨ (ρ a).matrix*(ρ b).matrix=0) (d e : D) :
    (avg d).matrix*(avg e).matrix=0 ↔
      ∀ f g,(ρ (d,f)).matrix*(ρ (e,g)).matrix=0 := by
  constructor
  · intro hz f g
    have ht := uniform_class_overlap ρ avg havg d e
    rw [hz,Matrix.trace_zero,Complex.zero_re] at ht
    have hc : (Fintype.card F : ℝ)⁻¹*(Fintype.card F : ℝ)⁻¹≠0 := by
      exact mul_ne_zero (inv_ne_zero (by exact_mod_cast Fintype.card_ne_zero))
        (inv_ne_zero (by exact_mod_cast Fintype.card_ne_zero))
    have hs : (∑ f,∑ g,catalogOverlap ρ (d,f) (e,g))=0 :=
      (mul_eq_zero.mp ht.symm).resolve_left hc
    have hn (f g : F) : 0≤catalogOverlap ρ (d,f) (e,g) :=
      flat_overlap_nonnegative ρ α hα hflat hpair _ _
    have hf := (Finset.sum_eq_zero_iff_of_nonneg (fun f _ => Finset.sum_nonneg (fun g _ => hn f g))).mp hs f (Finset.mem_univ f)
    have hg := (Finset.sum_eq_zero_iff_of_nonneg (fun g _ => hn f g)).mp hf g (Finset.mem_univ g)
    exact (flat_overlap_zero_iff ρ α hα hflat hpair _ _).mp hg
  · intro h
    rw [havg d,havg e,Matrix.smul_mul,Matrix.mul_smul,smul_smul,Matrix.sum_mul]
    simp_rw [Matrix.mul_sum,h]
    simp

theorem uniform_classes_orthogonal_iff_descriptive (α : ℝ) (hα : 0<α)
    (hflat : ∀ a,(ρ a).matrix*(ρ a).matrix=α • (ρ a).matrix)
    (hpair : ∀ a b,ρ a=ρ b ∨ (ρ a).matrix*(ρ b).matrix=0) :
    (∀ d e,d≠e → (avg d).matrix*(avg e).matrix=0) ↔ DescriptiveRecovery ρ Prod.fst := by
  constructor
  · intro h a b he
    by_contra hn
    have hz := (uniform_classes_orthogonal_iff ρ avg havg α hα hflat hpair a.1 b.1).mp
      (h a.1 b.1 hn) a.2 b.2
    have ho : catalogOverlap ρ a b=0 := by simp [catalogOverlap,hz]
    have hh : catalogOverlap ρ a b=catalogOverlap ρ a a := by rw [catalogOverlap,← he]; rfl
    rw [hh,flat_overlap_self ρ α hflat] at ho
    exact ne_of_gt hα ho
  · intro h d e hn
    apply (uniform_classes_orthogonal_iff ρ avg havg α hα hflat hpair d e).mpr
    intro f g
    exact (hpair (d,f) (e,g)).resolve_left (fun he => hn (h _ _ he))
end Uniform

variable {Di Fm Z : Type*} {n : ℕ} [Fintype Di] [DecidableEq Di]
  [Fintype Fm] [DecidableEq Fm] [Fintype Z] [DecidableEq Z]
  {order : ClassicalWires Di Fm Z ≃ Fin n}

/-- The actual unknown-formation class criterion, on every original selected cut. -/
theorem classical_averaged_orthogonal_iff_descriptive (S : LegalSchedule order)
    (c : EvaporationClock n) (J : Finset (ClassicalWires Di Fm Z)) :
    (∀ d e,d≠e → (averagedClassicalAccessDensity S c J d).matrix*
      (averagedClassicalAccessDensity S c J e).matrix=0) ↔
      DescriptiveRecovery
        (fun l : (Di → Bool) × (Fm → Bool) => classicalAccessDensity S c J l.1 l.2) Prod.fst := by
  obtain ⟨α,hα,hflat⟩ := classical_access_common_flat S c J
  exact uniform_classes_orthogonal_iff_descriptive _ _
    (classical_access_average_matrix S c J) α hα
    (fun l => hflat l.1 l.2)
    (fun l l' => classical_access_equal_or_orthogonal S c J l.1 l'.1 l.2 l'.2)

theorem classical_averaged_orthogonal_iff_operational (S : LegalSchedule order)
    (c : EvaporationClock n) (J : Finset (ClassicalWires Di Fm Z)) :
    (∀ d e,d≠e → (averagedClassicalAccessDensity S c J d).matrix*
      (averagedClassicalAccessDensity S c J e).matrix=0) ↔
      OperationalClassicalRecovery
        (fun l : (Di → Bool) × (Fm → Bool) => classicalAccessDensity S c J l.1 l.2) Prod.fst :=
  (classical_averaged_orthogonal_iff_descriptive S c J).trans
    (classical_descriptive_iff_operational S c J)

end SixBirdsBH.Recovery
