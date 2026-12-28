import SixBirdsBH.Limits.NativeEscapeSource

/-! Linear changes of homogeneous coordinates and their action on test
equations. The coordinates used to embed affine space in GL for (7.1)
will differ from the coordinates of the native word. -/
noncomputable section
namespace SixBirdsBH.Limits.NativeDegree
open MvPolynomial NativeEscapeSource

variable {I K : Type} [Fintype I] [Fintype K]

theorem eval_scaled {p : MvPolynomial I ℂ} {n : ℕ} (h : p.IsHomogeneous n)
    (x : I → ℂ) (a : ℂ) : eval (a • x) p = a^n * eval x p := by
  rw [eval_eq', eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdeg : d.degree = n := by
    rw [Finsupp.degree_eq_weight_one]
    exact h (mem_support_iff.mp hd)
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, ← Finsupp.degree_eq_sum, hdeg]
  ring

theorem mem_zeros_iff (F : Set (MvPolynomial I ℂ)) (h : ∀ p ∈ F, ∃ n, p.IsHomogeneous n)
    {x : I → ℂ} (hx : x ≠ 0) : Projectivization.mk ℂ x hx ∈ zeros F ↔
      ∀ p ∈ F, eval x p = 0 := by
  refine ⟨fun h0 => h0 x hx rfl, ?_⟩
  intro h0 v hv he p hp
  obtain ⟨a,ha⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mp he
  obtain ⟨n,hn⟩ := h p hp
  rw [← ha,eval_scaled hn,h0 p hp,mul_zero]

def form (a : I → ℂ) : MvPolynomial I ℂ := ∑ i, C (a i) * X i

theorem form_hom (a : I → ℂ) : (form a).IsHomogeneous 1 :=
  IsHomogeneous.sum _ _ _ (fun _ _ => (isHomogeneous_X _ _).C_mul _)

theorem eval_form (a x : I → ℂ) : eval x (form a) = ∑ i, a i * x i := by
  simp [form]

open scoped Classical in
def col (L : (I → ℂ) →ₗ[ℂ] (K → ℂ)) (k : K) (i : I) := L (Pi.single i 1) k

omit [Fintype K] in
theorem linear_expansion (L : (I → ℂ) →ₗ[ℂ] (K → ℂ)) (v : I → ℂ) (j : K) :
    ∑ i, col L j i * v i = L v j := by
  classical
  conv_rhs => rw [pi_eq_sum_univ' v,map_sum]
  simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, col, mul_comm]

def pull (L : (I → ℂ) →ₗ[ℂ] (K → ℂ)) : MvPolynomial K ℂ →ₐ[ℂ] MvPolynomial I ℂ :=
  aeval (fun j => form (col L j))

theorem eval_pull (L : (I → ℂ) →ₗ[ℂ] (K → ℂ)) (p : MvPolynomial K ℂ) (v : I → ℂ) :
    eval v (pull L p) = eval (L v) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [pull]
  | add p q hp hq => rw [map_add,map_add,map_add,hp,hq]
  | mul_X p i hp =>
    rw [map_mul,map_mul,map_mul,hp,eval_X]
    simp [pull,eval_form,linear_expansion]

omit [Fintype K] in
theorem hom_pull (L : (I → ℂ) →ₗ[ℂ] (K → ℂ)) {p : MvPolynomial K ℂ} {n : ℕ}
    (h : p.IsHomogeneous n) : (pull L p).IsHomogeneous n := by
  simpa only [one_mul] using h.aeval (fun j => form (col L j)) (fun _ => form_hom _)

structure Split (I K : Type) where
  up : (I → ℂ) →ₗ[ℂ] (K → ℂ)
  back : (K → ℂ) →ₗ[ℂ] (I → ℂ)
  section_eq : ∀ v, back (up v) = v

namespace Split

omit [Fintype I] [Fintype K] in
theorem inj (L : Split I K) : Function.Injective L.up :=
  Function.LeftInverse.injective L.section_eq

def embed (L : Split I K) : Pt I → Pt K := Projectivization.map L.up L.inj

theorem embed_mk (L : Split I K) (v : I → ℂ) (hv : v ≠ 0) :
    L.embed (Projectivization.mk ℂ v hv) =
      Projectivization.mk ℂ (L.up v) (map_zero L.up ▸ L.inj.ne hv) := rfl

theorem embed_injective (L : Split I K) : Function.Injective L.embed :=
  Projectivization.map_injective _ _

theorem preimage_closed (L : Split I K) {S : Set (Pt K)} (hc : ClosedProjective S) :
    ClosedProjective (L.embed ⁻¹' S) := by
  obtain ⟨F,hF,rfl⟩ := hc
  have hh : ∀ p ∈ pull L.up '' F, ∃ n, p.IsHomogeneous n := by
    rintro _ ⟨q,hq,rfl⟩
    obtain ⟨n,hn⟩ := hF q hq
    exact ⟨n, hom_pull _ hn⟩
  refine ⟨_,hh,?_⟩
  ext w
  rw [← w.mk_rep,Set.mem_preimage,embed_mk,mem_zeros_iff _ hF,mem_zeros_iff _ hh]
  simp only [Set.forall_mem_image,eval_pull]

theorem image_closed (L : Split I K) {S : Set (Pt I)} (hc : ClosedProjective S) :
    ClosedProjective (L.embed '' S) := by
  obtain ⟨F,hF,rfl⟩ := hc
  let Q : K → MvPolynomial K ℂ := fun i => pull (L.up.comp L.back) (X i) - X i
  have he (v : K → ℂ) (i : K) : eval v (Q i) = L.up (L.back v) i - v i := by
    unfold Q
    rw [map_sub, eval_pull, eval_X,eval_X]
    rfl
  let B := pull L.back '' F ∪ Set.range Q
  have hh : ∀ p ∈ B, ∃ n, p.IsHomogeneous n := by
    rintro _ (⟨q,hq,rfl⟩ | ⟨i,rfl⟩)
    · obtain ⟨n,hn⟩ := hF q hq
      exact ⟨n,hom_pull _ hn⟩
    exact ⟨1,(hom_pull _ (isHomogeneous_X _ _)).sub (isHomogeneous_X _ _)⟩
  refine ⟨B,hh,Set.ext fun w => ⟨?_,?_⟩⟩
  · rintro ⟨u,hu,rfl⟩
    rw [← u.mk_rep, embed_mk, mem_zeros_iff _ hh]
    rintro _ (⟨q,hq,rfl⟩ | ⟨i,rfl⟩)
    · rw [eval_pull,L.section_eq]
      exact hu _ _ u.mk_rep q hq
    · rw [he,L.section_eq,sub_self]
  · intro hw
    have hu : L.up (L.back w.rep) = w.rep := by
      funext i
      exact sub_eq_zero.mp ((he w.rep i).symm.trans (hw _ _ w.mk_rep _ (Or.inr ⟨i,rfl⟩)))
    have hn : L.back w.rep ≠ 0 := by
      intro hz
      exact w.rep_nonzero (hu.symm.trans (by rw [hz,map_zero]))
    refine ⟨Projectivization.mk ℂ _ hn, (mem_zeros_iff _ hF hn).mpr ?_, ?_⟩
    · intro p hp
      rw [← eval_pull]
      exact hw _ _ w.mk_rep _ (Or.inl ⟨p,hp,rfl⟩)
    · rw [embed_mk]
      exact ((Projectivization.mk_eq_mk_iff' ℂ _ _ _ w.rep_nonzero).mpr
        ⟨1,by rw [one_smul,hu]⟩).trans w.mk_rep

end Split

#print axioms eval_scaled
#print axioms Split.preimage_closed
#print axioms Split.image_closed
end SixBirdsBH.Limits.NativeDegree
