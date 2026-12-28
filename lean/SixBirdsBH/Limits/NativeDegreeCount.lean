import SixBirdsBH.Limits.NativeDegreeComponents
import Mathlib.Algebra.MvPolynomial.Funext

/-! Transport the actual complementary linear sections. A nonzero
polynomial in slice coefficients stays nonzero because restriction of
linear forms has a section. This is the general-position check. -/
noncomputable section
namespace SixBirdsBH.Limits.NativeDegree
open MvPolynomial NativeEscapeSource

variable {I K J : Type} [Fintype I] [Fintype K] {r n : ℕ}

def restrictRow (L : (I → ℂ) →ₗ[ℂ] (K → ℂ)) : (K → ℂ) →ₗ[ℂ] (I → ℂ) where
  toFun a i := ∑ k, a k * col L k i
  map_add' := by intro a b; ext i; simp [add_mul, Finset.sum_add_distrib]
  map_smul' := by intro t a; ext i; simp [mul_assoc, Finset.mul_sum]

def restrictRows (L : (I → ℂ) →ₗ[ℂ] (K → ℂ)) (r : ℕ) :
    (Fin r × K → ℂ) →ₗ[ℂ] (Fin r × I → ℂ) where
  toFun c ji := restrictRow L (fun k => c (ji.1,k)) ji.2
  map_add' := by
    intro a b
    funext ⟨j,i⟩
    exact congrFun (map_add (restrictRow L) (fun k => a (j,k)) (fun k => b (j,k))) i
  map_smul' := by
    intro t a
    funext ⟨j,i⟩
    exact congrFun (map_smul (restrictRow L) t (fun k => a (j,k))) i

theorem row_eval (L : (I → ℂ) →ₗ[ℂ] (K → ℂ)) (a : K → ℂ) (v : I → ℂ) :
    ∑ i, restrictRow L a i * v i = ∑ k, a k * L v k := by
  change ∑ i, (∑ k, a k * col L k i) * v i = _
  simp only [Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum,linear_expansion]

theorem slice_mk {c : Fin r × I → ℂ} {v : I → ℂ} (hv : v ≠ 0) :
    Projectivization.mk ℂ v hv ∈ slice c ↔ ∀ j, ∑ i, c (j,i) * v i = 0 := by
  refine ⟨fun h => h v hv rfl,?_⟩
  intro h x hx he j
  obtain ⟨a,ha⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mp he
  rw [← ha]
  simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm (c (j,_)) a,
    ← Finset.mul_sum, h, mul_zero]

namespace Split
variable (L : Split I K)

theorem rows_section (c : Fin r × I → ℂ) :
    restrictRows L.up r (restrictRows L.back r c) = c := by
  classical
  funext ⟨j,i⟩
  change ∑ k, restrictRow L.back (fun m => c (j,m)) k * L.up (Pi.single i 1) k = c (j,i)
  rw [row_eval,L.section_eq]
  simp [Pi.single_apply]

theorem slice_preimage (c : Fin r × K → ℂ) :
    L.embed ⁻¹' slice c = slice (restrictRows L.up r c) := by
  ext w
  rw [← w.mk_rep,Set.mem_preimage,embed_mk,slice_mk,slice_mk]
  exact forall_congr' (fun j => by
    rw [← row_eval L.up (fun k => c (j,k)) w.rep]
    rfl)

theorem count_image {A : Set (Pt I)} (h : Count A r n) : Count (L.embed '' A) r n := by
  obtain ⟨p,hp,h⟩ := h
  have hn : pull (restrictRows L.up r) p ≠ 0 := by
    intro he
    apply hp
    apply MvPolynomial.funext
    intro c
    have hu := eval_pull (restrictRows L.up r) p (restrictRows L.back r c)
    rw [L.rows_section,he] at hu
    simpa using hu.symm
  refine ⟨_,hn,?_⟩
  intro c hc
  rw [eval_pull] at hc
  obtain ⟨hind,hfin,hnum⟩ := h _ hc
  have he : L.embed '' A ∩ slice c = L.embed '' (A ∩ slice (restrictRows L.up r c)) := by
    rw [← L.slice_preimage, Set.image_inter_preimage]
  refine ⟨LinearIndependent.of_comp (restrictRow L.up) hind,?_,?_⟩
  · rw [he]
    exact hfin.image _
  · rw [he, L.embed_injective.injOn.ncard_image,hnum]

theorem degree_image {e : (J → ℂ) → Pt I} {V : Set (J → ℂ)}
    (hd : Degree e V n) : Degree (L.embed ∘ e) V n := by
  classical
  obtain ⟨parts,hparts,c,hc,hval⟩ := hd
  refine ⟨parts.image (Set.image L.embed),?_,fun A => c (L.embed ⁻¹' A),?_,?_⟩
  · intro B
    rw [Set.image_comp, L.close_image, Finset.mem_image]
    constructor
    · rintro ⟨A,hA,rfl⟩
      exact L.component_image ((hparts A).mp hA)
    intro hb
    exact ⟨_,(hparts _).mpr (L.component_pre hb),L.image_pre hb.2.1⟩
  · intro B hB
    obtain ⟨A,hA,rfl⟩ := Finset.mem_image.mp hB
    simp only [Set.preimage_comp, Set.preimage_image_eq _ L.embed_injective]
    exact L.count_image (hc _ hA)
  · have hin : Function.Injective (Set.image L.embed) := by
      intro A B he
      have hh := congrArg (Set.preimage L.embed) he
      simpa only [Set.preimage_image_eq _ L.embed_injective] using hh
    rw [Finset.sum_image hin.injOn]
    simpa only [Set.preimage_image_eq _ L.embed_injective] using hval

end Split

#print axioms Split.rows_section
#print axioms Split.count_image
#print axioms Split.degree_image
end SixBirdsBH.Limits.NativeDegree
