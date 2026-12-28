import SixBirdsBH.Limits.NativeDegreeCount
import SixBirdsBH.Limits.NativeDegreeHomogeneous

/-! The two degree conventions in Becker–Breuillard v1 §3, paragraph
“Degree of an algebraic subvariety”, immediately before Lemma 3.1.
The choice of generic sections and projective hypersurface result are
the published inputs. We derive the affine hypersurface estimate and
the normalization on affine space. -/
noncomputable section
namespace SixBirdsBH.Limits.NativeDegree
open MvPolynomial NativeEscapeSource

/-- A projective variety has degree n if its components have the generic
complementary counts in §3, summed to n. An affine coordinate chart on a
dense part provides each component's dimension via its coordinate ring. -/
def ProjectiveDegree {I : Type} [Fintype I] (S : Set (Pt I)) (n : ℕ) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (e : Split (Option J) I) (V : Set (J → ℂ)),
    ClosedSet V ∧ close ((e.embed ∘ affine) '' V) = S ∧ Degree (e.embed ∘ affine) V n

structure SectionThree : Prop where
  generic : ∀ {J : Type} [Fintype J] (V : Set (J → ℂ)), ClosedSet V → ∃ n, Degree affine V n
  hypersurface : ∀ {I : Type} [Fintype I] (f : MvPolynomial I ℂ) {r n : ℕ},
    f ≠ 0 → 0 < r → f.IsHomogeneous r → ProjectiveDegree (zeros {f}) n →
    n ≤ r ∧ ((zeros {f}).Nonempty → _root_.Irreducible f → n = r)

variable {J : Type} [Fintype J] {n : ℕ}

def ident (I : Type) : Split I I := ⟨LinearMap.id,LinearMap.id,fun _ => rfl⟩

theorem ident_embed {I : Type} : (ident I).embed = id := Projectivization.map_id

def includeZero (J : Type) : Split (Option J) (Option (Option J)) where
  up :=
    { toFun := extend 0
      map_add' := by intro a b; funext i; cases i <;> simp [extend]
      map_smul' := by intro c a; funext i; cases i <;> simp [extend] }
  back :=
    { toFun := fun v i => v (some i)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  section_eq := fun _ => rfl

theorem coordinate_hyperplane :
    (includeZero J).embed '' Set.univ = zeros {X none} := by
  ext w
  constructor
  · rintro ⟨v,_,rfl⟩
    rw [← v.mk_rep, Split.embed_mk,mem_zeros_iff _ (by rintro _ rfl; exact ⟨1,isHomogeneous_X _ _⟩)]
    rintro _ rfl
    rw [eval_X]
    rfl
  · intro h
    have hz : w.rep none = 0 := by
      simpa using h _ _ w.mk_rep _ rfl
    let x := fun i => w.rep (some i)
    have he : (includeZero J).up x = w.rep := by
      funext i
      cases i with
      | none => exact hz.symm
      | some _ => rfl
    have hn : x ≠ 0 := by
      intro hx
      exact w.rep_nonzero (he.symm.trans (by rw [hx,map_zero]))
    refine ⟨Projectivization.mk ℂ x hn,Set.mem_univ _,?_⟩
    rw [Split.embed_mk]
    exact ((Projectivization.mk_eq_mk_iff' ℂ _ _ _ w.rep_nonzero).mpr
      ⟨1,by rw [one_smul,he]⟩).trans w.mk_rep

omit [Fintype J] in
theorem space_closed : ClosedSet (Set.univ : Set (J → ℂ)) :=
  ⟨∅,by simp⟩

omit [Fintype J] in
theorem equation_closed (p : MvPolynomial J ℂ) : ClosedSet {x | eval x p = 0} :=
  ⟨{p}, by simp⟩

theorem space_degree (bb : SectionThree) (hd : Degree affine (Set.univ : Set (J → ℂ)) n) :
    n = 1 := by
  have hc : ProjectiveDegree (zeros {X (none : Option (Option J))}) n := by
    refine ⟨J,inferInstance,includeZero J,Set.univ,space_closed,?_,(includeZero J).degree_image hd⟩
    rw [Set.image_comp,Split.close_image,affine_dense,coordinate_hyperplane]
  -- Even for J empty this lives in at least the projective line.
  -- An irreducible linear equation in projective dimension zero has
  -- empty zero locus and would not give the equality clause.
  have hne : (zeros {X (none : Option (Option J))}).Nonempty := by
    rw [← coordinate_hyperplane]
    exact ⟨_,affine (0 : J → ℂ),Set.mem_univ _,rfl⟩
  exact (bb.hypersurface _ (X_ne_zero _) zero_lt_one (isHomogeneous_X _ _) hc).2
    hne X_prime.irreducible

theorem empty_degree (hd : Degree affine (∅ : Set (J → ℂ)) n) : n = 0 := by
  classical
  have hclosed : ClosedProjective (∅ : Set (Pt (Option J))) := by
    refine ⟨{1},by rintro _ rfl; exact ⟨0,isHomogeneous_one _ _⟩,?_⟩
    symm
    apply Set.eq_empty_of_forall_notMem
    intro w hw
    exact one_ne_zero ((map_one (eval w.rep)).symm.trans (hw _ _ w.mk_rep _ rfl))
  obtain ⟨parts,hp,c,_,he⟩ := hd
  have ht : parts = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro A hA
    obtain ⟨hi,hs,_⟩ := (hp A).mp hA
    rw [Set.image_empty] at hs
    exact (hi.1.mono (hs.trans (close_min (Set.Subset.refl _) hclosed))).ne_empty rfl
  simpa [ht] using he.symm

theorem affine_hypersurface (bb : SectionThree) (p : MvPolynomial J ℂ)
    (hd : Degree affine {x | eval x p = 0} n) : n ≤ max 1 p.totalDegree := by
  by_cases hp : p = 0
  · subst p
    have h : n = 1 := space_degree (J:=J) bb (by simpa using hd)
    simp [h]
  by_cases hn : p.totalDegree = 0
  · have hh : p.IsHomogeneous 0 := isHomogeneous_of_totalDegree_zero _ hn
    have he : {x | eval x p = 0} = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro y hy
      apply hp
      apply MvPolynomial.funext
      intro x
      have hy' := eval_scaled hh y 0
      have hx' := eval_scaled hh x 0
      have hy0 : eval y p = 0 := hy
      simp only [zero_smul,pow_zero,one_mul] at hy' hx'
      rw [← hx',hy',hy0,map_zero]
    rw [he] at hd
    exact (empty_degree hd).le.trans (Nat.zero_le _)
  have hc : ProjectiveDegree (zeros {homogenize p}) n := by
    refine ⟨J,inferInstance,ident _,_,equation_closed p,?_,?_⟩
    · rw [ident_embed,Function.id_comp,projective_hypersurface hp]
    · rwa [ident_embed,Function.id_comp]
  have hne : homogenize p ≠ 0 := fun he => no_extra_factor hp (he.symm ▸ dvd_zero _)
  exact (bb.hypersurface _ hne (Nat.pos_of_ne_zero hn) (homogeneous p) hc).1.trans
    (le_max_right _ _)

#print axioms space_degree
#print axioms empty_degree
#print axioms affine_hypersurface
end SixBirdsBH.Limits.NativeDegree
