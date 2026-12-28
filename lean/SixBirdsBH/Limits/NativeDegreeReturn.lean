import SixBirdsBH.Limits.NativeDegreeGL
import SixBirdsBH.Limits.NativeEscapeRealApplication

/-! The GL and native coordinates are distinct. Here the homogeneous
section reads the real and imaginary blocks back in the native chart.
No projective-degree or cut estimate specific to this group is assumed. -/
noncomputable section
namespace SixBirdsBH.Limits.NativeDegree
open NativeEscapeSource NativeEscapeRealApplication NativeEscapeProjectiveDegree
open NativeCutPolynomials NativeEscapeRealification NativeEscapeBeckerBreuillard

variable {ι J : Type} [Fintype ι] [DecidableEq ι] [Fintype J]

def nativeSplit (ι : Type) [Fintype ι] [DecidableEq ι] :
    Split (Option (Variables ι)) (Coordinates (ι ⊕ ι)) where
  up := homogeneousBlock 0 (blockMap ι)
  back :=
    { toFun := fun v a => match a with
        | none => v none
        | some (i,j,b) =>
          v (some (Sum.inl (if b then Sum.inr i else Sum.inl i), Sum.inl (Sum.inl j)))
      map_add' := by intros; funext a; cases a <;> rfl
      map_smul' := by intros; funext a; cases a <;> rfl }
  section_eq := by
    intro v
    funext a
    rcases a with _ | ⟨i,j,b⟩
    · rfl
    cases b <;> simp [homogeneousBlock,blockMap,complexBlock,block,Matrix.fromBlocks]

theorem native_frame : (nativeSplit ι).embed ∘ affine = frame (blockMap ι) := by
  funext v
  rw [Function.comp_apply,affine,Split.embed_mk]
  unfold frame
  congr 1
  funext u
  cases u with
  | none => rfl
  | some ij => simp [nativeSplit,homogeneousBlock,extend]

def degree (s : SectionThree) (V : Set (J → ℂ)) : ℕ := by
  classical
  exact if h : ClosedSet V then (s.generic V h).choose else 0

theorem degree_spec (s : SectionThree) {V : Set (J → ℂ)} (h : ClosedSet V) :
    Degree affine V (degree s V) := by
  classical
  unfold degree
  rw [dif_pos h]
  exact (s.generic V h).choose_spec

omit [Fintype J] in
theorem closed_inter {V W : Set (J → ℂ)} (hv : ClosedSet V) (hw : ClosedSet W) :
    ClosedSet (V ∩ W) := by
  obtain ⟨F,rfl⟩ := hv
  obtain ⟨E,rfl⟩ := hw
  refine ⟨F ∪ E,?_⟩
  ext z
  exact ⟨fun h p hp => hp.elim (h.1 p) (h.2 p),
    fun h => ⟨fun p hp => h p (Or.inl hp),fun p hp => h p (Or.inr hp)⟩⟩

/-- All four obligations of the earlier affine interface are now supplied
by the §3 definition and hypersurface theorem and equation (7.1). -/
def nativeGeometry (ι : Type) [Fintype ι] [DecidableEq ι]
    (s : SectionThree) (b : BB71) : AffineBezout ι where
  degree := degree s
  geometric V hv := by
    apply (degree_iff _ _).mp
    rw [← native_frame]
    exact (nativeSplit ι).degree_image (degree_spec s hv)
  space := space_degree s (degree_spec s space_closed)
  hypersurface p := affine_hypersurface s p (degree_spec s (equation_closed p))
  intersection V W hv hw := affine_intersection b hv hw (degree_spec s hv)
    (degree_spec s hw) (degree_spec s (closed_inter hv hw))

theorem group_degree (s : SectionThree) (b : BB71) (hd : 2 ≤ Fintype.card ι) :
    degree s (complexGroup ι) ≤ (Fintype.card ι) ^ (2*(Fintype.card ι)^2) :=
  complexGroup_degree (nativeGeometry ι s b) hd

theorem native_quartic_degree (s : SectionThree) (b : BB71) (hd : 2 ≤ Fintype.card ι)
    (p : NativeCutPolynomials.Polynomial ι) (hp : p.totalDegree ≤ 4) :
    let V := NativeEscapeGeometry.locus (MvPolynomial.map Complex.ofRealHom p ::
      NativeEscapeGeometry.detEquation :: (Finset.univ : Finset (ι × ι)).toList.map
        (fun ij => NativeEscapeGeometry.gramEquation ij.1 ij.2))
    HasProjectiveDegree V (degree s V) ∧
      Real.sqrt (1 + (affineDimension V : ℝ)) * (degree s V : ℝ) ≤
        4*(Fintype.card ι : ℝ)^(2*(Fintype.card ι)^2+1) :=
  quartic_complexity (nativeGeometry ι s b) hd p hp

#print axioms native_frame
#print axioms nativeGeometry
#print axioms group_degree
#print axioms native_quartic_degree
end SixBirdsBH.Limits.NativeDegree
