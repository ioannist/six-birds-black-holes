import SixBirdsBH.Decoding.Surrogate.SharpnessAllN

/-! Literal-clause bridges beyond the selected mode-parametric erasure API.
The SAME constructed route controls both costs and length. Hom-set naturality
is literal equality on vertex maps, not naturality of a chosen optimizer. -/
noncomputable section
namespace SixBirdsBH.Decoding.T8
open SixBirdsBH.Decoding.SurrogatePackaging SixBirdsBH.Decoding.SurrogatePackaging.PathCompletion
variable {X Y Z : Type}

theorem suffix_all_modes (d : Dissimilarity X) (l : List X) :
    ∀ a x,x∈a::l → (a::l).Nodup →
      ∃ t,(x::t).Nodup ∧ finish x t=finish a l ∧
        (∀ m,cost m d x t≤cost m d a l) ∧ t.length≤l.length := by
  classical
  induction l with
  | nil =>
    intro a x hx hn
    have hx' : x=a := by simpa using hx
    subst x
    exact ⟨[],by simp,rfl,fun _ => le_rfl,le_rfl⟩
  | cons b l ih =>
    intro a x hx hn
    by_cases hxa : x=a
    · subst x
      exact ⟨b::l,hn,rfl,fun _ => le_rfl,le_rfl⟩
    · have hx' : x∈b::l := (List.mem_cons.mp hx).resolve_left hxa
      obtain ⟨t,ht,he,hc,hl⟩ := ih b x hx' (List.nodup_cons.mp hn).2
      refine ⟨t,ht,he,?_,le_trans hl (by simp)⟩
      intro m
      exact le_trans (hc m) (right_le_combine m (d.nonnegative a b))

/-- One witness, simultaneously for additive and bottleneck cost. -/
theorem erase_loops_simultaneously (d : Dissimilarity X) (l : List X) :
    ∀ x,∃ r,(x::r).Nodup ∧ finish x r=finish x l ∧
      (∀ m,cost m d x r≤cost m d x l) ∧ r.length≤l.length := by
  classical
  induction l with
  | nil => intro x;exact ⟨[],by simp,rfl,fun _ => le_rfl,le_rfl⟩
  | cons y l ih =>
    intro x
    obtain ⟨r,hn,he,hc,hl⟩ := ih y
    by_cases hx : x∈y::r
    · obtain ⟨t,ht,het,hct,hlt⟩ := suffix_all_modes d r y x hx hn
      refine ⟨t,ht,het.trans he,?_,?_⟩
      · intro m
        exact le_trans (le_trans (hct m) (hc m)) (right_le_combine m (d.nonnegative x y))
      · exact le_trans (le_trans hlt hl) (by simp)
    · refine ⟨y::r,List.nodup_cons.mpr ⟨hx,hn⟩,he,?_,by simpa using hl⟩
      intro m
      exact combine_mono m le_rfl (hc m)

theorem reflection_target_naturality [Fintype X] (m : Mode)
    (d : Dissimilarity X) (e : Dissimilarity Y) (h : Dissimilarity Z)
    (he : TriangleLaw m e) (hh : TriangleLaw m h)
    (f : NonexpansiveMap (completion m d) e) (g : NonexpansiveMap e h) :
    NonexpansiveMap.comp ((reflectionHomEquiv m d e he) f) g =
      (reflectionHomEquiv m d h hh) (NonexpansiveMap.comp f g) := by
  apply NonexpansiveMap.ext
  intro x
  rfl

theorem reflection_source_naturality [Fintype X] [Fintype Y] (m : Mode)
    (d : Dissimilarity X) (e : Dissimilarity Y) (h : Dissimilarity Z)
    (hh : TriangleLaw m h) (g : NonexpansiveMap d e)
    (f : NonexpansiveMap (completion m e) h) :
    (reflectionHomEquiv m d h hh) (NonexpansiveMap.comp (completionMap m g) f) =
      NonexpansiveMap.comp g ((reflectionHomEquiv m e h hh) f) := by
  apply NonexpansiveMap.ext
  intro x
  rfl

#print axioms suffix_all_modes
#print axioms erase_loops_simultaneously
#print axioms reflection_target_naturality
#print axioms reflection_source_naturality
end SixBirdsBH.Decoding.T8
