import SixBirdsBH.Limits.OptimizedBudget.PairTypeFibers
import SixBirdsBH.Limits.OptimizedBudget.WordTypeCounts

/-! Exact word-type cardinality returns for the actual joint target and all
three actual projection images. Image fullness is constructed from a target
witness and same-fiber site permutations; it is not an admission premise. -/
noncomputable section
open scoped BigOperators
namespace SixBirdsBH.Limits.OptimizedBudget.PairType
attribute [local instance] Classical.propDecidable
open SixBirdsBH.Evaporation SixBirdsBH.Decoding.PartialCut
variable {W : Type*} [Fintype W] [DecidableEq W]

abbrev MarginalLetter := ZMod 2 × ZMod 2

def marginalLetter (a : Fin 3) (v : Letter) : MarginalLetter := ![v.1,v.2,v.1+v.2] a

def projectedCounts (a : Fin 3) (counts : Letter → ℕ) (v : MarginalLetter) : ℕ :=
  ∑ u : {u : Letter // marginalLetter a u=v},counts u.val

theorem projected_counts_total (a : Fin 3) (counts : Letter → ℕ) :
    (∑ v : MarginalLetter,projectedCounts a counts v)=∑ u : Letter,counts u := by
  simpa only [projectedCounts,Fintype.sum_sigma] using
    (Equiv.sigmaFiberEquiv (marginalLetter a)).sum_comp counts

private def joinWords {A : Type*} (I : Finset W) (fi : I → A)
    (fr : ↥(Iᶜ : Finset W) → A) : W → A :=
  fun w => if h : w∈I then fi ⟨w,h⟩ else fr ⟨w,Finset.mem_compl.mpr h⟩

private theorem joinWords_interior {A : Type*} (I : Finset W) (fi : I → A)
    (fr : ↥(Iᶜ : Finset W) → A) (w : I) : joinWords I fi fr w.val=fi w := by
  simp only [joinWords,dif_pos w.property]

private theorem joinWords_radiation {A : Type*} (I : Finset W) (fi : I → A)
    (fr : ↥(Iᶜ : Finset W) → A) (w : ↥(Iᶜ : Finset W)) : joinWords I fi fr w.val=fr w := by
  have hw : w.val∉I := Finset.mem_compl.mp w.property
  simp only [joinWords,dif_neg hw]

private def fromWords (I : Finset W) (fi : I → Letter)
    (fr : ↥(Iᶜ : Finset W) → Letter) : PairBall.PairLabel W :=
  coordinates.symm (joinWords I fi fr)

private theorem fromWords_interior (I : Finset W) (fi : I → Letter)
    (fr : ↥(Iᶜ : Finset W) → Letter) (w : I) : coordinates (fromWords I fi fr) w.val=fi w := by
  rw [fromWords,Equiv.apply_symm_apply]
  exact joinWords_interior I fi fr w

private theorem fromWords_radiation (I : Finset W) (fi : I → Letter)
    (fr : ↥(Iᶜ : Finset W) → Letter) (w : ↥(Iᶜ : Finset W)) :
    coordinates (fromWords I fi fr) w.val=fr w := by
  rw [fromWords,Equiv.apply_symm_apply]
  exact joinWords_radiation I fi fr w

private def jointWordsEquiv (I : Finset W) (b : ℕ) (hb : 15≤b) (hbh : b≤I.card) :
    ↥(target I b) ≃ WordType I (interiorCounts I.card b) ×
      WordType ↥(Iᶜ : Finset W) (radiationCounts Iᶜ.card) where
  toFun p :=
    (⟨fun w => coordinates p.val.val w.val,by
      funext a
      exact ((Finset.mem_filter.mp p.property).2 a).1⟩,
     ⟨fun w => coordinates p.val.val w.val,by
      funext a
      exact ((Finset.mem_filter.mp p.property).2 a).2⟩)
  invFun v := by
    let p := fromWords I v.1.val v.2.val
    have hp : HasCounts I b p := by
      intro a
      have hi : (fun w : I => coordinates p w.val)=v.1.val := by
        funext w
        exact fromWords_interior I v.1.val v.2.val w
      have hr : (fun w : ↥(Iᶜ : Finset W) => coordinates p w.val)=v.2.val := by
        funext w
        exact fromWords_radiation I v.1.val v.2.val w
      exact ⟨by rw [hi]; exact congrFun v.1.property a,
        by rw [hr]; exact congrFun v.2.property a⟩
    exact ⟨⟨p,(counts_return I b hb hbh p hp).2⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩⟩
  left_inv p := by
    apply Subtype.ext
    apply Subtype.ext
    apply coordinates.injective
    funext w
    by_cases hw : w∈I
    · exact fromWords_interior I (fun v : I => coordinates p.val.val v.val)
        (fun v : ↥(Iᶜ : Finset W) => coordinates p.val.val v.val) ⟨w,hw⟩
    · exact fromWords_radiation I (fun v : I => coordinates p.val.val v.val)
        (fun v : ↥(Iᶜ : Finset W) => coordinates p.val.val v.val)
        ⟨w,Finset.mem_compl.mpr hw⟩
  right_inv v := by
    apply Prod.ext
    · apply Subtype.ext
      funext w
      exact fromWords_interior I v.1.val v.2.val w
    · apply Subtype.ext
      funext w
      exact fromWords_radiation I v.1.val v.2.val w

/-- Exact full joint histogram classes; the anti restriction was earned before this map. -/
theorem target_card_return (I : Finset W) (b : ℕ) (hb : 15≤b) (hbh : b≤I.card) :
    (target I b).card =
      Fintype.card (WordType I (interiorCounts I.card b)) *
        Fintype.card (WordType ↥(Iᶜ : Finset W) (radiationCounts Iᶜ.card)) := by
  rw [← Fintype.card_coe (target I b),Fintype.card_congr (jointWordsEquiv I b hb hbh),
    Fintype.card_prod]

theorem pairSet_card_return (I : Finset W) (b : ℕ) (hb : 15≤b) (hbh : b≤I.card) :
    (pairSet I b).card =
      Fintype.card (WordType I (interiorCounts I.card b)) *
        Fintype.card (WordType ↥(Iᶜ : Finset W) (radiationCounts Iᶜ.card)) := by
  rw [pairSet,Finset.card_image_of_injective _ Subtype.val_injective]
  exact target_card_return I b hb hbh

private def singleCoordinates : BinaryLabel W ≃ (W → MarginalLetter) where
  toFun v w := (v.1 w,v.2 w)
  invFun f := (fun w => (f w).1,fun w => (f w).2)
  left_inv v := by cases v; rfl
  right_inv f := by funext w; exact Prod.eta _

private theorem projectionCoordinates (a : Fin 3) (p : PairBall.PairLabel W) :
    singleCoordinates (PairWalsh.projection a p) = fun w => marginalLetter a (coordinates p w) := by
  funext w
  fin_cases a <;> simp [singleCoordinates,PairWalsh.projection,marginalLetter,coordinates]

private theorem projected_histogram {T : Type*} [Fintype T] (a : Fin 3) (f : T → Letter) :
    OptimizedBudget.histogram (fun w => marginalLetter a (f w)) =
      projectedCounts a (OptimizedBudget.histogram f) := by
  funext v
  let e : (Σ u : {u : Letter // marginalLetter a u=v},{w : T // f w=u.val}) ≃
      {w : T // marginalLetter a (f w)=v} :=
    Equiv.sigmaSubtypeFiberEquivSubtype f (fun _ => Iff.rfl)
  rw [OptimizedBudget.histogram,← Fintype.card_congr e,Fintype.card_sigma]
  rfl

/-- Completion is produced from the actual source type, using counted projected fibers. -/
private theorem complete_projection {T : Type*} [Fintype T] (a : Fin 3)
    (counts : Letter → ℕ) (f0 : T → Letter) (hf0 : OptimizedBudget.histogram f0=counts)
    (u : T → MarginalLetter) (hu : OptimizedBudget.histogram u=projectedCounts a counts) :
    ∃ f : T → Letter,OptimizedBudget.histogram f=counts ∧
      ∀w,marginalLetter a (f w)=u w := by
  have h0 : OptimizedBudget.histogram (fun w => marginalLetter a (f0 w)) =
      projectedCounts a counts := by rw [projected_histogram,hf0]
  obtain ⟨e,he⟩ := word_type_permutation (fun w => marginalLetter a (f0 w)) u (h0.trans hu.symm)
  refine ⟨fun w => f0 (e w),?_,?_⟩
  · exact (histogram_site_permutation f0 e).trans hf0
  · exact congrFun he

def HasProjectedCounts (I : Finset W) (b : ℕ) (a : Fin 3) (x : BinaryLabel W) : Prop :=
  OptimizedBudget.histogram (fun w : I => singleCoordinates x w.val) =
      projectedCounts a (interiorCounts I.card b) ∧
    OptimizedBudget.histogram (fun w : ↥(Iᶜ : Finset W) => singleCoordinates x w.val) =
      projectedCounts a (radiationCounts Iᶜ.card)

/-- Every projected word of these TWO pushforward histogram types is attained;
this is the full image assertion, not just constant fibers inside a smaller image. -/
theorem mem_projectedImage_iff (I : Finset W) (b : ℕ) (hb : 15≤b) (hbh : b≤I.card)
    (a : Fin 3) (x : BinaryLabel W) :
    x∈projectedImage I b a ↔ HasProjectedCounts I b a x := by
  constructor
  · intro hx
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
    have hc := (mem_pairSet_iff I b hb hbh p).mp hp
    have hi : OptimizedBudget.histogram (fun w : I => coordinates p w.val) =
        interiorCounts I.card b := funext (fun v => (hc v).1)
    have hr : OptimizedBudget.histogram (fun w : ↥(Iᶜ : Finset W) => coordinates p w.val) =
        radiationCounts Iᶜ.card := funext (fun v => (hc v).2)
    constructor
    · change OptimizedBudget.histogram (fun w : I => singleCoordinates (PairWalsh.projection a p) w.val)=_
      rw [projectionCoordinates,projected_histogram,hi]
    · change OptimizedBudget.histogram (fun w : ↥(Iᶜ : Finset W) =>
        singleCoordinates (PairWalsh.projection a p) w.val)=_
      rw [projectionCoordinates,projected_histogram,hr]
  · rintro ⟨hxi,hxr⟩
    obtain ⟨p0,hp0⟩ := counts_exists I b hb hbh
    have h0i : OptimizedBudget.histogram (fun w : I => coordinates p0 w.val)=
        interiorCounts I.card b := funext (fun v => (hp0 v).1)
    have h0r : OptimizedBudget.histogram (fun w : ↥(Iᶜ : Finset W) => coordinates p0 w.val)=
        radiationCounts Iᶜ.card := funext (fun v => (hp0 v).2)
    obtain ⟨fi,hfi,hfiProj⟩ := complete_projection a (interiorCounts I.card b)
      (fun w : I => coordinates p0 w.val) h0i (fun w : I => singleCoordinates x w.val) hxi
    obtain ⟨fr,hfr,hfrProj⟩ := complete_projection a (radiationCounts Iᶜ.card)
      (fun w : ↥(Iᶜ : Finset W) => coordinates p0 w.val) h0r
      (fun w : ↥(Iᶜ : Finset W) => singleCoordinates x w.val) hxr
    let p := fromWords I fi fr
    have hp : HasCounts I b p := by
      intro v
      have hi : (fun w : I => coordinates p w.val)=fi := by
        funext w; exact fromWords_interior I fi fr w
      have hr : (fun w : ↥(Iᶜ : Finset W) => coordinates p w.val)=fr := by
        funext w; exact fromWords_radiation I fi fr w
      exact ⟨by rw [hi]; exact congrFun hfi v,by rw [hr]; exact congrFun hfr v⟩
    have he : PairWalsh.projection a p=x := by
      apply singleCoordinates.injective
      rw [projectionCoordinates]
      funext w
      by_cases hw : w∈I
      · change marginalLetter a (coordinates (fromWords I fi fr) (⟨w,hw⟩ : I).val)=_
        rw [fromWords_interior]
        exact hfiProj ⟨w,hw⟩
      · change marginalLetter a (coordinates (fromWords I fi fr)
          (⟨w,Finset.mem_compl.mpr hw⟩ : ↥(Iᶜ : Finset W)).val)=_
        rw [fromWords_radiation]
        exact hfrProj ⟨w,Finset.mem_compl.mpr hw⟩
    exact Finset.mem_image.mpr ⟨p,(mem_pairSet_iff I b hb hbh p).mpr hp,he⟩

private def imageWordsEquiv (I : Finset W) (b : ℕ) (hb : 15≤b) (hbh : b≤I.card) (a : Fin 3) :
    ↥(projectedImage I b a) ≃
      WordType I (projectedCounts a (interiorCounts I.card b)) ×
        WordType ↥(Iᶜ : Finset W) (projectedCounts a (radiationCounts Iᶜ.card)) where
  toFun x :=
    (⟨fun w => singleCoordinates x.val w.val,
      ((mem_projectedImage_iff I b hb hbh a x.val).mp x.property).1⟩,
     ⟨fun w => singleCoordinates x.val w.val,
      ((mem_projectedImage_iff I b hb hbh a x.val).mp x.property).2⟩)
  invFun v := by
    let x := singleCoordinates.symm (joinWords I v.1.val v.2.val)
    have hx : HasProjectedCounts I b a x := by
      have hi : (fun w : I => singleCoordinates x w.val)=v.1.val := by
        funext w
        simp only [x,Equiv.apply_symm_apply]
        exact joinWords_interior I v.1.val v.2.val w
      have hr : (fun w : ↥(Iᶜ : Finset W) => singleCoordinates x w.val)=v.2.val := by
        funext w
        simp only [x,Equiv.apply_symm_apply]
        exact joinWords_radiation I v.1.val v.2.val w
      unfold HasProjectedCounts
      rw [hi,hr]
      exact ⟨v.1.property,v.2.property⟩
    exact ⟨x,(mem_projectedImage_iff I b hb hbh a x).mpr hx⟩
  left_inv x := by
    apply Subtype.ext
    apply singleCoordinates.injective
    funext w
    change joinWords I (fun v : I => singleCoordinates x.val v.val)
      (fun v : ↥(Iᶜ : Finset W) => singleCoordinates x.val v.val) w=singleCoordinates x.val w
    by_cases hw : w∈I
    · exact joinWords_interior I _ _ ⟨w,hw⟩
    · exact joinWords_radiation I _ _ ⟨w,Finset.mem_compl.mpr hw⟩
  right_inv v := by
    apply Prod.ext
    · apply Subtype.ext
      funext w
      change joinWords I v.1.val v.2.val w.val=v.1.val w
      exact joinWords_interior I v.1.val v.2.val w
    · apply Subtype.ext
      funext w
      change joinWords I v.1.val v.2.val w.val=v.2.val w
      exact joinWords_radiation I v.1.val v.2.val w

/-- Exact full projected histogram class cards, on both physical wire blocks. -/
theorem projectedImage_card_return (I : Finset W) (b : ℕ) (hb : 15≤b) (hbh : b≤I.card) (a : Fin 3) :
    (projectedImage I b a).card =
      Fintype.card (WordType I (projectedCounts a (interiorCounts I.card b))) *
        Fintype.card (WordType ↥(Iᶜ : Finset W) (projectedCounts a (radiationCounts Iᶜ.card))) := by
  rw [← Fintype.card_coe (projectedImage I b a),
    Fintype.card_congr (imageWordsEquiv I b hb hbh a),Fintype.card_prod]

end SixBirdsBH.Limits.OptimizedBudget.PairType
