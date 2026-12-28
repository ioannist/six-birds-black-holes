import SixBirdsBH.Limits.OptimizedBudget.TupleType
import SixBirdsBH.Limits.OptimizedBudget.TupleWalsh
import SixBirdsBH.Limits.OptimizedBudget.WordTypeCounts

/-! Exact finite cardinalities and projection fibers for the actual tuple
histogram targets. Image fullness is earned by a constructed joint word and
site permutations; no projection nonemptiness, uniform-fiber or energy field
is supplied. These finite returns hold for every coefficient matrix, hence
in particular every full-row-rank projection. No entropy/rate/moment result
is asserted here. -/
noncomputable section
open scoped BigOperators Matrix
namespace SixBirdsBH.Limits.OptimizedBudget.TupleTypeFibers
attribute [local instance] Classical.propDecidable
open SixBirdsBH.Evaporation SixBirdsBH.Decoding.PartialCut
open TupleSupport TupleType
variable {W : Type*} [Fintype W] [DecidableEq W] {ell s : ℕ}

/-- The SAME coefficient row map on the local X and Z coordinates. -/
def letterProjection (L : Matrix (Fin s) (Fin ell) (ZMod 2)) (v : Letter ell) : Letter s :=
  fun a=>∑i : Fin ell,L a i • v i

def projectedCounts (L : Matrix (Fin s) (Fin ell) (ZMod 2))
    (counts : Letter ell → ℕ) (v : Letter s) : ℕ :=
  ∑u : {u : Letter ell // letterProjection L u=v},counts u.val

theorem letterProjection_zero (L : Matrix (Fin s) (Fin ell) (ZMod 2)) :
    letterProjection L 0=0 := by
  funext a
  simp only [letterProjection,Pi.zero_apply,smul_zero,Finset.sum_const_zero]

theorem projected_counts_total (L : Matrix (Fin s) (Fin ell) (ZMod 2)) (counts : Letter ell → ℕ) :
    (∑v : Letter s,projectedCounts L counts v)=∑u : Letter ell,counts u := by
  simpa only [projectedCounts,Fintype.sum_sigma] using
    (Equiv.sigmaFiberEquiv (letterProjection L)).sum_comp counts

/-- All rows with these two actual histograms, before the earned Gram proof. -/
def countSet (ell : ℕ) (I : Finset W) (ci cr : Letter ell → ℕ) : Finset (RowTuple W ell) :=
  Finset.univ.filter (HasCounts ell I ci cr)

def classicalSet (m : ℕ) (I : Finset W) (b : ℕ) : Finset (RowTuple W m) :=
  (classicalTarget m I b).image Subtype.val

def quantumSet (m : ℕ) (I : Finset W) (b : ℕ) : Finset (RowTuple W (2*m)) :=
  (quantumTarget m I b).image Subtype.val

def projectionImage (B : Finset (RowTuple W ell))
    (L : Matrix (Fin s) (Fin ell) (ZMod 2)) : Finset (RowTuple W s) :=
  B.image (TupleWalsh.projection L)

theorem projection_coordinates (L : Matrix (Fin s) (Fin ell) (ZMod 2))
    (p : RowTuple W ell) (w : W) :
    coordinates s (TupleWalsh.projection L p) w=letterProjection L (coordinates ell p w) := by
  funext a
  let ev : BinaryLabel W →ₗ[ZMod 2] (ZMod 2 × ZMod 2) :=
    { toFun := fun v=>(v.1 w,v.2 w)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  change ev (∑i,L a i • p i)=∑i,L a i • ev (p i)
  simp only [map_sum,map_smul]

private theorem projected_histogram {T : Type*} [Fintype T]
    (L : Matrix (Fin s) (Fin ell) (ZMod 2)) (f : T → Letter ell) :
    histogram (fun w=>letterProjection L (f w))=projectedCounts L (histogram f) := by
  funext v
  let e : (Σu : {u : Letter ell // letterProjection L u=v},{w : T // f w=u.val}) ≃
      {w : T // letterProjection L (f w)=v} :=
    Equiv.sigmaSubtypeFiberEquivSubtype f (fun _=>Iff.rfl)
  rw [histogram,←Fintype.card_congr e,Fintype.card_sigma]
  rfl

private def joinWords {A : Type*} (I : Finset W) (fi : I → A)
    (fr : ↥(Iᶜ : Finset W) → A) : W → A :=
  fun w=>if h : w∈I then fi ⟨w,h⟩ else fr ⟨w,Finset.mem_compl.mpr h⟩

private theorem joinWords_interior {A : Type*} (I : Finset W) (fi : I → A)
    (fr : ↥(Iᶜ : Finset W) → A) (w : I) : joinWords I fi fr w.val=fi w := by
  simp only [joinWords,dif_pos w.property]

private theorem joinWords_radiation {A : Type*} (I : Finset W) (fi : I → A)
    (fr : ↥(Iᶜ : Finset W) → A) (w : ↥(Iᶜ : Finset W)) : joinWords I fi fr w.val=fr w := by
  have hw : w.val∉I := Finset.mem_compl.mp w.property
  simp only [joinWords,dif_neg hw]

private def fromWords (ell : ℕ) (I : Finset W) (fi : I → Letter ell)
    (fr : ↥(Iᶜ : Finset W) → Letter ell) : RowTuple W ell :=
  (coordinates ell).symm (joinWords I fi fr)

private theorem fromWords_interior (ell : ℕ) (I : Finset W) (fi : I → Letter ell)
    (fr : ↥(Iᶜ : Finset W) → Letter ell) (w : I) :
    coordinates ell (fromWords ell I fi fr) w.val=fi w := by
  rw [fromWords,Equiv.apply_symm_apply]
  exact joinWords_interior I fi fr w

private theorem fromWords_radiation (ell : ℕ) (I : Finset W) (fi : I → Letter ell)
    (fr : ↥(Iᶜ : Finset W) → Letter ell) (w : ↥(Iᶜ : Finset W)) :
    coordinates ell (fromWords ell I fi fr) w.val=fr w := by
  rw [fromWords,Equiv.apply_symm_apply]
  exact joinWords_radiation I fi fr w

private theorem fromWords_counts (ell : ℕ) (I : Finset W) (ci cr : Letter ell → ℕ)
    (fi : WordType I ci) (fr : WordType ↥(Iᶜ : Finset W) cr) :
    HasCounts ell I ci cr (fromWords ell I fi.val fr.val) := by
  have hi : (fun w : I=>coordinates ell (fromWords ell I fi.val fr.val) w.val)=fi.val := by
    funext w; exact fromWords_interior ell I fi.val fr.val w
  have hr : (fun w : ↥(Iᶜ : Finset W)=>coordinates ell (fromWords ell I fi.val fr.val) w.val)=fr.val := by
    funext w; exact fromWords_radiation ell I fi.val fr.val w
  rw [HasCounts,hi,hr]
  exact ⟨fi.property,fr.property⟩

private def countWordsEquiv (ell : ℕ) (I : Finset W) (ci cr : Letter ell → ℕ) :
    ↥(countSet ell I ci cr) ≃ WordType I ci × WordType ↥(Iᶜ : Finset W) cr where
  toFun p := (⟨fun w=>coordinates ell p.val w.val,((Finset.mem_filter.mp p.property).2).1⟩,
    ⟨fun w=>coordinates ell p.val w.val,((Finset.mem_filter.mp p.property).2).2⟩)
  invFun v := ⟨fromWords ell I v.1.val v.2.val,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,fromWords_counts ell I ci cr v.1 v.2⟩⟩
  left_inv p := by
    apply Subtype.ext
    apply (coordinates ell).injective
    funext w
    by_cases hw : w∈I
    · exact fromWords_interior ell I _ _ ⟨w,hw⟩
    · exact fromWords_radiation ell I _ _ ⟨w,Finset.mem_compl.mpr hw⟩
  right_inv v := by
    apply Prod.ext
    · apply Subtype.ext
      funext w
      exact fromWords_interior ell I v.1.val v.2.val w
    · apply Subtype.ext
      funext w
      exact fromWords_radiation ell I v.1.val v.2.val w

/-- Exact product of the TWO full word-type classes, without a Gram filter
loss. Even infeasible histograms are represented by their actual empty type. -/
theorem countSet_card (ell : ℕ) (I : Finset W) (ci cr : Letter ell → ℕ) :
    (countSet ell I ci cr).card=Fintype.card (WordType I ci)*
      Fintype.card (WordType ↥(Iᶜ : Finset W) cr) := by
  rw [←Fintype.card_coe (countSet ell I ci cr),Fintype.card_congr (countWordsEquiv ell I ci cr),
    Fintype.card_prod]

theorem countSet_nonempty (ell : ℕ) (I : Finset W) (ci cr : Letter ell → ℕ)
    (hi : (∑a,ci a)=I.card) (hr : (∑a,cr a)=Iᶜ.card) : (countSet ell I ci cr).Nonempty := by
  obtain ⟨fi⟩ := word_type_nonempty (T:=I) ci (by simpa only [Fintype.card_coe] using hi)
  obtain ⟨fr⟩ := word_type_nonempty (T:=↥(Iᶜ : Finset W)) cr (by simpa only [Fintype.card_coe] using hr)
  exact ⟨fromWords ell I fi.val fr.val,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,fromWords_counts ell I ci cr fi fr⟩⟩

theorem classical_set_eq_countSet (m : ℕ) (hm : 0 < m) (I : Finset W) (b : ℕ)
    (hb : 4^m-1 ≤ b) (hbh : b ≤ I.card) :
    classicalSet m I b=countSet m I (interiorBase m I.card b) (radiationCounts m Iᶜ.card) := by
  ext rows
  constructor
  · intro h
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp h
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hp).2⟩
  · intro h
    have hc := (Finset.mem_filter.mp h).2
    let p : GramTuple W m (isotropicGram m) := ⟨rows,(classical_counts_return m hm I b hb hbh rows hc).2⟩
    exact Finset.mem_image.mpr ⟨p,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc⟩,rfl⟩

theorem quantum_set_eq_countSet (m : ℕ) (hm : 0 < m) (I : Finset W) (b : ℕ)
    (hb : 4^(2*m)-1 ≤ b) (hbh : b ≤ I.card) :
    quantumSet m I b=countSet (2*m) I (quantumCounts m I.card b) (radiationCounts (2*m) Iᶜ.card) := by
  ext rows
  constructor
  · intro h
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp h
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hp).2⟩
  · intro h
    have hc := (Finset.mem_filter.mp h).2
    let p : GramTuple W (2*m) (hyperbolicGram m) := ⟨rows,(quantum_counts_return m hm I b hb hbh rows hc).2⟩
    exact Finset.mem_image.mpr ⟨p,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc⟩,rfl⟩

theorem classical_set_card (m : ℕ) (hm : 0 < m) (I : Finset W) (b : ℕ)
    (hb : 4^m-1 ≤ b) (hbh : b ≤ I.card) :
    (classicalSet m I b).card=Fintype.card (WordType I (interiorBase m I.card b))*
      Fintype.card (WordType ↥(Iᶜ : Finset W) (radiationCounts m Iᶜ.card)) := by
  rw [classical_set_eq_countSet m hm I b hb hbh,countSet_card]

theorem quantum_set_card (m : ℕ) (hm : 0 < m) (I : Finset W) (b : ℕ)
    (hb : 4^(2*m)-1 ≤ b) (hbh : b ≤ I.card) :
    (quantumSet m I b).card=Fintype.card (WordType I (quantumCounts m I.card b))*
      Fintype.card (WordType ↥(Iᶜ : Finset W) (radiationCounts (2*m) Iᶜ.card)) := by
  rw [quantum_set_eq_countSet m hm I b hb hbh,countSet_card]

theorem classical_set_multinomial (m : ℕ) (hm : 0 < m) (I : Finset W) (b : ℕ)
    (hb : 4^m-1 ≤ b) (hbh : b ≤ I.card) :
    (classicalSet m I b).card=Nat.multinomial Finset.univ (interiorBase m I.card b)*
      Nat.multinomial Finset.univ (radiationCounts m Iᶜ.card) := by
  rw [classical_set_card m hm I b hb hbh,
    word_type_card _ (by simpa using classical_interior_total m _ _ hm hbh),
    word_type_card _ (by simpa only [Fintype.card_coe] using radiation_total m Iᶜ.card)]

theorem quantum_set_multinomial (m : ℕ) (hm : 0 < m) (I : Finset W) (b : ℕ)
    (hb : 4^(2*m)-1 ≤ b) (hbh : b ≤ I.card) :
    (quantumSet m I b).card=Nat.multinomial Finset.univ (quantumCounts m I.card b)*
      Nat.multinomial Finset.univ (radiationCounts (2*m) Iᶜ.card) := by
  rw [quantum_set_card m hm I b hb hbh,
    word_type_card _ (by simpa using quantum_interior_total m _ _ hm hb hbh),
    word_type_card _ (by simpa only [Fintype.card_coe] using radiation_total (2*m) Iᶜ.card)]

private theorem complete_projection {T : Type*} [Fintype T]
    (L : Matrix (Fin s) (Fin ell) (ZMod 2)) (c : Letter ell → ℕ)
    (f0 : T → Letter ell) (hf0 : histogram f0=c)
    (u : T → Letter s) (hu : histogram u=projectedCounts L c) :
    ∃ f : T → Letter ell,histogram f=c ∧ ∀w,letterProjection L (f w)=u w := by
  have h0 : histogram (fun w=>letterProjection L (f0 w))=projectedCounts L c := by
    rw [projected_histogram,hf0]
  obtain ⟨e,he⟩ := word_type_permutation (fun w=>letterProjection L (f0 w)) u (h0.trans hu.symm)
  refine ⟨fun w=>f0 (e w),?_,?_⟩
  · exact (histogram_site_permutation f0 e).trans hf0
  · exact congrFun he

/-- Every projected word of the two pushforward compositions lifts to a
whole joint word, by site permutations of an earned joint witness. -/
theorem projectionImage_countSet (ell s : ℕ) (I : Finset W) (ci cr : Letter ell → ℕ)
    (hi : (∑a,ci a)=I.card) (hr : (∑a,cr a)=Iᶜ.card)
    (L : Matrix (Fin s) (Fin ell) (ZMod 2)) :
    projectionImage (countSet ell I ci cr) L=countSet s I (projectedCounts L ci) (projectedCounts L cr) := by
  ext v
  constructor
  · intro hv
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hv
    have hc := (Finset.mem_filter.mp hp).2
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_,?_⟩
    · change histogram (fun w : I=>coordinates s (TupleWalsh.projection L p) w.val)=_
      simp_rw [projection_coordinates]
      rw [projected_histogram,hc.1]
    · change histogram (fun w : ↥(Iᶜ : Finset W)=>coordinates s (TupleWalsh.projection L p) w.val)=_
      simp_rw [projection_coordinates]
      rw [projected_histogram,hc.2]
  · intro hv
    have hvC := (Finset.mem_filter.mp hv).2
    obtain ⟨p0,hp0⟩ := countSet_nonempty ell I ci cr hi hr
    have hp0C := (Finset.mem_filter.mp hp0).2
    obtain ⟨fi,hfi,hfiProj⟩ := complete_projection L ci
      (fun w : I=>coordinates ell p0 w.val) hp0C.1 (fun w : I=>coordinates s v w.val) hvC.1
    obtain ⟨fr,hfr,hfrProj⟩ := complete_projection L cr
      (fun w : ↥(Iᶜ : Finset W)=>coordinates ell p0 w.val) hp0C.2
      (fun w : ↥(Iᶜ : Finset W)=>coordinates s v w.val) hvC.2
    let p := fromWords ell I fi fr
    have hp : HasCounts ell I ci cr p := fromWords_counts ell I ci cr ⟨fi,hfi⟩ ⟨fr,hfr⟩
    have he : TupleWalsh.projection L p=v := by
      apply (coordinates s).injective
      funext w
      rw [projection_coordinates]
      by_cases hw : w∈I
      · change letterProjection L (coordinates ell (fromWords ell I fi fr) (⟨w,hw⟩ : I).val)=_
        rw [fromWords_interior]
        exact hfiProj ⟨w,hw⟩
      · change letterProjection L (coordinates ell (fromWords ell I fi fr)
          (⟨w,Finset.mem_compl.mpr hw⟩ : ↥(Iᶜ : Finset W)).val)=_
        rw [fromWords_radiation]
        exact hfrProj ⟨w,Finset.mem_compl.mpr hw⟩
    exact Finset.mem_image.mpr ⟨p,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩,he⟩

theorem projectionImage_countSet_card (ell s : ℕ) (I : Finset W) (ci cr : Letter ell → ℕ)
    (hi : (∑a,ci a)=I.card) (hr : (∑a,cr a)=Iᶜ.card)
    (L : Matrix (Fin s) (Fin ell) (ZMod 2)) :
    (projectionImage (countSet ell I ci cr) L).card=
      Fintype.card (WordType I (projectedCounts L ci))*
      Fintype.card (WordType ↥(Iᶜ : Finset W) (projectedCounts L cr)) := by
  rw [projectionImage_countSet ell s I ci cr hi hr L,countSet_card]

theorem classical_projection_card (m : ℕ) (hm : 0 < m) (I : Finset W) (b : ℕ)
    (hb : 4^m-1 ≤ b) (hbh : b ≤ I.card) (L : Matrix (Fin s) (Fin m) (ZMod 2)) :
    (projectionImage (classicalSet m I b) L).card=
      Fintype.card (WordType I (projectedCounts L (interiorBase m I.card b)))*
      Fintype.card (WordType ↥(Iᶜ : Finset W) (projectedCounts L (radiationCounts m Iᶜ.card))) := by
  rw [classical_set_eq_countSet m hm I b hb hbh]
  exact projectionImage_countSet_card m s I _ _ (classical_interior_total m _ _ hm hbh) (radiation_total m _) L

theorem quantum_projection_card (m : ℕ) (hm : 0 < m) (I : Finset W) (b : ℕ)
    (hb : 4^(2*m)-1 ≤ b) (hbh : b ≤ I.card) (L : Matrix (Fin s) (Fin (2*m)) (ZMod 2)) :
    (projectionImage (quantumSet m I b) L).card=
      Fintype.card (WordType I (projectedCounts L (quantumCounts m I.card b)))*
      Fintype.card (WordType ↥(Iᶜ : Finset W) (projectedCounts L (radiationCounts (2*m) Iᶜ.card))) := by
  rw [quantum_set_eq_countSet m hm I b hb hbh]
  exact projectionImage_countSet_card (2*m) s I _ _ (quantum_interior_total m _ _ hm hb hbh)
    (radiation_total (2*m) _) L

private def complementEquiv (I : Finset W) : {w : W // w∉I} ≃ ↥(Iᶜ : Finset W) :=
  Equiv.subtypeEquivRight (fun _=>Finset.mem_compl.symm)

private def blockPerm (I : Finset W) (ei : Equiv.Perm I) (er : Equiv.Perm ↥(Iᶜ : Finset W)) :
    Equiv.Perm W :=
  (Equiv.sumCompl (fun w : W=>w∈I)).symm.trans
    ((Equiv.sumCongr ei ((complementEquiv I).trans (er.trans (complementEquiv I).symm))).trans
      (Equiv.sumCompl (fun w : W=>w∈I)))

private theorem blockPerm_interior (I : Finset W) (ei : Equiv.Perm I)
    (er : Equiv.Perm ↥(Iᶜ : Finset W)) (w : I) : blockPerm I ei er w.val=(ei w).val := by
  simp [blockPerm,Equiv.sumCompl,w.property]

private theorem blockPerm_radiation (I : Finset W) (ei : Equiv.Perm I)
    (er : Equiv.Perm ↥(Iᶜ : Finset W)) (w : ↥(Iᶜ : Finset W)) : blockPerm I ei er w.val=(er w).val := by
  have hw : w.val∉I := Finset.mem_compl.mp w.property
  simp [blockPerm,Equiv.sumCompl,complementEquiv,hw]
  apply Subtype.ext
  rfl

private def reindex (ell : ℕ) (e : Equiv.Perm W) : Equiv.Perm (RowTuple W ell) where
  toFun p := (coordinates ell).symm (fun w=>coordinates ell p (e w))
  invFun p := (coordinates ell).symm (fun w=>coordinates ell p (e.symm w))
  left_inv p := by apply (coordinates ell).injective; funext w; simp
  right_inv p := by apply (coordinates ell).injective; funext w; simp

private theorem reindex_coordinate (ell : ℕ) (e : Equiv.Perm W) (p : RowTuple W ell) (w : W) :
    coordinates ell (reindex ell e p) w=coordinates ell p (e w) := by simp [reindex]

private theorem counts_reindex (ell : ℕ) (I : Finset W) (ci cr : Letter ell → ℕ)
    (ei : Equiv.Perm I) (er : Equiv.Perm ↥(Iᶜ : Finset W)) (p : RowTuple W ell) :
    HasCounts ell I ci cr (reindex ell (blockPerm I ei er) p) ↔ HasCounts ell I ci cr p := by
  have hi : (fun w : I=>coordinates ell (reindex ell (blockPerm I ei er) p) w.val)=
      (fun w : I=>coordinates ell p (ei w).val) := by
    funext w
    rw [reindex_coordinate,blockPerm_interior]
  have hr : (fun w : ↥(Iᶜ : Finset W)=>coordinates ell (reindex ell (blockPerm I ei er) p) w.val)=
      (fun w : ↥(Iᶜ : Finset W)=>coordinates ell p (er w).val) := by
    funext w
    rw [reindex_coordinate,blockPerm_radiation]
  unfold HasCounts
  rw [hi,hr]
  have hhi := histogram_site_permutation (fun w : I=>coordinates ell p w.val) ei
  have hhr := histogram_site_permutation (fun w : ↥(Iᶜ : Finset W)=>coordinates ell p w.val) er
  simp only [Function.comp_def] at hhi hhr
  rw [hhi,hhr]

private theorem projection_eq_iff (L : Matrix (Fin s) (Fin ell) (ZMod 2))
    (p q : RowTuple W ell) : TupleWalsh.projection L p=TupleWalsh.projection L q ↔
      ∀w,letterProjection L (coordinates ell p w)=letterProjection L (coordinates ell q w) := by
  constructor
  · intro h w
    simpa only [projection_coordinates] using congrArg (fun v : RowTuple W s=>coordinates s v w) h
  · intro h
    apply (coordinates s).injective
    funext w
    simp only [projection_coordinates]
    exact h w

private theorem projection_reindex_iff (L : Matrix (Fin s) (Fin ell) (ZMod 2))
    (e : Equiv.Perm W) (p q r : RowTuple W ell)
    (hpq : ∀w,letterProjection L (coordinates ell p (e w))=letterProjection L (coordinates ell q w)) :
    TupleWalsh.projection L r=TupleWalsh.projection L p ↔
      TupleWalsh.projection L (reindex ell e r)=TupleWalsh.projection L q := by
  rw [projection_eq_iff,projection_eq_iff]
  constructor
  · intro hr w
    rw [reindex_coordinate]
    exact (hr (e w)).trans (hpq w)
  · intro hr w
    have hh := hr (e.symm w)
    rw [reindex_coordinate,e.apply_symm_apply] at hh
    have hp := hpq (e.symm w)
    rw [e.apply_symm_apply] at hp
    exact hh.trans hp.symm

/-- Constant actual projection fibers, earned by a target-preserving
bijection. No full-rank condition or uniform-fiber premise is necessary. -/
theorem projection_fibers_equal (ell : ℕ) (I : Finset W) (ci cr : Letter ell → ℕ)
    (L : Matrix (Fin s) (Fin ell) (ZMod 2)) (p q : countSet ell I ci cr) :
    Fintype.card {r : countSet ell I ci cr // TupleWalsh.projection L r.val=TupleWalsh.projection L p.val} =
      Fintype.card {r : countSet ell I ci cr // TupleWalsh.projection L r.val=TupleWalsh.projection L q.val} := by
  have hp := (Finset.mem_filter.mp p.property).2
  have hq := (Finset.mem_filter.mp q.property).2
  obtain ⟨ei,hei⟩ := word_type_permutation
    (fun w : I=>letterProjection L (coordinates ell p.val w.val))
    (fun w : I=>letterProjection L (coordinates ell q.val w.val)) (by
      rw [projected_histogram,projected_histogram,hp.1,hq.1])
  obtain ⟨er,her⟩ := word_type_permutation
    (fun w : ↥(Iᶜ : Finset W)=>letterProjection L (coordinates ell p.val w.val))
    (fun w : ↥(Iᶜ : Finset W)=>letterProjection L (coordinates ell q.val w.val)) (by
      rw [projected_histogram,projected_histogram,hp.2,hq.2])
  let e := blockPerm I ei er
  have he (w : W) : letterProjection L (coordinates ell p.val (e w))=
      letterProjection L (coordinates ell q.val w) := by
    by_cases hw : w∈I
    · change letterProjection L (coordinates ell p.val (blockPerm I ei er (⟨w,hw⟩ : I).val))=_
      rw [blockPerm_interior]
      exact congrFun hei ⟨w,hw⟩
    · change letterProjection L (coordinates ell p.val
        (blockPerm I ei er (⟨w,Finset.mem_compl.mpr hw⟩ : ↥(Iᶜ : Finset W)).val))=_
      rw [blockPerm_radiation]
      exact congrFun her ⟨w,Finset.mem_compl.mpr hw⟩
  have hm (r : RowTuple W ell) : r∈countSet ell I ci cr ↔ reindex ell e r∈countSet ell I ci cr := by
    simp only [countSet,Finset.mem_filter,Finset.mem_univ,true_and]
    exact (counts_reindex ell I ci cr ei er r).symm
  let eb : Equiv.Perm (countSet ell I ci cr) := (reindex ell e).subtypeEquiv hm
  have hf (r : countSet ell I ci cr) :
      TupleWalsh.projection L r.val=TupleWalsh.projection L p.val ↔
        TupleWalsh.projection L (eb r).val=TupleWalsh.projection L q.val :=
    projection_reindex_iff L e p.val q.val r.val he
  exact Fintype.card_congr (eb.subtypeEquiv hf)

private theorem fiberCount_card (B : Finset (RowTuple W ell))
    (L : Matrix (Fin s) (Fin ell) (ZMod 2)) (v : RowTuple W s) :
    TupleWalsh.fiberCount B L v=(Fintype.card {p : B // TupleWalsh.projection L p.val=v} : ℝ) := by
  unfold TupleWalsh.fiberCount
  rw [←Finset.sum_coe_sort B]
  rw [Fintype.card_subtype,Finset.card_filter,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro p _
  by_cases h : TupleWalsh.projection L p.val=v <;> simp [h]

/-- Exact energy of the actual histogram target. Its nonemptiness is earned
from the two size equations; projected nonemptiness and regularity are derived. -/
theorem countSet_fiber_energy (ell : ℕ) (I : Finset W) (ci cr : Letter ell → ℕ)
    (hi : (∑a,ci a)=I.card) (hr : (∑a,cr a)=Iᶜ.card)
    (L : Matrix (Fin s) (Fin ell) (ZMod 2)) :
    TupleWalsh.fiberEnergy (countSet ell I ci cr) L=
      ((countSet ell I ci cr).card : ℝ)^2/(projectionImage (countSet ell I ci cr) L).card := by
  let B := countSet ell I ci cr
  let P := projectionImage B L
  obtain ⟨p0,hp0⟩ := countSet_nonempty ell I ci cr hi hr
  let c : ℝ := TupleWalsh.fiberCount B L (TupleWalsh.projection L p0)
  have hconst (v : RowTuple W s) (hv : v∈P) : TupleWalsh.fiberCount B L v=c := by
    obtain ⟨p,hp,hpv⟩ := Finset.mem_image.mp hv
    change TupleWalsh.fiberCount B L v=TupleWalsh.fiberCount B L (TupleWalsh.projection L p0)
    rw [←hpv,fiberCount_card,fiberCount_card]
    exact_mod_cast projection_fibers_equal ell I ci cr L ⟨p,hp⟩ ⟨p0,hp0⟩
  have he (v : RowTuple W s) : TupleWalsh.fiberCount B L v=if v∈P then c else 0 := by
    by_cases hv : v∈P
    · simpa only [if_pos hv] using hconst v hv
    · rw [if_neg hv]
      unfold TupleWalsh.fiberCount
      apply Finset.sum_eq_zero
      intro p hp
      have hn : TupleWalsh.projection L p≠v := fun h=>hv (Finset.mem_image.mpr ⟨p,hp,h⟩)
      exact if_neg hn
  have htotal : (∑v : RowTuple W s,TupleWalsh.fiberCount B L v)=(B.card : ℝ) := by
    unfold TupleWalsh.fiberCount
    rw [Finset.sum_comm]
    simp
  have hPc : (P.card : ℝ)*c=(B.card : ℝ) := by
    simp_rw [he] at htotal
    simpa using htotal
  have hE : TupleWalsh.fiberEnergy B L=(P.card : ℝ)*c^2 := by
    unfold TupleWalsh.fiberEnergy
    simp_rw [he]
    simp
  have hP : P.Nonempty := ⟨TupleWalsh.projection L p0,Finset.mem_image.mpr ⟨p0,hp0,rfl⟩⟩
  have hPn : (P.card : ℝ)≠0 := by exact_mod_cast (Nat.ne_of_gt (Finset.card_pos.mpr hP))
  change TupleWalsh.fiberEnergy B L=(B.card : ℝ)^2/(P.card : ℝ)
  rw [hE,←hPc]
  field_simp [hPn]
  <;> ring

theorem classical_fiber_energy (m : ℕ) (hm : 0 < m) (I : Finset W) (b : ℕ)
    (hb : 4^m-1 ≤ b) (hbh : b ≤ I.card) (L : Matrix (Fin s) (Fin m) (ZMod 2)) :
    TupleWalsh.fiberEnergy (classicalSet m I b) L=
      ((classicalSet m I b).card : ℝ)^2/(projectionImage (classicalSet m I b) L).card := by
  rw [classical_set_eq_countSet m hm I b hb hbh]
  exact countSet_fiber_energy m I _ _ (classical_interior_total m _ _ hm hbh) (radiation_total m _) L

theorem quantum_fiber_energy (m : ℕ) (hm : 0 < m) (I : Finset W) (b : ℕ)
    (hb : 4^(2*m)-1 ≤ b) (hbh : b ≤ I.card) (L : Matrix (Fin s) (Fin (2*m)) (ZMod 2)) :
    TupleWalsh.fiberEnergy (quantumSet m I b) L=
      ((quantumSet m I b).card : ℝ)^2/(projectionImage (quantumSet m I b) L).card := by
  rw [quantum_set_eq_countSet m hm I b hb hbh]
  exact countSet_fiber_energy (2*m) I _ _ (quantum_interior_total m _ _ hm hb hbh)
    (radiation_total (2*m) _) L

end SixBirdsBH.Limits.OptimizedBudget.TupleTypeFibers
