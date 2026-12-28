import SixBirdsBH.Limits.OptimizedBudget.PairType
import SixBirdsBH.Limits.OptimizedBudget.PairWalsh

/-! Regular X/Z/X+Z projection fibers are EARNED by site permutations of the
same two explicit histograms. All objects below are the actual global target;
there is no uniform-fiber, desired-energy or success premise. -/
noncomputable section
open scoped BigOperators
namespace SixBirdsBH.Limits.OptimizedBudget.PairType
attribute [local instance] Classical.propDecidable
open SixBirdsBH.Evaporation SixBirdsBH.Decoding.PartialCut
variable {W : Type*} [Fintype W] [DecidableEq W]

/-- Forgetting the earned anti-pair proof retains each literal pair once. -/
def pairSet (I : Finset W) (b : ℕ) : Finset (PairBall.PairLabel W) :=
  (target I b).image Subtype.val

theorem mem_pairSet_iff (I : Finset W) (b : ℕ) (hb : 15≤b) (hbh : b≤I.card)
    (p : PairBall.PairLabel W) : p∈pairSet I b ↔ HasCounts I b p := by
  constructor
  · intro hp
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
    exact (Finset.mem_filter.mp hq).2
  · intro hp
    let q : AntiPair W := ⟨p,(counts_return I b hb hbh p hp).2⟩
    exact Finset.mem_image.mpr ⟨q,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩,rfl⟩

private theorem histogram_comp {T : Type*} [Fintype T]
    (e : Equiv.Perm T) (f : T → Letter) (a : Letter) :
    histogram (fun w => f (e w)) a = histogram f a :=
  Fintype.card_congr (e.subtypeEquiv (fun _ => Iff.rfl))

private theorem projected_fiber_card {T V : Type*} [Fintype T] [Fintype V]
    (f : T → Letter) (ell : Letter → V) (v : V) :
    Fintype.card {w : T // ell (f w)=v} =
      ∑ a : {a : Letter // ell a=v},histogram f a.val := by
  let e : (Σ a : {a : Letter // ell a=v},{w : T // f w=a.val}) ≃
      {w : T // ell (f w)=v} :=
    Equiv.sigmaSubtypeFiberEquivSubtype f (fun _ => Iff.rfl)
  rw [← Fintype.card_congr e,Fintype.card_sigma]
  rfl

/-- Same actual joint histogram earns a permutation matching any projected word. -/
private theorem projection_permutation {T V : Type*} [Fintype T] [Fintype V]
    (f g : T → Letter) (hfg : ∀a,histogram f a=histogram g a) (ell : Letter → V) :
    ∃ e : Equiv.Perm T,∀w,ell (g (e w))=ell (f w) := by
  have hc (v : V) : Fintype.card {w : T // ell (f w)=v} =
      Fintype.card {w : T // ell (g w)=v} := by
    rw [projected_fiber_card,projected_fiber_card]
    simp_rw [hfg]
  let ef (v : V) : {w : T // ell (f w)=v} ≃ {w : T // ell (g w)=v} :=
    Fintype.equivOfCardEq (hc v)
  exact ⟨Equiv.ofFiberEquiv ef,Equiv.ofFiberEquiv_map ef⟩

private def complementEquiv (I : Finset W) : {w : W // w∉I} ≃ ↥(Iᶜ : Finset W) :=
  Equiv.subtypeEquivRight (fun _ => Finset.mem_compl.symm)

private def blockPerm (I : Finset W) (ei : Equiv.Perm I) (er : Equiv.Perm ↥(Iᶜ : Finset W)) :
    Equiv.Perm W :=
  (Equiv.sumCompl (fun w : W => w∈I)).symm.trans
    ((Equiv.sumCongr ei ((complementEquiv I).trans (er.trans (complementEquiv I).symm))).trans
      (Equiv.sumCompl (fun w : W => w∈I)))

private theorem blockPerm_interior (I : Finset W) (ei : Equiv.Perm I)
    (er : Equiv.Perm ↥(Iᶜ : Finset W)) (w : I) : blockPerm I ei er w.val = (ei w).val := by
  simp [blockPerm,Equiv.sumCompl,w.property]

private theorem blockPerm_radiation (I : Finset W) (ei : Equiv.Perm I)
    (er : Equiv.Perm ↥(Iᶜ : Finset W)) (w : ↥(Iᶜ : Finset W)) : blockPerm I ei er w.val = (er w).val := by
  have hw : w.val∉I := Finset.mem_compl.mp w.property
  simp [blockPerm,Equiv.sumCompl,complementEquiv,hw]
  apply Subtype.ext
  rfl

private def reindex (e : Equiv.Perm W) : Equiv.Perm (PairBall.PairLabel W) where
  toFun p := coordinates.symm (fun w => coordinates p (e w))
  invFun p := coordinates.symm (fun w => coordinates p (e.symm w))
  left_inv p := by apply coordinates.injective; funext w; simp
  right_inv p := by apply coordinates.injective; funext w; simp

private theorem reindex_coordinate (e : Equiv.Perm W) (p : PairBall.PairLabel W) (w : W) :
    coordinates (reindex e p) w = coordinates p (e w) := by simp [reindex]

private theorem counts_reindex (I : Finset W) (b : ℕ)
    (ei : Equiv.Perm I) (er : Equiv.Perm ↥(Iᶜ : Finset W)) (p : PairBall.PairLabel W) :
    HasCounts I b (reindex (blockPerm I ei er) p) ↔ HasCounts I b p := by
  have hi : (fun w : I => coordinates (reindex (blockPerm I ei er) p) w.val) =
      (fun w : I => coordinates p (ei w).val) := by
    funext w
    rw [reindex_coordinate,blockPerm_interior]
  have hr : (fun w : ↥(Iᶜ : Finset W) => coordinates (reindex (blockPerm I ei er) p) w.val) =
      (fun w : ↥(Iᶜ : Finset W) => coordinates p (er w).val) := by
    funext w
    rw [reindex_coordinate,blockPerm_radiation]
  unfold HasCounts
  rw [hi,hr]
  simp_rw [histogram_comp ei (fun w : I=>coordinates p w.val),
    histogram_comp er (fun w : ↥(Iᶜ : Finset W)=>coordinates p w.val)]

private def letterProjection (a : Fin 3) (v : Letter) : ZMod 2 × ZMod 2 :=
  ![v.1,v.2,v.1+v.2] a

private theorem projection_coordinates (a : Fin 3) (p : PairBall.PairLabel W) (w : W) :
    ((PairWalsh.projection a p).1 w,(PairWalsh.projection a p).2 w) =
      letterProjection a (coordinates p w) := by
  fin_cases a <;> simp [PairWalsh.projection,letterProjection,coordinates]

private theorem projection_eq_iff (a : Fin 3) (p q : PairBall.PairLabel W) :
    PairWalsh.projection a p=PairWalsh.projection a q ↔
      ∀w,letterProjection a (coordinates p w)=letterProjection a (coordinates q w) := by
  constructor
  · intro h w
    rw [← projection_coordinates,← projection_coordinates,h]
  · intro h
    apply Prod.ext <;> funext w
    · exact congrArg Prod.fst (by simpa only [←projection_coordinates] using h w)
    · exact congrArg Prod.snd (by simpa only [←projection_coordinates] using h w)

private theorem projection_reindex_iff (a : Fin 3) (e : Equiv.Perm W)
    (p q r : PairBall.PairLabel W)
    (hpq : ∀w,letterProjection a (coordinates p (e w))=letterProjection a (coordinates q w)) :
    PairWalsh.projection a r=PairWalsh.projection a p ↔
      PairWalsh.projection a (reindex e r)=PairWalsh.projection a q := by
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

/-- An actual target-preserving bijection, not an assumed regular-fiber law. -/
theorem projection_fibers_equal (I : Finset W) (b : ℕ) (hb : 15≤b) (hbh : b≤I.card)
    (a : Fin 3) (p q : pairSet I b) :
    Fintype.card {r : pairSet I b // PairWalsh.projection a r.val=PairWalsh.projection a p.val} =
      Fintype.card {r : pairSet I b // PairWalsh.projection a r.val=PairWalsh.projection a q.val} := by
  have hp := (mem_pairSet_iff I b hb hbh p.val).mp p.property
  have hq := (mem_pairSet_iff I b hb hbh q.val).mp q.property
  obtain ⟨ei,hei⟩ := projection_permutation
    (fun w : I => coordinates q.val w.val) (fun w : I => coordinates p.val w.val)
    (fun v => (hq v).1.trans (hp v).1.symm) (letterProjection a)
  obtain ⟨er,her⟩ := projection_permutation
    (fun w : ↥(Iᶜ : Finset W) => coordinates q.val w.val) (fun w : ↥(Iᶜ : Finset W) => coordinates p.val w.val)
    (fun v => (hq v).2.trans (hp v).2.symm) (letterProjection a)
  let e := blockPerm I ei er
  have he (w : W) : letterProjection a (coordinates p.val (e w)) =
      letterProjection a (coordinates q.val w) := by
    by_cases hw : w∈I
    · change letterProjection a (coordinates p.val (blockPerm I ei er (⟨w,hw⟩ : I).val)) = _
      rw [blockPerm_interior]
      exact hei ⟨w,hw⟩
    · change letterProjection a (coordinates p.val
        (blockPerm I ei er (⟨w,Finset.mem_compl.mpr hw⟩ : ↥(Iᶜ : Finset W)).val)) = _
      rw [blockPerm_radiation]
      exact her ⟨w,Finset.mem_compl.mpr hw⟩
  have hm (r : PairBall.PairLabel W) : r∈pairSet I b ↔ reindex e r∈pairSet I b := by
    rw [mem_pairSet_iff I b hb hbh,mem_pairSet_iff I b hb hbh]
    exact (counts_reindex I b ei er r).symm
  let eb : Equiv.Perm (pairSet I b) := (reindex e).subtypeEquiv hm
  have hf (r : pairSet I b) :
      PairWalsh.projection a r.val=PairWalsh.projection a p.val ↔
        PairWalsh.projection a (eb r).val=PairWalsh.projection a q.val :=
    projection_reindex_iff a e p.val q.val r.val he
  exact Fintype.card_congr (eb.subtypeEquiv hf)

def projectedImage (I : Finset W) (b : ℕ) (a : Fin 3) : Finset (BinaryLabel W) :=
  (pairSet I b).image (PairWalsh.projection a)

private theorem fiberCount_card (B : Finset (PairBall.PairLabel W)) (a : Fin 3)
    (x : BinaryLabel W) : PairWalsh.fiberCount B a x =
      (Fintype.card {p : B // PairWalsh.projection a p.val=x} : ℝ) := by
  unfold PairWalsh.fiberCount
  rw [← Finset.sum_coe_sort B]
  rw [Fintype.card_subtype,Finset.card_filter,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro p _
  by_cases h : PairWalsh.projection a p.val=x <;> simp [h]

/-- Exact actual marginal energy M^2/P, earned from the constructed permutations. -/
theorem fiber_energy_return (I : Finset W) (b : ℕ) (hb : 15≤b) (hbh : b≤I.card) (a : Fin 3) :
    PairWalsh.fiberEnergy (pairSet I b) a =
      ((pairSet I b).card : ℝ)^2 / ((projectedImage I b a).card : ℝ) := by
  let B := pairSet I b
  let P := projectedImage I b a
  have hB : B.Nonempty := (target_nonempty I b hb hbh).image Subtype.val
  obtain ⟨p0,hp0⟩ := hB
  let c : ℝ := PairWalsh.fiberCount B a (PairWalsh.projection a p0)
  have hconst (x : BinaryLabel W) (hx : x∈P) : PairWalsh.fiberCount B a x=c := by
    obtain ⟨p,hp,hpx⟩ := Finset.mem_image.mp hx
    change PairWalsh.fiberCount B a x=PairWalsh.fiberCount B a (PairWalsh.projection a p0)
    rw [←hpx,fiberCount_card,fiberCount_card]
    exact_mod_cast projection_fibers_equal I b hb hbh a ⟨p,hp⟩ ⟨p0,hp0⟩
  have he (x : BinaryLabel W) : PairWalsh.fiberCount B a x=if x∈P then c else 0 := by
    by_cases hx : x∈P
    · simpa only [if_pos hx] using hconst x hx
    · rw [if_neg hx]
      unfold PairWalsh.fiberCount
      apply Finset.sum_eq_zero
      intro p hp
      have hn : PairWalsh.projection a p≠x := fun h => hx (Finset.mem_image.mpr ⟨p,hp,h⟩)
      exact if_neg hn
  have htotal : (∑ x : BinaryLabel W,PairWalsh.fiberCount B a x)=(B.card : ℝ) := by
    unfold PairWalsh.fiberCount
    rw [Finset.sum_comm]
    simp
  have hPc : (P.card : ℝ)*c=(B.card : ℝ) := by
    simp_rw [he] at htotal
    simpa using htotal
  have hE : PairWalsh.fiberEnergy B a=(P.card : ℝ)*c^2 := by
    unfold PairWalsh.fiberEnergy
    simp_rw [he]
    simp
  have hP : P.Nonempty := ⟨PairWalsh.projection a p0,Finset.mem_image.mpr ⟨p0,hp0,rfl⟩⟩
  have hPn : (P.card : ℝ)≠0 := by exact_mod_cast (Nat.ne_of_gt (Finset.card_pos.mpr hP))
  change PairWalsh.fiberEnergy B a=(B.card : ℝ)^2/(P.card : ℝ)
  rw [hE,←hPc]
  field_simp [hPn]
  <;> ring

end SixBirdsBH.Limits.OptimizedBudget.PairType
