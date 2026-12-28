import SixBirdsBH.Limits.OptimizedBudget.AntiPair
import SixBirdsBH.Limits.OptimizedBudget.Ball

/-! Shared interior support of a PAIR, counted with the actual local alphabet16.
The15 nonzero local choices occupy each union-support site once. Anticommuting
pairs form a subset, so their additional constraint can only reduce this count.
-/
noncomputable section
open scoped BigOperators
namespace SixBirdsBH.Limits.OptimizedBudget.PairBall
attribute [local instance] Classical.propDecidable
open SixBirdsBH.Evaporation SixBirdsBH.Decoding.PartialCut
variable {W : Type*} [Fintype W] [DecidableEq W]

abbrev PairLabel (W : Type*) := BinaryLabel W × BinaryLabel W

def unionSupport (I : Finset W) (v : PairLabel W) : Finset W :=
  interiorSupport I v.1 ∪ interiorSupport I v.2

def volume (N t b : ℕ) : ℕ :=
  16^t * (∑ j ∈ Finset.range (b+1), (N-t).choose j * 15^j)

private abbrev Local := (ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2)
private def coordinates : PairLabel W ≃ (W → Local) where
  toFun v w := ((v.1.1 w,v.1.2 w),(v.2.1 w,v.2.2 w))
  invFun f := ((fun w => (f w).1.1,fun w => (f w).1.2),
    (fun w => (f w).2.1,fun w => (f w).2.2))
  left_inv v := by rcases v with ⟨⟨a,b⟩,⟨c,d⟩⟩; rfl
  right_inv f := by
    funext w
    rfl

private theorem coordinates_nonzero (v : PairLabel W) (w : W) :
    coordinates v w ≠ 0 ↔
      (v.1.1 w ≠ 0 ∨ v.1.2 w ≠ 0) ∨ (v.2.1 w ≠ 0 ∨ v.2.2 w ≠ 0) := by
  change ((v.1.1 w,v.1.2 w),(v.2.1 w,v.2.2 w)) ≠
    (((0 : ZMod 2),0),(0,0)) ↔ _
  simp only [ne_eq,Prod.mk.injEq,not_and_or]

private theorem support_mem (I : Finset W) (v : PairLabel W) (w : W) :
    w ∈ unionSupport I v ↔ w ∈ I ∧ coordinates v w ≠ 0 := by
  rw [coordinates_nonzero]
  simp only [unionSupport,interiorSupport,Finset.mem_union,Finset.mem_filter]
  tauto

private theorem support_subset (I : Finset W) (v : PairLabel W) :
    unionSupport I v ⊆ I :=
  Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)

private def Allowed (I S : Finset W) (w : W) (v : Local) : Prop :=
  (w ∈ S → v ≠ 0) ∧ (w ∈ I → w ∉ S → v = 0)

private theorem support_eq_iff_allowed (I S : Finset W) (hSI : S ⊆ I)
    (v : PairLabel W) :
    unionSupport I v = S ↔ ∀ w, Allowed I S w (coordinates v w) := by
  constructor
  · intro he w
    constructor
    · intro hw
      exact ((support_mem I v w).mp (he.symm ▸ hw)).2
    · intro hwI hwS
      by_contra hn
      exact hwS (he ▸ (support_mem I v w).mpr ⟨hwI,hn⟩)
  · intro h
    ext w
    rw [support_mem]
    constructor
    · rintro ⟨hwI,hn⟩
      by_contra hwS
      exact hn ((h w).2 hwI hwS)
    · intro hwS
      exact ⟨hSI hwS,(h w).1 hwS⟩

private def supportFiberEquiv (I S : Finset W) (hSI : S ⊆ I) :
    {v : PairLabel W // unionSupport I v = S} ≃
      ((w : W) → {v : Local // Allowed I S w v}) :=
  ((coordinates (W:=W)).subtypeEquiv (support_eq_iff_allowed I S hSI)).trans
    Equiv.subtypePiEquivPi

private theorem local_nonzero_card : Fintype.card {v : Local // v ≠ 0} = 15 := by
  have h := Fintype.card_subtype_compl (fun v : Local => v = 0)
  simpa [Local,Fintype.card_prod,ZMod.card] using h

private theorem allowed_card (I S : Finset W) (hSI : S ⊆ I) (w : W) :
    Fintype.card {v : Local // Allowed I S w v} =
      if w ∈ I then (if w ∈ S then 15 else 1) else 16 := by
  by_cases hi : w ∈ I
  · by_cases hs : w ∈ S
    · simpa [Allowed,hi,hs] using local_nonzero_card
    · simp [Allowed,hi,hs]
  · have hs : w ∉ S := fun h => hi (hSI h)
    simp [Allowed,hi,hs,Local,Fintype.card_prod,ZMod.card]

private theorem exact_support_card (I S : Finset W) (hSI : S ⊆ I) :
    Fintype.card {v : PairLabel W // unionSupport I v = S} =
      16^(Iᶜ.card) * 15^S.card := by
  rw [Fintype.card_congr (supportFiberEquiv I S hSI),Fintype.card_pi]
  simp_rw [allowed_card I S hSI]
  have hI : Finset.univ.filter (fun w : W => w ∈ I) = I := by ext w; simp
  have hIc : Finset.univ.filter (fun w : W => w ∉ I) = Iᶜ := by ext w; simp
  have hS : I.filter (fun w => w ∈ S) = S := by
    ext w
    simp only [Finset.mem_filter]
    exact ⟨And.right,fun hw => ⟨hSI hw,hw⟩⟩
  rw [Finset.prod_ite,hI,hIc,Finset.prod_ite,hS]
  simp [mul_comm]

private abbrev BoundedSupports (I : Finset W) (b : ℕ) :=
  {S : Finset W // S ⊆ I ∧ S.card ≤ b}

private def fullBallFiberEquiv (I : Finset W) (b : ℕ) :
    (Σ S : BoundedSupports I b, {v : PairLabel W // unionSupport I v = S.val}) ≃
      {v : PairLabel W // (unionSupport I v).card ≤ b} :=
  Equiv.sigmaSubtypeFiberEquivSubtype (unionSupport I) (fun v =>
    ⟨fun h => ⟨support_subset I v,h⟩,fun h => h.2⟩)

private theorem truncate_choose_sum (m b : ℕ) :
    (∑ j ∈ Finset.range (m+1), if j ≤ b then m.choose j * 15^j else 0) =
      ∑ j ∈ Finset.range (b+1), m.choose j * 15^j := by
  by_cases hb : b ≤ m
  · have hsub : Finset.range (b+1) ⊆ Finset.range (m+1) :=
      Finset.range_mono (Nat.succ_le_succ hb)
    calc
      _ = ∑ j ∈ Finset.range (b+1), if j ≤ b then m.choose j * 15^j else 0 := by
        symm
        apply Finset.sum_subset hsub
        intro j _ hj
        have hn : ¬ j ≤ b := by simpa only [Finset.mem_range,Nat.lt_succ_iff] using hj
        simp [hn]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [if_pos (Nat.le_of_lt_succ (Finset.mem_range.mp hj))]
  · have hmb : m ≤ b := by omega
    have hsub : Finset.range (m+1) ⊆ Finset.range (b+1) :=
      Finset.range_mono (Nat.succ_le_succ hmb)
    calc
      _ = ∑ j ∈ Finset.range (m+1), m.choose j * 15^j := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [if_pos ((Nat.le_of_lt_succ (Finset.mem_range.mp hj)).trans hmb)]
      _ = _ := by
        apply Finset.sum_subset hsub
        intro j _ hj
        have hlt : m < j := by simpa only [Finset.mem_range,Nat.lt_succ_iff,not_le] using hj
        simp [Nat.choose_eq_zero_of_lt hlt]

private theorem bounded_support_sum (I : Finset W) (b : ℕ) :
    (∑ S : BoundedSupports I b, 15^S.val.card) =
      ∑ j ∈ Finset.range (b+1), I.card.choose j * 15^j := by
  calc
    _ = ∑ S ∈ I.powerset.filter (fun S => S.card ≤ b), 15^S.card :=
      (Finset.sum_subtype _ (fun S : Finset W => by simp) (fun S : Finset W => 15^S.card)).symm
    _ = ∑ S ∈ I.powerset, if S.card ≤ b then 15^S.card else 0 := by rw [Finset.sum_filter]
    _ = ∑ j ∈ Finset.range (I.card+1), I.card.choose j *
        (if j ≤ b then 15^j else 0) := by
      simpa only [nsmul_eq_mul] using
        (Finset.sum_powerset_apply_card (x:=I) (fun j => if j ≤ b then (15:ℕ)^j else 0))
    _ = _ := by
      simp_rw [mul_ite,mul_zero]
      exact truncate_choose_sum I.card b

/-- Full pair count: zero and commuting pairs are included in this UPPER carrier. -/
theorem full_pair_ball_card (I : Finset W) (b : ℕ) :
    Fintype.card {v : PairLabel W // (unionSupport I v).card ≤ b} =
      16^(Fintype.card W-I.card) *
        (∑ j ∈ Finset.range (b+1), I.card.choose j * 15^j) := by
  rw [←Fintype.card_congr (fullBallFiberEquiv I b),Fintype.card_sigma]
  have hf (S : BoundedSupports I b) :
      Fintype.card {v : PairLabel W // unionSupport I v = S.val} =
        16^(Iᶜ.card) * 15^S.val.card := exact_support_card I S.val S.property.1
  simp_rw [hf]
  rw [←Finset.mul_sum,bounded_support_sum,Finset.card_compl]

theorem anti_pair_ball_card_le (I : Finset W) (b : ℕ) :
    Fintype.card {q : AntiPair W // (unionSupport I q.val).card ≤ b} ≤
      16^(Fintype.card W-I.card) *
        (∑ j ∈ Finset.range (b+1), I.card.choose j * 15^j) := by
  rw [←full_pair_ball_card I b]
  let f : {q : AntiPair W // (unionSupport I q.val).card ≤ b} →
      {v : PairLabel W // (unionSupport I v).card ≤ b} := fun q => ⟨q.val.val,q.property⟩
  apply Fintype.card_le_of_injective f
  intro p q h
  apply Subtype.ext
  apply Subtype.ext
  exact congrArg (fun r : {v : PairLabel W // (unionSupport I v).card ≤ b}=>r.val) h

theorem anti_pair_ball_volume_le (I : Finset W) (b : ℕ) :
    Fintype.card {q : AntiPair W // (unionSupport I q.val).card ≤ b} ≤
      volume (Fintype.card W) (Fintype.card W-I.card) b := by
  have hI : I.card ≤ Fintype.card W := Finset.card_le_univ I
  simpa only [volume,Nat.sub_sub_self hI] using anti_pair_ball_card_le I b

end SixBirdsBH.Limits.OptimizedBudget.PairBall
