import SixBirdsBH.Limits.RecoveryFailure.Single
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Logic.Equiv.Basic

/-! Exact nonzero Pauli balls for ADAPTIVELY selected interior sites.
Radiation coordinates are free; the occupied interior sites are counted once
by their exact support, rather than by overlapping fixed access subsets. -/
noncomputable section
open scoped BigOperators
namespace SixBirdsBH.Limits.OptimizedBudget
attribute [local instance] Classical.propDecidable
open SixBirdsBH.Evaporation SixBirdsBH.Decoding.PartialCut
open SixBirdsBH.Limits.EarlyClassical
variable {W : Type*} [Fintype W] [DecidableEq W]

def interiorSupport (I : Finset W) (v : BinaryLabel W) : Finset W :=
  I.filter (fun w => v.1 w ≠ 0 ∨ v.2 w ≠ 0)

def ball (I : Finset W) (b : ℕ) : Finset (BinaryLabel W) :=
  Finset.univ.filter (fun v => v ≠ 0 ∧ (interiorSupport I v).card ≤ b)

def volume (N t b : ℕ) : ℕ :=
  4^t * (∑ j ∈ Finset.range (b+1), (N-t).choose j * 3^j) - 1

theorem mem_ball (I : Finset W) (b : ℕ) (v : BinaryLabel W) :
    v ∈ ball I b ↔ v ≠ 0 ∧ (interiorSupport I v).card ≤ b := by
  simp only [ball, Finset.mem_filter, Finset.mem_univ, true_and]

@[simp] theorem interiorSupport_zero (I : Finset W) :
    interiorSupport I (0 : BinaryLabel W) = ∅ := by
  simp [interiorSupport]

private abbrev Local := ZMod 2 × ZMod 2

private def coordinates : BinaryLabel W ≃ (W → Local) where
  toFun v w := (v.1 w,v.2 w)
  invFun f := (fun w => (f w).1,fun w => (f w).2)
  left_inv v := by cases v; rfl
  right_inv f := by funext w; exact Prod.eta _

private theorem coordinates_nonzero (v : BinaryLabel W) (w : W) :
    coordinates v w ≠ 0 ↔ v.1 w ≠ 0 ∨ v.2 w ≠ 0 := by
  change (v.1 w,v.2 w) ≠ ((0 : ZMod 2),0) ↔ _
  constructor
  · intro h
    by_cases hx : v.1 w = 0
    · right
      intro hz
      exact h (Prod.ext hx hz)
    · exact Or.inl hx
  · rintro (hx | hz) he
    · exact hx (congrArg Prod.fst he)
    · exact hz (congrArg Prod.snd he)

private theorem support_mem (I : Finset W) (v : BinaryLabel W) (w : W) :
    w ∈ interiorSupport I v ↔ w ∈ I ∧ coordinates v w ≠ 0 := by
  rw [coordinates_nonzero]
  simp only [interiorSupport, Finset.mem_filter]

private def Allowed (I S : Finset W) (w : W) (v : Local) : Prop :=
  (w ∈ S → v ≠ 0) ∧ (w ∈ I → w ∉ S → v = 0)

private theorem support_eq_iff_allowed (I S : Finset W) (hSI : S ⊆ I)
    (v : BinaryLabel W) :
    interiorSupport I v = S ↔ ∀ w, Allowed I S w (coordinates v w) := by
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

/-- Each support fiber is an actual product of its per-site choices. -/
private def supportFiberEquiv (I S : Finset W) (hSI : S ⊆ I) :
    {v : BinaryLabel W // interiorSupport I v = S} ≃
      ((w : W) → {v : Local // Allowed I S w v}) :=
  ((coordinates (W:=W)).subtypeEquiv (support_eq_iff_allowed I S hSI)).trans
    Equiv.subtypePiEquivPi

private theorem local_nonzero_card : Fintype.card {v : Local // v ≠ 0} = 3 := by
  have h := Fintype.card_subtype_compl (fun v : Local => v = 0)
  simpa [Local, Fintype.card_prod, ZMod.card] using h

private theorem allowed_card (I S : Finset W) (hSI : S ⊆ I) (w : W) :
    Fintype.card {v : Local // Allowed I S w v} =
      if w ∈ I then (if w ∈ S then 3 else 1) else 4 := by
  by_cases hi : w ∈ I
  · by_cases hs : w ∈ S
    · simpa [Allowed,hi,hs] using local_nonzero_card
    · simp [Allowed,hi,hs]
  · have hs : w ∉ S := fun h => hi (hSI h)
    simp [Allowed,hi,hs,Local,Fintype.card_prod,ZMod.card]

theorem exact_support_card (I S : Finset W) (hSI : S ⊆ I) :
    Fintype.card {v : BinaryLabel W // interiorSupport I v = S} =
      4^(Iᶜ.card) * 3^S.card := by
  rw [Fintype.card_congr (supportFiberEquiv I S hSI), Fintype.card_pi]
  simp_rw [allowed_card I S hSI]
  have hI : Finset.univ.filter (fun w : W => w ∈ I) = I := by ext w; simp
  have hIc : Finset.univ.filter (fun w : W => w ∉ I) = Iᶜ := by ext w; simp
  have hS : I.filter (fun w => w ∈ S) = S := by
    ext w
    simp only [Finset.mem_filter]
    exact ⟨And.right,fun hw => ⟨hSI hw,hw⟩⟩
  rw [Finset.prod_ite, hI, hIc, Finset.prod_ite, hS]
  simp [mul_comm]

private abbrev BoundedSupports (I : Finset W) (b : ℕ) :=
  {S : Finset W // S ⊆ I ∧ S.card ≤ b}

private def fullBallFiberEquiv (I : Finset W) (b : ℕ) :
    (Σ S : BoundedSupports I b, {v : BinaryLabel W // interiorSupport I v = S.val}) ≃
      {v : BinaryLabel W // (interiorSupport I v).card ≤ b} :=
  Equiv.sigmaSubtypeFiberEquivSubtype (interiorSupport I) (fun v =>
    ⟨fun h => ⟨Finset.filter_subset _ _,h⟩,fun h => h.2⟩)

private theorem truncate_choose_sum (m b : ℕ) :
    (∑ j ∈ Finset.range (m+1), if j ≤ b then m.choose j * 3^j else 0) =
      ∑ j ∈ Finset.range (b+1), m.choose j * 3^j := by
  by_cases hb : b ≤ m
  · have hsub : Finset.range (b+1) ⊆ Finset.range (m+1) :=
      Finset.range_mono (Nat.succ_le_succ hb)
    calc
      _ = ∑ j ∈ Finset.range (b+1), if j ≤ b then m.choose j * 3^j else 0 := by
        symm
        apply Finset.sum_subset hsub
        intro j _ hj
        have hn : ¬ j ≤ b := by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hj
        simp [hn]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [if_pos (Nat.le_of_lt_succ (Finset.mem_range.mp hj))]
  · have hmb : m ≤ b := by omega
    have hsub : Finset.range (m+1) ⊆ Finset.range (b+1) :=
      Finset.range_mono (Nat.succ_le_succ hmb)
    calc
      _ = ∑ j ∈ Finset.range (m+1), m.choose j * 3^j := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [if_pos ((Nat.le_of_lt_succ (Finset.mem_range.mp hj)).trans hmb)]
      _ = _ := by
        apply Finset.sum_subset hsub
        intro j _ hj
        have hlt : m < j := by simpa only [Finset.mem_range, Nat.lt_succ_iff, not_le] using hj
        simp [Nat.choose_eq_zero_of_lt hlt]

private theorem bounded_support_sum (I : Finset W) (b : ℕ) :
    (∑ S : BoundedSupports I b, 3^S.val.card) =
      ∑ j ∈ Finset.range (b+1), I.card.choose j * 3^j := by
  calc
    _ = ∑ S ∈ I.powerset.filter (fun S => S.card ≤ b), 3^S.card :=
      (Finset.sum_subtype _ (fun S : Finset W => by simp) (fun S : Finset W => 3^S.card)).symm
    _ = ∑ S ∈ I.powerset, if S.card ≤ b then 3^S.card else 0 := by
      rw [Finset.sum_filter]
    _ = ∑ j ∈ Finset.range (I.card+1), I.card.choose j *
        (if j ≤ b then 3^j else 0) := by
      simpa only [nsmul_eq_mul] using
        (Finset.sum_powerset_apply_card (x:=I) (fun j => if j ≤ b then (3:ℕ)^j else 0))
    _ = _ := by
      simp_rw [mul_ite, mul_zero]
      exact truncate_choose_sum I.card b

theorem full_ball_card (I : Finset W) (b : ℕ) :
    Fintype.card {v : BinaryLabel W // (interiorSupport I v).card ≤ b} =
      4^(Iᶜ.card) * (∑ j ∈ Finset.range (b+1), I.card.choose j * 3^j) := by
  rw [← Fintype.card_congr (fullBallFiberEquiv I b), Fintype.card_sigma]
  have hf (S : BoundedSupports I b) :
      Fintype.card {v : BinaryLabel W // interiorSupport I v = S.val} =
        4^(Iᶜ.card) * 3^S.val.card := exact_support_card I S.val S.property.1
  simp_rw [hf]
  rw [← Finset.mul_sum, bounded_support_sum]

/-- The identity is removed ONCE from the full interior-weight ball. -/
theorem ball_card (I : Finset W) (b : ℕ) :
    (ball I b).card = 4^(Fintype.card W-I.card) *
      (∑ j ∈ Finset.range (b+1), I.card.choose j * 3^j) - 1 := by
  let all := Finset.univ.filter (fun v : BinaryLabel W => (interiorSupport I v).card ≤ b)
  have hz : (0 : BinaryLabel W) ∈ all := by simp [all]
  have he : ball I b = all.erase 0 := by
    ext v
    simp [ball,all,and_comm]
  rw [he, Finset.card_erase_of_mem hz]
  have hcard : all.card = Fintype.card {v : BinaryLabel W // (interiorSupport I v).card ≤ b} :=
    (Fintype.card_subtype _).symm
  rw [hcard,full_ball_card,Finset.card_compl]

theorem ball_card_volume (I : Finset W) (b : ℕ) :
    (ball I b).card = volume (Fintype.card W) (Fintype.card W-I.card) b := by
  rw [ball_card]
  unfold volume
  have hI : I.card ≤ Fintype.card W := Finset.card_le_univ I
  rw [Nat.sub_sub_self hI]

end SixBirdsBH.Limits.OptimizedBudget
