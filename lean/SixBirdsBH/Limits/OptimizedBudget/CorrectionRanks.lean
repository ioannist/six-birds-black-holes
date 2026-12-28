import SixBirdsBH.Limits.OptimizedBudget.CoherentFirstMoment

/-! Exact correction-index difference ranks and their ACTUAL diary/blank-Z
identification. The partition is relative to each fixed original correction
pair, not a replacement random sample space. R=1 and R=2 use ordinary Nat
subtraction and retain their empty rank-two classes. No orbit, uniformity,
second-moment or success premise is supplied. -/
noncomputable section
open scoped BigOperators CharTwo
namespace SixBirdsBH.Limits.OptimizedBudget.CorrectionRanks
attribute [local instance] Classical.propDecidable
open SixBirdsBH.Evaporation SixBirdsBH.Decoding.PartialCut
open SixBirdsBH.Recovery.InputKernel.Witnesses
variable {Z : Type*} [Fintype Z] [DecidableEq Z]

abbrev Correction (Z : Type*) := Z → ZMod 2
abbrev CorrectionPair (Z : Type*) := Correction Z × Correction Z

def difference (base other : CorrectionPair Z) : CorrectionPair Z := base + other

def RankZero (delta : CorrectionPair Z) : Prop := delta = 0
def RankOneX (delta : CorrectionPair Z) : Prop := delta.1 ≠ 0 ∧ delta.2 = 0
def RankOneZ (delta : CorrectionPair Z) : Prop := delta.1 = 0 ∧ delta.2 ≠ 0
def RankOneDiagonal (delta : CorrectionPair Z) : Prop := delta.1 ≠ 0 ∧ delta.2 = delta.1
def RankOne (delta : CorrectionPair Z) : Prop :=
  RankOneX delta ∨ RankOneZ delta ∨ RankOneDiagonal delta
def RankTwo (delta : CorrectionPair Z) : Prop :=
  delta.1 ≠ 0 ∧ delta.2 ≠ 0 ∧ delta.1 ≠ delta.2

private theorem correction_pair_add_self (base : CorrectionPair Z) : base + base = 0 := by
  apply Prod.ext <;> funext z <;> exact CharTwo.add_self_eq_zero _

private def differenceEquiv (base : CorrectionPair Z) : CorrectionPair Z ≃ CorrectionPair Z where
  toFun := difference base
  invFun := difference base
  left_inv other := by
    change base + (base + other) = other
    rw [←add_assoc,correction_pair_add_self,zero_add]
  right_inv other := by
    change base + (base + other) = other
    rw [←add_assoc,correction_pair_add_self,zero_add]

theorem correction_card : Fintype.card (Correction Z) = 2^Fintype.card Z := by
  simp only [Correction,Fintype.card_fun,ZMod.card]

/-- The single rank-zero index is literally the fixed index itself. -/
theorem difference_zero_iff (base other : CorrectionPair Z) :
    RankZero (difference base other) ↔ other = base := by
  have hb : difference base base = 0 := correction_pair_add_self base
  constructor
  · intro h
    apply (differenceEquiv base).injective
    exact h.trans hb.symm
  · rintro rfl
    exact hb

/-- Exhaustive, mutually exclusive ranks; the rank-one orientations are explicit. -/
theorem rank_partition (delta : CorrectionPair Z) :
    (RankZero delta ∨ RankOne delta ∨ RankTwo delta) ∧
      (RankZero delta → ¬RankOne delta ∧ ¬RankTwo delta) ∧
      (RankOne delta → ¬RankTwo delta) := by
  rcases delta with ⟨a,b⟩
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> by_cases hab : a = b <;>
    simp_all [RankZero,RankOne,RankOneX,RankOneZ,RankOneDiagonal,RankTwo,Prod.mk.injEq]

private theorem nonzero_correction_card :
    Fintype.card {a : Correction Z // a ≠ 0} = 2^Fintype.card Z-1 := by
  have h := Fintype.card_subtype_compl (fun a : Correction Z => a = 0)
  simpa only [Fintype.card_subtype_eq,correction_card] using h

private def rankXEquiv : {delta : CorrectionPair Z // RankOneX delta} ≃
    {a : Correction Z // a ≠ 0} where
  toFun delta := ⟨delta.val.1,delta.property.1⟩
  invFun a := ⟨(a.val,0),a.property,rfl⟩
  left_inv delta := Subtype.ext (Prod.ext rfl delta.property.2.symm)
  right_inv _ := rfl

private def rankZEquiv : {delta : CorrectionPair Z // RankOneZ delta} ≃
    {a : Correction Z // a ≠ 0} where
  toFun delta := ⟨delta.val.2,delta.property.2⟩
  invFun a := ⟨(0,a.val),rfl,a.property⟩
  left_inv delta := Subtype.ext (Prod.ext delta.property.1.symm rfl)
  right_inv _ := rfl

private def rankDiagonalEquiv : {delta : CorrectionPair Z // RankOneDiagonal delta} ≃
    {a : Correction Z // a ≠ 0} where
  toFun delta := ⟨delta.val.1,delta.property.1⟩
  invFun a := ⟨(a.val,a.val),a.property,rfl⟩
  left_inv delta := Subtype.ext (Prod.ext rfl delta.property.2.symm)
  right_inv _ := rfl

private theorem rankX_card : Fintype.card {delta : CorrectionPair Z // RankOneX delta} =
    2^Fintype.card Z-1 :=
  (Fintype.card_congr rankXEquiv).trans nonzero_correction_card
private theorem rankZ_card : Fintype.card {delta : CorrectionPair Z // RankOneZ delta} =
    2^Fintype.card Z-1 :=
  (Fintype.card_congr rankZEquiv).trans nonzero_correction_card
private theorem rankDiagonal_card :
    Fintype.card {delta : CorrectionPair Z // RankOneDiagonal delta} = 2^Fintype.card Z-1 :=
  (Fintype.card_congr rankDiagonalEquiv).trans nonzero_correction_card

private theorem disjoint_or_card {T : Type*} [Fintype T] (P Q : T → Prop)
    (h : ∀ t,P t → ¬Q t) :
    Fintype.card {t : T // P t ∨ Q t} =
      Fintype.card {t : T // P t} + Fintype.card {t : T // Q t} := by
  classical
  have hd : Disjoint (Finset.univ.filter P) (Finset.univ.filter Q) := by
    apply Finset.disjoint_left.mpr
    intro t hp hq
    exact h t (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hq).2
  simpa only [Fintype.card_subtype,Finset.filter_or] using Finset.card_union_of_disjoint hd

private theorem rankOne_card : Fintype.card {delta : CorrectionPair Z // RankOne delta} =
    3*(2^Fintype.card Z-1) := by
  have hXZ (delta : CorrectionPair Z) : RankOneX delta → ¬(RankOneZ delta ∨ RankOneDiagonal delta) := by
    rintro ⟨ha,hb⟩ (hz | hd)
    · exact ha hz.1
    · exact ha (hd.2.symm.trans hb)
  have hZD (delta : CorrectionPair Z) : RankOneZ delta → ¬RankOneDiagonal delta := by
    intro hz hd
    exact hd.1 hz.1
  have h := disjoint_or_card (RankOneX (Z:=Z))
    (fun delta=>RankOneZ delta ∨ RankOneDiagonal delta) hXZ
  have h2 := disjoint_or_card _ _ hZD
  have hx := rankX_card (Z:=Z)
  have hz := rankZ_card (Z:=Z)
  have hd := rankDiagonal_card (Z:=Z)
  simp only [←Nat.card_eq_fintype_card] at h h2 hx hz hd
  rw [h2,hx,hz,hd] at h
  simp only [←Nat.card_eq_fintype_card,RankOne]
  omega

private theorem excluding_two_card (a : Correction Z) (ha : a ≠ 0) :
    Fintype.card {b : Correction Z // b ≠ 0 ∧ a ≠ b} =
      Fintype.card (Correction Z)-2 := by
  have he : Finset.univ.filter (fun b : Correction Z => b ≠ 0 ∧ a ≠ b) =
      (Finset.univ.erase 0).erase a := by
    ext b
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_erase]
    have hs : (a ≠ b) ↔ (b ≠ a) := ne_comm
    rw [hs]
    tauto
  rw [Fintype.card_subtype,he,
    Finset.card_erase_of_mem (by simp [ha]),Finset.card_erase_of_mem (Finset.mem_univ 0)]
  simp only [Finset.card_univ]
  omega

private def rankTwoEquiv : {delta : CorrectionPair Z // RankTwo delta} ≃
    Σ a : {a : Correction Z // a ≠ 0}, {b : Correction Z // b ≠ 0 ∧ a.val ≠ b} where
  toFun delta := ⟨⟨delta.val.1,delta.property.1⟩,
    ⟨delta.val.2,delta.property.2.1,delta.property.2.2⟩⟩
  invFun p := ⟨(p.1.val,p.2.val),p.1.property,p.2.property.1,p.2.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem rankTwo_card : Fintype.card {delta : CorrectionPair Z // RankTwo delta} =
    (2^Fintype.card Z-1)*(2^Fintype.card Z-2) := by
  rw [Fintype.card_congr rankTwoEquiv,Fintype.card_sigma]
  have hc (a : {a : Correction Z // a ≠ 0}) :
      Fintype.card {b : Correction Z // b ≠ 0 ∧ a.val ≠ b} =
        Fintype.card (Correction Z)-2 := excluding_two_card a.val a.property
  simp_rw [hc]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  rw [nonzero_correction_card,correction_card]
  norm_cast

private theorem shifted_count (base : CorrectionPair Z) (P : CorrectionPair Z → Prop) :
    Fintype.card {other : CorrectionPair Z // P (difference base other)} =
      Fintype.card {delta : CorrectionPair Z // P delta} :=
  Fintype.card_congr ((differenceEquiv base).subtypeEquiv (fun _ => Iff.rfl))

/-- Counts are over the ACTUAL second correction index relative to each fixed
first index. All three rank-one orientations and the empty R=1/2 cases remain. -/
theorem correction_rank_counts (base : CorrectionPair Z) :
    Fintype.card {other : CorrectionPair Z // RankZero (difference base other)} = 1 ∧
    Fintype.card {other : CorrectionPair Z // RankOneX (difference base other)} = 2^Fintype.card Z-1 ∧
    Fintype.card {other : CorrectionPair Z // RankOneZ (difference base other)} = 2^Fintype.card Z-1 ∧
    Fintype.card {other : CorrectionPair Z // RankOneDiagonal (difference base other)} = 2^Fintype.card Z-1 ∧
    Fintype.card {other : CorrectionPair Z // RankOne (difference base other)} = 3*(2^Fintype.card Z-1) ∧
    Fintype.card {other : CorrectionPair Z // RankTwo (difference base other)} =
      (2^Fintype.card Z-1)*(2^Fintype.card Z-2) := by
  simp_rw [shifted_count]
  refine ⟨?_,rankX_card,rankZ_card,rankDiagonal_card,rankOne_card,rankTwo_card⟩
  simpa only [←Nat.card_eq_fintype_card,RankZero] using
    Fintype.card_subtype_eq (0 : CorrectionPair Z)

universe u
variable {D F Z' : Type u} [Fintype D] [DecidableEq D]
  [Fintype F] [DecidableEq F] [Fintype Z'] [DecidableEq Z']

/-- The physical blank-only map is injective on the ORIGINAL correction functions. -/
theorem blankCorrection_injective :
    Function.Injective (blankCorrection (D:=D) (F:=F) (Z:=Z')) := by
  intro eta theta h
  funext z
  exact congrArg (fun v : BinaryLabel (ClassicalWires D F Z') => v.2 (.inr (.inr z))) h

private theorem blankCorrection_zero :
    blankCorrection (D:=D) (F:=F) (0 : Correction Z') = 0 := by
  apply Prod.ext
  · rfl
  · funext w
    rcases w with d | (f | z) <;> rfl

theorem blankCorrection_add (eta theta : Correction Z') :
    blankCorrection (D:=D) (F:=F) (eta+theta) = blankCorrection eta + blankCorrection theta := by
  apply Prod.ext
  · simp [blankCorrection]
  · funext w
    rcases w with d | (f | z) <;> simp [blankCorrection]

theorem blankCorrection_nonzero_iff (eta : Correction Z') :
    blankCorrection (D:=D) (F:=F) eta ≠ 0 ↔ eta ≠ 0 := by
  have he : blankCorrection (D:=D) (F:=F) eta = 0 ↔ eta = 0 := by
    rw [←blankCorrection_zero]
    exact blankCorrection_injective.eq_iff
  exact not_congr he

theorem blankCorrection_ne_iff (eta theta : Correction Z') :
    blankCorrection (D:=D) (F:=F) eta ≠ blankCorrection theta ↔ eta ≠ theta :=
  not_congr blankCorrection_injective.eq_iff

/-- The actual corrected-axis difference is exactly its blank correction. -/
theorem corrected_axis_difference (axis : Bool) (d : D) (eta theta : Correction Z') :
    (correctedAxisFor (F:=F) axis d eta).val + (correctedAxisFor (F:=F) axis d theta).val =
      blankCorrection (eta+theta) := by
  change (diaryAxis axis d+blankCorrection eta)+(diaryAxis axis d+blankCorrection theta) = _
  rw [blankCorrection_add]
  calc
    _ = (diaryAxis axis d+diaryAxis axis d)+(blankCorrection eta+blankCorrection theta) := by abel
    _ = _ := by rw [binary_add_self_zero,zero_add]

private theorem corrected_axis_blank_pairing (axis : Bool) (d : D)
    (eta theta : Correction Z') :
    labelPairing (correctedAxisFor (F:=F) axis d eta).val
      (blankCorrection (D:=D) (F:=F) theta) = 0 := by
  have hd : labelPairing (diaryAxis (F:=F) (Z:=Z') axis d) (blankCorrection theta) = 0 :=
    (pairing_symm _ _).trans ((diaryAxis_blank_orthogonal axis d) _ (blankCorrection_mem theta))
  change labelPairing (diaryAxis axis d+blankCorrection eta) (blankCorrection theta) = 0
  simp only [map_add,LinearMap.add_apply]
  rw [hd,blank_pairing_zero _ _ (blankCorrection_mem eta) (blankCorrection_mem theta),zero_add]

/-- All FOUR cross-Gram entries of two actual corrected diary pairs. -/
theorem corrected_pair_gram (d : D) (eta theta : CorrectionPair Z') :
    let p := correctedAntiPair (F:=F) d eta
    let q := correctedAntiPair (F:=F) d theta
    labelPairing p.val.1 q.val.1 = 0 ∧ labelPairing p.val.1 q.val.2 = 1 ∧
      labelPairing p.val.2 q.val.1 = 1 ∧ labelPairing p.val.2 q.val.2 = 0 := by
  dsimp only
  refine ⟨correctedAxisFor_pairing_zero false d eta.1 theta.1,?_,?_,
    correctedAxisFor_pairing_zero true d eta.2 theta.2⟩
  · exact (correctedAntiPair (F:=F) d (eta.1,theta.2)).property
  · exact (pairing_symm _ _).trans (correctedAntiPair (F:=F) d (theta.1,eta.2)).property

/-- Literal radical decomposition, all decorated-orbit premises, and the
exact nonzero/distinct function criteria. No channel or uniformity premise. -/
theorem corrected_pair_radical_facts (d : D) (base other : CorrectionPair Z') :
    let p := correctedAntiPair (F:=F) d base
    let q := correctedAntiPair (F:=F) d other
    let delta := difference base other
    let a := blankCorrection (D:=D) (F:=F) delta.1
    let b := blankCorrection (D:=D) (F:=F) delta.2
    q.val.1 = p.val.1+a ∧ q.val.2 = p.val.2+b ∧
      labelPairing p.val.1 a = 0 ∧ labelPairing p.val.2 a = 0 ∧
      labelPairing p.val.1 b = 0 ∧ labelPairing p.val.2 b = 0 ∧
      labelPairing a b = 0 ∧ (a ≠ 0 ↔ delta.1 ≠ 0) ∧
      (b ≠ 0 ↔ delta.2 ≠ 0) ∧ (a ≠ b ↔ delta.1 ≠ delta.2) := by
  dsimp only
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · change (correctedAxisFor false d other.1).val =
      (correctedAxisFor false d base.1).val+blankCorrection (base.1+other.1)
    rw [←corrected_axis_difference false d base.1 other.1,
      ←add_assoc,binary_add_self_zero,zero_add]
  · change (correctedAxisFor true d other.2).val =
      (correctedAxisFor true d base.2).val+blankCorrection (base.2+other.2)
    rw [←corrected_axis_difference true d base.2 other.2,
      ←add_assoc,binary_add_self_zero,zero_add]
  · exact corrected_axis_blank_pairing false d base.1 _
  · exact corrected_axis_blank_pairing true d base.2 _
  · exact corrected_axis_blank_pairing false d base.1 _
  · exact corrected_axis_blank_pairing true d base.2 _
  · exact blank_pairing_zero _ _ (blankCorrection_mem _) (blankCorrection_mem _)
  · exact blankCorrection_nonzero_iff _
  · exact blankCorrection_nonzero_iff _
  · exact blankCorrection_ne_iff _ _

end SixBirdsBH.Limits.OptimizedBudget.CorrectionRanks
