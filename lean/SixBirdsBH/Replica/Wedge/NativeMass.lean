import SixBirdsBH.Replica.Wedge.Rows

/-! Positive discrepancy under the UNCONDITIONED original native-history
law, with the independent full diary/formation prior. All history counting
uses owned cardinality/uniform-mass formulas and symbolic finite sums.
Only Fin 4 witness words and small explicit tag carriers are split. No
NativeWord/NativeHistory space is enumerated. Compiler repair/checks are
root-owned. The selected source of Rows remains a different law. -/
noncomputable section
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

namespace SixBirdsBH.Replica.Wedge
attribute [local instance] Classical.propDecidable
open SixBirdsBH.Evaporation SixBirdsBH.Prediction
open SixBirdsBH.Prediction.EntropyConditional
open SixBirdsBH.Limits.NativeWordSource
open SixBirdsBH.Limits.Hiddenness
open SixBirdsBH.Limits.EarlyClassical (eventMass eventMass_push)
open SixBirdsBH.Singularity.Crowding (TV TV_nonneg TV_positivePart)

theorem wedge_wire_card : Fintype.card W = 3 := by
  simpa only [Fintype.card_fin] using Fintype.card_congr order

theorem wedge_alphabet_card : Fintype.card (NativeLetter W) = 15 := by
  rw [native_alphabet_card, wedge_wire_card]

theorem wedge_native_word_card : Fintype.card (NativeWord W 8) = 15^8 := by
  rw [native_word_card, wedge_wire_card]

theorem wedge_suffix_card : Fintype.card (NativeSuffix order zeroDepth) = 1 := by
  rw [native_suffix_card]
  simp [zeroDepth]

theorem wedge_history_card : Fintype.card History = 15^8 := by
  change Fintype.card (NativeWord W 8 × NativeSuffix order zeroDepth) = _
  rw [Fintype.card_prod, wedge_native_word_card, wedge_suffix_card, Nat.mul_one]

/-- Literal syntax injection, proved by the first actual native letter.
This is neither a matrix-image count nor an assumed state distinction. -/
theorem history_injective : Function.Injective history := by
  intro v w he
  have hfirst : prepWord v 0 = prepWord w 0 :=
    congrArg (fun h : History => h.1 0) he
  fin_cases v <;> fin_cases w <;>
    simp_all [prepWord, hWire, aWire, bWire]

def witnessMass : ℝ := ((15 : ℝ)^8)⁻¹

theorem witnessMass_pos : 0 < witnessMass := by
  unfold witnessMass
  positivity

theorem native_history_atom (h : History) :
    (nativeHistoryLaw order 8 zeroDepth).mass h = witnessMass := by
  simp only [nativeHistoryLaw, FiniteLaw.uniform, wedge_history_card,
    witnessMass, Nat.cast_pow, Nat.cast_ofNat]

/-- The ACTUAL product source, expressed as uniform syntax on its product
carrier. Its product factorization and unchanged history marginal are earned
below; this does not rename FinalChannelSource.scheduleLaw. -/
def iidLaw : FiniteLaw Host := FiniteLaw.uniform Host

theorem iid_mass_factor (h : History) (flags : Catalog) :
    iidLaw.mass (h,flags) =
      (nativeHistoryLaw order 8 zeroDepth).mass h *
        (NativeRows.classicalPrior (D:=D) (F:=F)).mass flags := by
  simp only [iidLaw, Host, nativeHistoryLaw, NativeRows.classicalPrior,
    FiniteLaw.uniform, Fintype.card_prod, Nat.cast_mul, mul_inv_rev]
  ring

theorem iid_atom (h : History) (flags : Catalog) :
    iidLaw.mass (h,flags) = witnessMass/4 := by
  rw [iid_mass_factor, native_history_atom]
  simp only [NativeRows.classicalPrior, FiniteLaw.uniform, catalog_card]
  norm_num [div_eq_mul_inv]

theorem iid_history_marginal :
    iidLaw.push Prod.fst = nativeHistoryLaw order 8 zeroDepth := by
  apply FiniteLaw.ext
  intro h
  simp only [FiniteLaw.push]
  rw [Fintype.sum_prod_type]
  calc
    _ = ∑ k : History, if k=h then (nativeHistoryLaw order 8 zeroDepth).mass k else 0 := by
      apply Finset.sum_congr rfl
      intro k _
      by_cases hk : k=h
      · simp only [hk, ite_true, iid_mass_factor]
        rw [← Finset.mul_sum, (NativeRows.classicalPrior (D:=D) (F:=F)).total,
          mul_one]
      · simp [hk]
    _ = (nativeHistoryLaw order 8 zeroDepth).mass h := by simp

def selectedHistories : Finset History := Finset.univ.image history

theorem selected_histories_card : selectedHistories.card = 4 := by
  rw [selectedHistories, Finset.card_image_of_injective _ history_injective]
  simp

theorem selected_history_probability :
    eventMass (nativeHistoryLaw order 8 zeroDepth)
      (fun h => h∈selectedHistories) = 4*witnessMass := by
  unfold eventMass
  simp_rw [native_history_atom]
  rw [← Finset.sum_filter]
  have hf : (Finset.univ.filter (fun h : History => h∈selectedHistories)) =
      selectedHistories := by ext h; simp
  rw [hf]
  simp [selected_histories_card, nsmul_eq_mul]

/-- This event is a separately specified four-history selection in the
ORIGINAL iid product law. No unconditional law is identified with Rows.source. -/
theorem selected_product_probability :
    eventMass iidLaw (fun x => x.1∈selectedHistories) = 4*witnessMass := by
  calc
    _ = eventMass (iidLaw.push Prod.fst) (fun h => h∈selectedHistories) :=
      (eventMass_push iidLaw Prod.fst (fun h => h∈selectedHistories)).symm
    _ = eventMass (nativeHistoryLaw order 8 zeroDepth)
        (fun h => h∈selectedHistories) := by rw [iid_history_marginal]
    _ = 4*witnessMass := selected_history_probability

def iidClockedLaw : FiniteLaw (Clock × Host) := iidLaw.atClock 1
def iidCurrent : FiniteLaw Macro := iidClockedLaw.push lens
def iidJoint : FiniteLaw (Macro × Macro) := trueJoint iidClockedLaw lens futureLens
def iidRow (y : Macro) : FiniteLaw Macro := trueRow iidClockedLaw lens futureLens y

abbrev nextZero : Macro := (2,0)
abbrev islandTarget : Macro := (2,1)

theorem iid_joint_mass_expansion (y z : Macro) :
    iidJoint.mass (y,z) =
      ∑ h : History, ∑ flags : Catalog,
        if (lens (1,(h,flags)),futureLens (1,(h,flags)))=(y,z)
        then iidLaw.mass (h,flags) else 0 := by
  unfold iidJoint trueJoint iidClockedLaw
  rw [clock_push]
  simp only [FiniteLaw.push]
  rw [Fintype.sum_prod_type]

/-- One complete witness-history event, with all four flag assignments
summed. The remaining gigantic source sum is used only through nonnegativity. -/
theorem iid_witness_joint_lower (v : Fin 4) (y z : Macro)
    (hv : ∀ flags : Catalog,
      lens (1,(history v,flags))=y ∧ futureLens (1,(history v,flags))=z) :
    witnessMass ≤ iidJoint.mass (y,z) := by
  rw [iid_joint_mass_expansion]
  have hpair (flags : Catalog) :
      (lens (1,(history v,flags)),futureLens (1,(history v,flags)))=(y,z) :=
    Prod.ext (hv flags).1 (hv flags).2
  have hatom :
      (∑ flags : Catalog,
        if (lens (1,(history v,flags)),futureLens (1,(history v,flags)))=(y,z)
        then iidLaw.mass (history v,flags) else 0) = witnessMass := by
    simp only [hpair, ite_true, iid_atom]
    simp only [Finset.sum_const, Finset.card_univ, catalog_card, nsmul_eq_mul]
    ring
  calc
    witnessMass = ∑ flags : Catalog,
        if (lens (1,(history v,flags)),futureLens (1,(history v,flags)))=(y,z)
        then iidLaw.mass (history v,flags) else 0 := hatom.symm
    _ ≤ _ := Finset.single_le_sum
      (f:=fun h : History => ∑ flags : Catalog,
        if (lens (1,(h,flags)),futureLens (1,(h,flags)))=(y,z)
        then iidLaw.mass (h,flags) else 0)
      (fun h _ => Finset.sum_nonneg (fun flags _ => by
        split_ifs
        · exact iidLaw.nonneg (h,flags)
        · exact le_rfl)) (Finset.mem_univ (history v))

theorem iid_bad_cell_zero : witnessMass ≤ iidJoint.mass ((1,0),nextZero) := by
  apply iid_witness_joint_lower 0
  intro flags
  constructor
  · simpa [currentTag] using lens_history_one (0 : Fin 4) flags
  · simpa [futureTag, nextZero] using future_history_two (0 : Fin 4) flags

theorem iid_bad_cell_one : witnessMass ≤ iidJoint.mass ((1,1),nextZero) := by
  apply iid_witness_joint_lower 2
  intro flags
  constructor
  · simpa [currentTag] using lens_history_one (2 : Fin 4) flags
  · simpa [futureTag, nextZero] using future_history_two (2 : Fin 4) flags

theorem iid_bad_cell (i : Fin 4) (hi : i=0 ∨ i=1) :
    witnessMass ≤ iidJoint.mass ((1,i),nextZero) := by
  rcases hi with rfl | rfl
  · exact iid_bad_cell_zero
  · exact iid_bad_cell_one

theorem iid_joint_disintegration (y z : Macro) :
    iidJoint.mass (y,z) = iidCurrent.mass y * (iidRow y).mass z :=
  actual_joint_disintegration iidClockedLaw lens futureLens y z

theorem iid_current_mass_lower (i : Fin 4) (hi : i=0 ∨ i=1) :
    witnessMass ≤ iidCurrent.mass (1,i) := by
  calc
    witnessMass ≤ iidJoint.mass ((1,i),nextZero) := iid_bad_cell i hi
    _ = iidCurrent.mass (1,i) * (iidRow (1,i)).mass nextZero :=
      iid_joint_disintegration _ _
    _ ≤ iidCurrent.mass (1,i) := by
      simpa using mul_le_mul_of_nonneg_left ((iidRow (1,i)).mass_le_one nextZero)
        (iidCurrent.nonneg (1,i))

theorem iid_current_supported (i : Fin 4) (hi : i=0 ∨ i=1) :
    0 < iidCurrent.mass (1,i) :=
  witnessMass_pos.trans_le (iid_current_mass_lower i hi)

theorem iid_bad_row_mass (i : Fin 4) (hi : i=0 ∨ i=1) :
    witnessMass ≤ (iidRow (1,i)).mass nextZero := by
  have hj := iid_bad_cell i hi
  rw [iid_joint_disintegration] at hj
  exact hj.trans (by
    simpa using mul_le_mul_of_nonneg_right (iidCurrent.mass_le_one (1,i))
      ((iidRow (1,i)).nonneg nextZero))

theorem nextZero_mass_le_TV (p : FiniteLaw Macro) :
    p.mass nextZero ≤ TV p (FiniteLaw.point islandTarget) := by
  rw [TV_positivePart]
  have h := Finset.single_le_sum
    (f:=fun z : Macro => max (p.mass z-(FiniteLaw.point islandTarget).mass z) 0)
    (fun z _ => le_max_right _ _) (Finset.mem_univ nextZero)
  have hn : nextZero ≠ islandTarget := by decide
  simpa only [FiniteLaw.point, if_neg hn, sub_zero, max_eq_left (p.nonneg nextZero)] using h

theorem iid_row_TV_lower (i : Fin 4) (hi : i=0 ∨ i=1) :
    witnessMass ≤ TV (iidRow (1,i)) (islandKernel 0 ((1 : Clock),i)) := by
  rw [island_one]
  exact (iid_bad_row_mass i hi).trans (nextZero_mass_le_TV _)

theorem iid_weighted_bad_cell (i : Fin 4) (hi : i=0 ∨ i=1) :
    witnessMass ≤ iidCurrent.mass (1,i) *
      TV (iidRow (1,i)) (FiniteLaw.point islandTarget) := by
  calc
    witnessMass ≤ iidJoint.mass ((1,i),nextZero) := iid_bad_cell i hi
    _ = iidCurrent.mass (1,i) * (iidRow (1,i)).mass nextZero :=
      iid_joint_disintegration _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (nextZero_mass_le_TV _) (iidCurrent.nonneg _)

theorem iid_weighted_TV_identity :
    (∑ y,iidCurrent.mass y * TV (iidRow y) (FiniteLaw.point islandTarget)) =
      eventMass iidClockedLaw (fun x => futureLens x≠islandTarget) :=
  weighted_TV_identity iidClockedLaw lens futureLens islandTarget

/-- Only two explicit current tags are summed here; no source enumeration. -/
theorem iid_weighted_point_lower :
    2*witnessMass ≤
      ∑ y,iidCurrent.mass y * TV (iidRow y) (FiniteLaw.point islandTarget) := by
  let w : Macro → ℝ := fun y =>
    iidCurrent.mass y * TV (iidRow y) (FiniteLaw.point islandTarget)
  have h0 : witnessMass ≤ w (1,0) := iid_weighted_bad_cell 0 (Or.inl rfl)
  have h1 : witnessMass ≤ w (1,1) := iid_weighted_bad_cell 1 (Or.inr rfl)
  have htags : ((1 : Clock),(0 : Fin 4)) ≠ ((1 : Clock),(1 : Fin 4)) := by decide
  have hsum : w (1,0)+w (1,1) ≤ ∑ y,w y := by
    calc
      _ = ∑ y ∈ ({((1 : Clock),(0 : Fin 4)),((1 : Clock),(1 : Fin 4))} : Finset Macro),
          w y := by simp [htags]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun y _ _ => mul_nonneg (iidCurrent.nonneg y) (TV_nonneg _ _))
  change 2*witnessMass ≤ ∑ y,w y
  linarith

theorem iid_mismatch_lower :
    2*witnessMass ≤ eventMass iidClockedLaw (fun x => futureLens x≠islandTarget) := by
  rw [← iid_weighted_TV_identity]
  exact iid_weighted_point_lower

theorem iid_supported_clock (y : Macro) (hy : 0 < iidCurrent.mass y) : y.1=1 := by
  apply FiniteLaw.push_support iidClockedLaw lens (fun z : Macro => z.1=1) _ y hy
  intro x hx
  exact iidLaw.atClock_support (1 : Clock) x hx

/-- The owned weighted-TV identity is applied to the ACTUAL unconditioned
host, and clock support identifies its fixed point with the original island
kernel on every charged row. Unsupported rows receive zero weight. -/
theorem iid_weighted_island_lower :
    2*witnessMass ≤ ∑ y,iidCurrent.mass y * TV (iidRow y) (islandKernel 0 y) := by
  have he : (∑ y,iidCurrent.mass y * TV (iidRow y) (islandKernel 0 y)) =
      eventMass iidClockedLaw (fun x => futureLens x≠islandTarget) := by
    calc
      _ = ∑ y,iidCurrent.mass y * TV (iidRow y) (FiniteLaw.point islandTarget) := by
        apply Finset.sum_congr rfl
        intro y _
        by_cases hy : iidCurrent.mass y=0
        · simp [hy]
        · have hp : 0 < iidCurrent.mass y :=
            lt_of_le_of_ne (iidCurrent.nonneg y) (Ne.symm hy)
          have ht := iid_supported_clock y hp
          rcases y with ⟨c,i⟩
          change c=1 at ht
          subst c
          rw [island_one]
      _ = _ := iid_weighted_TV_identity
  rw [he]
  exact iid_mismatch_lower

theorem iid_weighted_island_positive :
    0 < ∑ y,iidCurrent.mass y * TV (iidRow y) (islandKernel 0 y) := by
  exact (mul_pos (by norm_num : (0 : ℝ)<2) witnessMass_pos).trans_le
    iid_weighted_island_lower

#print axioms wedge_wire_card
#print axioms wedge_alphabet_card
#print axioms wedge_native_word_card
#print axioms wedge_suffix_card
#print axioms wedge_history_card
#print axioms history_injective
#print axioms witnessMass
#print axioms witnessMass_pos
#print axioms native_history_atom
#print axioms iidLaw
#print axioms iid_mass_factor
#print axioms iid_atom
#print axioms iid_history_marginal
#print axioms selectedHistories
#print axioms selected_histories_card
#print axioms selected_history_probability
#print axioms selected_product_probability
#print axioms iidClockedLaw
#print axioms iidCurrent
#print axioms iidJoint
#print axioms iidRow
#print axioms nextZero
#print axioms islandTarget
#print axioms iid_joint_mass_expansion
#print axioms iid_witness_joint_lower
#print axioms iid_bad_cell_zero
#print axioms iid_bad_cell_one
#print axioms iid_bad_cell
#print axioms iid_joint_disintegration
#print axioms iid_current_mass_lower
#print axioms iid_current_supported
#print axioms iid_bad_row_mass
#print axioms nextZero_mass_le_TV
#print axioms iid_row_TV_lower
#print axioms iid_weighted_bad_cell
#print axioms iid_weighted_TV_identity
#print axioms iid_weighted_point_lower
#print axioms iid_mismatch_lower
#print axioms iid_supported_clock
#print axioms iid_weighted_island_lower
#print axioms iid_weighted_island_positive
end SixBirdsBH.Replica.Wedge
