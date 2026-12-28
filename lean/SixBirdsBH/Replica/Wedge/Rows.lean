import SixBirdsBH.Replica.Wedge.Entropy
import SixBirdsBH.Prediction.GridKernels
import SixBirdsBH.Evaporation.FinalChannelSource.Law

/-! Actual retained-history/flag laws and Bayes rows for the selected four
original preparations. The source is a pushforward on NativeHistory × the
FULL original classical catalog. Neither a supplied entropy path nor a new
draw at the next clock is a primitive. Compiler checks belong to the root.
-/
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
open SixBirdsBH.Evaporation.FinalChannelSource (push_comp)
open SixBirdsBH.Singularity.Crowding (TV)

abbrev Catalog := NativeRows.ClassicalCatalog D F
abbrev History := NativeHistory order 8 zeroDepth
abbrev Host := History × Catalog
abbrev Clock := EvaporationClock 3
abbrev Macro := Clock × Fin 4

theorem catalog_card : Fintype.card Catalog = 4 := by
  simp [Catalog, NativeRows.ClassicalCatalog, D, F, Fintype.card_fun]

/-- A declared selection of actual histories, with every diary/formation
flag retained. This law is not the unconditioned nativeHistoryLaw. -/
def source : FiniteLaw Host :=
  (FiniteLaw.uniform (Fin 4 × Catalog)).push (fun x => (history x.1, x.2))

def clockedLaw : FiniteLaw (Clock × Host) := source.atClock 1

def lens (x : Clock × Host) : Macro :=
  (x.1, NativeRows.classicalIndex 1 (by decide) order x.2.1 x.1 x.2.2)

def futureLens (x : Clock × Host) : Macro := lens (scheduleMicroNext x)

def selectedCurrent : FiniteLaw Macro := clockedLaw.push lens
def selectedJoint : FiniteLaw (Macro × Macro) := trueJoint clockedLaw lens futureLens
def selectedRow (y : Macro) : FiniteLaw Macro := trueRow clockedLaw lens futureLens y
def selectedFuture : FiniteLaw Macro := clockedLaw.push futureLens

/-- Finite normal forms earned from the actual matrix/entropy exports.
These are proof readouts, not fields defining the source or its dynamics. -/
def currentTag (v : Fin 4) : Macro := (1, if v=1 ∨ v=2 then 1 else 0)
def futureTag (v : Fin 4) : Macro := (2, if v=1 ∨ v=3 then 1 else 0)

theorem lens_history_one (v : Fin 4) (flags : Catalog) :
    lens (1,(history v,flags)) = currentTag v := by
  change (1,readout v 1 flags) = currentTag v
  simp only [readout_one, currentTag]

theorem future_history_two (v : Fin 4) (flags : Catalog) :
    futureLens (1,(history v,flags)) = futureTag v := by
  change (2,readout v 2 flags) = futureTag v
  simp only [readout_two, futureTag]

/-- Adjoining the original clock is an actual pushforward. The successor
used by futureLens keeps exactly the same complete Host label. -/
theorem clock_push {Y : Type*} [Fintype Y] [DecidableEq Y]
    (μ : FiniteLaw Host) (q : Clock × Host → Y) :
    (μ.atClock (1 : Clock)).push q = μ.push (fun x => q (1,x)) := by
  exact push_comp μ (fun x => ((1 : Clock),x)) q

/-- Sum out the unchanged full flag prior, after a proved flag-invariance
return. Only the explicit Fin 4 is counted; no history space is enumerated. -/
theorem selected_mass_of_flags_constant {Y : Type*} [Fintype Y] [DecidableEq Y]
    (q : Host → Y) (g : Fin 4 → Y)
    (h : ∀ v flags, q (history v,flags)=g v) (y : Y) :
    (source.push q).mass y = ∑ v : Fin 4, if g v=y then (1/4 : ℝ) else 0 := by
  unfold source
  rw [push_comp]
  change (∑ x : Fin 4 × Catalog,
    if q (history x.1,x.2)=y then
      (FiniteLaw.uniform (Fin 4 × Catalog)).mass x else 0) = _
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro v _
  simp_rw [h v]
  by_cases hv : g v=y
  · norm_num [hv, FiniteLaw.uniform, Fintype.card_prod, catalog_card]
  · simp [hv]

theorem selected_current_mass (y : Macro) :
    selectedCurrent.mass y =
      if y.1=1 ∧ (y.2=0 ∨ y.2=1) then (1/2 : ℝ) else 0 := by
  have hs : selectedCurrent.mass y =
      ∑ v : Fin 4, if currentTag v=y then (1/4 : ℝ) else 0 := by
    unfold selectedCurrent clockedLaw
    rw [clock_push]
    exact selected_mass_of_flags_constant _ _ lens_history_one y
  rw [hs]
  rcases y with ⟨c,i⟩
  by_cases hc : c=1
  · subst c
    fin_cases i <;> norm_num [Fin.sum_univ_four, currentTag, Prod.mk.injEq] <;>
      norm_num [Fin.ext_iff]
  · simp [currentTag, Prod.mk.injEq, hc, Ne.symm hc]

/-- FULL clocked joint mass, including zeros at every unobserved clock/bin. -/
theorem selected_joint_mass (y z : Macro) :
    selectedJoint.mass (y,z) =
      if y.1=1 ∧ z.1=2 ∧ (y.2=0 ∨ y.2=1) ∧ (z.2=0 ∨ z.2=1)
      then (1/4 : ℝ) else 0 := by
  have hs : selectedJoint.mass (y,z) =
      ∑ v : Fin 4, if (currentTag v,futureTag v)=(y,z) then (1/4 : ℝ) else 0 := by
    unfold selectedJoint trueJoint clockedLaw
    rw [clock_push]
    apply selected_mass_of_flags_constant
    intro v flags
    exact Prod.ext (lens_history_one v flags) (future_history_two v flags)
  rw [hs]
  rcases y with ⟨c,i⟩
  rcases z with ⟨d,j⟩
  by_cases hc : c=1
  · subst c
    by_cases hd : d=2
    · subst d
      fin_cases i <;> fin_cases j <;>
        norm_num [Fin.sum_univ_four, currentTag, futureTag, Prod.mk.injEq] <;>
          norm_num [Fin.ext_iff]
    · simp [currentTag, futureTag, Prod.mk.injEq, hd, Ne.symm hd]
  · simp [currentTag, futureTag, Prod.mk.injEq, hc, Ne.symm hc]

theorem selected_supported_iff (y : Macro) :
    0 < selectedCurrent.mass y ↔ y.1=1 ∧ (y.2=0 ∨ y.2=1) := by
  by_cases h : y.1=1 ∧ (y.2=0 ∨ y.2=1)
  · norm_num [selected_current_mass, h]
  · norm_num [selected_current_mass, h]

theorem selected_supported_mass (i : Fin 4) (hi : i=0 ∨ i=1) :
    selectedCurrent.mass (1,i) = 1/2 := by
  simp [selected_current_mass, hi]

theorem selected_four_cells (i j : Fin 4) (hi : i=0 ∨ i=1) (hj : j=0 ∨ j=1) :
    selectedJoint.mass ((1,i),(2,j)) = 1/4 := by
  simp [selected_joint_mass, hi, hj]

def fairNext : FiniteLaw Macro :=
  (FiniteLaw.uniform (Fin 2)).push
    (fun b => ((2 : Clock),(⟨b.val,by omega⟩ : Fin 4)))

theorem fairNext_mass (z : Macro) :
    fairNext.mass z = if z.1=2 ∧ (z.2=0 ∨ z.2=1) then (1/2 : ℝ) else 0 := by
  rcases z with ⟨c,i⟩
  by_cases hc : c=2
  · subst c
    fin_cases i <;>
      norm_num [fairNext, FiniteLaw.push, FiniteLaw.uniform, Fin.sum_univ_two,
        Prod.mk.injEq]
  · simp [fairNext, FiniteLaw.push, Prod.mk.injEq, hc, Ne.symm hc]

theorem selected_future_eq_fair : selectedFuture = fairNext := by
  apply FiniteLaw.ext
  intro z
  have hs : selectedFuture.mass z =
      ∑ v : Fin 4, if futureTag v=z then (1/4 : ℝ) else 0 := by
    unfold selectedFuture clockedLaw
    rw [clock_push]
    exact selected_mass_of_flags_constant _ _ future_history_two z
  rw [hs, fairNext_mass]
  rcases z with ⟨c,i⟩
  by_cases hc : c=2
  · subst c
    fin_cases i <;> norm_num [Fin.sum_univ_four, futureTag, Prod.mk.injEq] <;>
      norm_num [Fin.ext_iff]
  · simp [futureTag, Prod.mk.injEq, hc, Ne.symm hc]

/-- Bayes rows are derived by actual supported disintegration, not supplied. -/
theorem selected_row_supported (i : Fin 4) (hi : i=0 ∨ i=1) :
    selectedRow (1,i) = fairNext := by
  apply FiniteLaw.ext
  intro z
  have hd := actual_joint_disintegration clockedLaw lens futureLens (1,i) z
  change selectedJoint.mass ((1,i),z) =
    selectedCurrent.mass (1,i) * (selectedRow (1,i)).mass z at hd
  have hj : selectedJoint.mass ((1,i),z) = (1/2 : ℝ)*fairNext.mass z := by
    rw [selected_joint_mass, fairNext_mass]
    by_cases hz : z.1=2 ∧ (z.2=0 ∨ z.2=1)
    · norm_num [hi, hz, and_assoc]
    · norm_num [hi, hz, and_assoc]
  rw [hj, selected_supported_mass i hi] at hd
  linarith

/-- The zero-support extension remains exactly the owned original posterior
fallback. Its equality to fairNext is a consequence of this source's future
marginal, not a charged supported-row assertion. -/
theorem selected_row_unsupported (y : Macro) (hy : selectedCurrent.mass y=0) :
    selectedRow y = clockedLaw.mixture (fun x => FiniteLaw.point (futureLens x)) := by
  exact true_row_unsupported clockedLaw lens futureLens y hy

theorem selected_unsupported_fallback (y : Macro) (hy : selectedCurrent.mass y=0) :
    selectedRow y = fairNext := by
  rw [selected_row_unsupported y hy]
  calc
    clockedLaw.mixture (fun x => FiniteLaw.point (futureLens x)) = selectedFuture := by
      apply FiniteLaw.ext
      intro z
      simp only [FiniteLaw.mixture, selectedFuture, FiniteLaw.push]
      apply Finset.sum_congr rfl
      intro x _
      by_cases h : futureLens x=z
      · simp only [FiniteLaw.point, if_pos h.symm, if_pos h, mul_one]
      · simp only [FiniteLaw.point, if_neg (Ne.symm h), if_neg h, mul_zero]
    _ = fairNext := selected_future_eq_fair

/-- ACTUAL owned classical island kernel: q=0 is the empty-reference shift,
not the diary size. The host has three wires and clock 1 advances to 2. -/
theorem island_one (i : Fin 4) :
    islandKernel 0 ((1 : Clock),i) = FiniteLaw.point ((2 : Clock),(1 : Fin 4)) := by
  have ht : (1 : Clock) ≠ terminalClock 3 := by decide
  simp [islandKernel, islandNext, ht, islandEntropy, nextClock]

theorem selected_island_discrepancy (i : Fin 4) (hi : i=0 ∨ i=1) :
    TV (selectedRow (1,i)) (islandKernel 0 ((1 : Clock),i)) = 1/2 := by
  rw [selected_row_supported i hi, island_one, TV_point, fairNext_mass]
  norm_num

theorem selected_weighted_point_discrepancy :
    (∑ y,selectedCurrent.mass y *
      TV (selectedRow y) (FiniteLaw.point ((2 : Clock),(1 : Fin 4)))) = 1/2 := by
  have hw := weighted_TV_identity clockedLaw lens futureLens
    ((2 : Clock),(1 : Fin 4))
  have hm := mass_neq selectedFuture ((2 : Clock),(1 : Fin 4))
  change eventMass (clockedLaw.push futureLens) (fun z => z ≠ (2,1)) =
    1 - selectedFuture.mass (2,1) at hm
  rw [eventMass_push] at hm
  rw [selected_future_eq_fair, fairNext_mass] at hm
  norm_num at hm
  change (∑ y,selectedCurrent.mass y *
    TV (selectedRow y) (FiniteLaw.point ((2 : Clock),(1 : Fin 4)))) = _ at hw
  exact hw.trans hm

theorem selected_weighted_island_discrepancy :
    (∑ y,selectedCurrent.mass y * TV (selectedRow y) (islandKernel 0 y)) = 1/2 := by
  calc
    _ = ∑ y,selectedCurrent.mass y *
      TV (selectedRow y) (FiniteLaw.point ((2 : Clock),(1 : Fin 4))) := by
      apply Finset.sum_congr rfl
      intro y _
      by_cases hy : selectedCurrent.mass y=0
      · simp [hy]
      · have hp : 0<selectedCurrent.mass y :=
          lt_of_le_of_ne (selectedCurrent.nonneg y) (Ne.symm hy)
        have ht := (selected_supported_iff y).mp hp
        rcases y with ⟨c,i⟩
        change c=1 ∧ (i=0 ∨ i=1) at ht
        rcases ht with ⟨rfl,_⟩
        rw [island_one]
    _ = 1/2 := selected_weighted_point_discrepancy

#print axioms Catalog
#print axioms History
#print axioms Host
#print axioms Clock
#print axioms Macro
#print axioms catalog_card
#print axioms source
#print axioms clockedLaw
#print axioms lens
#print axioms futureLens
#print axioms selectedCurrent
#print axioms selectedJoint
#print axioms selectedRow
#print axioms selectedFuture
#print axioms currentTag
#print axioms futureTag
#print axioms lens_history_one
#print axioms future_history_two
#print axioms clock_push
#print axioms selected_mass_of_flags_constant
#print axioms selected_current_mass
#print axioms selected_joint_mass
#print axioms selected_supported_iff
#print axioms selected_supported_mass
#print axioms selected_four_cells
#print axioms fairNext
#print axioms fairNext_mass
#print axioms selected_future_eq_fair
#print axioms selected_row_supported
#print axioms selected_row_unsupported
#print axioms selected_unsupported_fallback
#print axioms island_one
#print axioms selected_island_discrepancy
#print axioms selected_weighted_point_discrepancy
#print axioms selected_weighted_island_discrepancy
end SixBirdsBH.Replica.Wedge
