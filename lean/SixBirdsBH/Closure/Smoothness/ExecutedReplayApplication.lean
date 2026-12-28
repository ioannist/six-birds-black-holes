import SixBirdsBH.Closure.Smoothness.ExecutedReplayInstantiation
import SixBirdsBH.Closure.Smoothness.ExecutedReplayReturn

/-!
# Shared Executed Schedule Application & Constructive Ideal Endpoints (A3.4-R Module 2)

Closes Gate 2 blocking findings B-1 and B-4 by eliminating every supplied `ReplayChain`,
supplied `hsupport`/`hblock`/`hideal`, detached `NormalPriceLedger.normalError`, and
non-monotone bare-cut calendar index from the credited `ExecutedFaces.installed` return:

1. **Per-Row Normal-Price Linked Composition (`PricedBlock`, B-4):**
   Every block's real normal error is definitionally `pricedSum entries` (the exact sum of
   its per-row `NormalPriceEntry` list), composed additively via `pricedSum_append` and linked
   to `LinkedNormalLedger` category counts (`6` selector-0, `6` selector-1, `6` receive,
   `1` spent-warm, `1` joint-prep, matching calibrated/crossing counts).
2. **Constructive Nominal-State Ideal Endpoints (B-1):**
   - `nominalBellKraus`, `nominalBellDensity`, and `nominalBellRawDensity` construct the exact
     post-handler Bell density directly from `GroupedBellRecords.test R` and `bellSourceFrame`,
     proving `nominalBellDensity_support`, `nominalBellDensity_blocks`, and
     `nominalBellRawDensity_deliver_eq` through BOTH concrete exterior `TaggedRadiationContact.fire`
     pullbacks with ZERO supplied `hsupport`/`hblock` hypotheses.
   - `nominalBareDensity` constructs the exact raw bare-cut density `(A.push τ).tensor σ_rest`,
     proving `nominalBareDensity_deliver_eq` with ZERO supplied `hideal` hypothesis.
3. **Structured Schedule Interpreter (`ExecutedStep` / `ExecutedSchedule`, B-1 & B-4):**
   - `ExecutedStep` is an explicit 15-constructor inductive spanning ONLY audited physical primitives
     (`field`, `move`, `blank`, `deployed`, `contact`, `reindex`, `cleanEq`) and the concrete
     instantiated macro blocks from `ExecutedReplayInstantiation`/`ExecutedReplayBlocks`
     (`selectorBlock_deployed`, `receiveBlock`, `physFullCZBlock`, `physFullCXBlock`,
     `physTransferBlock`, `physTwirlSealBlock`, `physDetachHandoffBlock`, `acousticResetBlock`),
     NEVER accepting an arbitrary `Block`, `PricedBlock`, `Program`, `Runs`, or `ReplayChain`.
   - `ExecutedSchedule.fold` constructs the `PricedBlock` purely by structural recursion over the
     interpreted step list with exact additive charge and concatenated per-row `NormalPriceEntry` list.
   - `SharedPrefixAnchor`, `SharedBellCut`, and `SharedBareCut` bind all cuts (Bell `11,894`,
     prefix-internal cuts `0..32`, receipt `33`, F-bearing `34..43`, final D `44`, sum `163,448`)
     to ONE common `anchor : SharedPrefixAnchor` (`ρ₀`, `prefixSched`) shared across `hbell`,
     `early`, `paired`, and `last` in `installed_from_shared_executed_schedule`.
   - `StrictBareCalendar` enforces `StrictMonoOn` across all distinct early (`11..21`) and
     paired/receipt (`22..33`) calendar marks, with explicit negative-control theorems
     `strictCalendar_rejects_repeated_early` and `strictCalendar_rejects_repeated_paired`.
   - `installed_from_shared_executed_schedule` delivers ALL SIX conclusions of
     `ExecutedFaces.installed` plus the `147559/207360` lower bound on the actual validated
     central Bell YES event through both exterior pullbacks.
-/

noncomputable section
open scoped Matrix Kronecker Matrix.Norms.L2Operator BigOperators Real
namespace SixBirdsBH.Closure.Smoothness.ExecutedReplay

open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Instruments
open SixBirdsBH.Closure.Smoothness CompleteSuffix CalibratedCommands JointWordErrors
  NormalRecordPrices ReadoutReplacements CalibratedPulses CompletedFlaggedBell
  GroupedBellRecords WholeRadiationChart Executed LaboratoryFrame LaboratoryExchange
  OccupiedNativeInlet AcousticWord AppendedHandler FilteredPortSource
  RawBareReadouts WholeBareCalendar InstalledReadouts InstalledBellAndPrefix
  FourDReadouts OrderedBareHistory MatchedPortReadouts
open SixBirdsBH.Replica.Scrambling SixBirdsBH.Access.TerminalField

set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1700000

/-! ### Section 1: Per-Row Normal-Price Linked Block Composition (`PricedBlock`) -/

/-- Exact normal-price row category classification matching `check_matched_readout_execution.py`. -/
inductive NormalCategory : Type
  | selector0
  | selector1
  | receive
  | spentWarm
  | jointPrep
  | calibratedRow
  | propCrossing
  | heldContact
  | matchedHeld
  | otherField
  deriving DecidableEq, Repr

/-- Predicate distinguishing non-macro normal-price categories from the five macro-block categories
(`.selector0`, `.selector1`, `.receive`, `.matchedHeld`, `.heldContact`) reserved exclusively for
`ExecutedStep.selector`, `ExecutedStep.receive`, `ExecutedStep.physDetachHandoff`, and
`ExecutedStep.acousticReset`. -/
def NormalCategory.isPrimitive : NormalCategory → Prop
  | .selector0 | .selector1 | .receive | .matchedHeld | .heldContact => False
  | .spentWarm | .jointPrep | .calibratedRow | .propCrossing | .otherField => True
/-- Single row-indexed normal-price entry binding a row occurrence to its real comparison error. -/
structure NormalPriceEntry where
  rowIndex : ℕ
  category : NormalCategory
  price : ℝ

/-- Exact additive sum of per-row normal prices (never a detached free scalar). -/
def pricedSum (entries : List NormalPriceEntry) : ℝ :=
  (entries.map NormalPriceEntry.price).sum

theorem pricedSum_nil : pricedSum [] = 0 := rfl

theorem pricedSum_singleton (e : NormalPriceEntry) : pricedSum [e] = e.price := by
  simp [pricedSum]

theorem pricedSum_append (l₁ l₂ : List NormalPriceEntry) :
    pricedSum (l₁ ++ l₂) = pricedSum l₁ + pricedSum l₂ := by
  simp [pricedSum, List.map_append, List.sum_append]

/-- Count of entries matching a given normal-price category. -/
def normalCategoryCount (entries : List NormalPriceEntry) (cat : NormalCategory) : ℕ :=
  (entries.filter fun e => decide (e.category = cat)).length

/-- A continuation-preserving `Block` whose real normal price is DEFINITIONALLY `pricedSum entries`. -/
abbrev PricedBlock (p : Accuracy) {I J : Type} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] (ρ : Density I) (τ : Density J)
    (c : ℕ) (entries : List NormalPriceEntry) :=
  Block p ρ τ c (pricedSum entries)

namespace PricedBlock

/-- Lift any zero-normal-price `Block` (e.g. `physFullCZBlock`, `physFullCXBlock`,
`physTransferBlock`, `physTwirlSealBlock`, `thermalBlankBlock`) with empty price list `[]`. -/
def ofZero {p : Accuracy} {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {ρ : Density I} {τ : Density J} {c : ℕ} (b : Block p ρ τ c 0) :
    PricedBlock p ρ τ c [] := b

/-- Lift any single-normal-price `Block` (e.g. `selectorBlock_deployed`, `receiveBlock`,
`acousticResetBlock`, `physDetachHandoffBlock`, `Block.ofField`, `Block.ofContact`) bound to its
exact row entry `e`. -/
def ofSingle {p : Accuracy} {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {ρ : Density I} {τ : Density J} {c : ℕ} (e : NormalPriceEntry) (b : Block p ρ τ c e.price) :
    PricedBlock p ρ τ c [e] :=
  b.castCost rfl (pricedSum_singleton e).symm

/-- Sequential composition of `PricedBlock`s: concatenates per-row normal-price lists and proves
`pricedSum (l₁ ++ l₂) = pricedSum l₁ + pricedSum l₂`. -/
def comp {p : Accuracy} {I J K : Type} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]
    {ρ : Density I} {σ : Density J} {τ : Density K} {c₁ c₂ : ℕ}
    {l₁ l₂ : List NormalPriceEntry}
    (b₁ : PricedBlock p ρ σ c₁ l₁) (b₂ : PricedBlock p σ τ c₂ l₂) :
    PricedBlock p ρ τ (c₁ + c₂) (l₁ ++ l₂) :=
  (Block.comp b₁ b₂).castCost rfl (pricedSum_append l₁ l₂).symm

/-- Exact channel preservation for `PricedBlock.comp`. -/
theorem comp_channelMap {p : Accuracy} {I J K : Type} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]
    {ρ : Density I} {σ : Density J} {τ : Density K} {c₁ c₂ : ℕ}
    {l₁ l₂ : List NormalPriceEntry}
    (b₁ : PricedBlock p ρ σ c₁ l₁) (b₂ : PricedBlock p σ τ c₂ l₂) (X : CMatrix I I) :
    blockChannelMap (PricedBlock.comp b₁ b₂) X = blockChannelMap b₂ (blockChannelMap b₁ X) := by
  unfold PricedBlock.comp
  rw [blockChannelMap_castCost, blockChannelMap_comp]

end PricedBlock

/-- Per-row linked normal-price ledger tying exact category multiplicities AND `normalError`
directly to the actual `entries : List NormalPriceEntry` of a replayed cut (eliminating the
detached free `normalError : ℝ` of `NormalPriceLedger`). -/
structure LinkedNormalLedger (entries : List NormalPriceEntry) where
  selector0Ok : normalCategoryCount entries .selector0 = 6
  selector1Ok : normalCategoryCount entries .selector1 = 6
  receiveOk : normalCategoryCount entries .receive = 6
  spentWarmOk : normalCategoryCount entries .spentWarm = 1
  jointPrepOk : normalCategoryCount entries .jointPrep = 1
  crossingMatch : normalCategoryCount entries .calibratedRow =
    normalCategoryCount entries .propCrossing

def LinkedNormalLedger.toLedger {entries : List NormalPriceEntry}
    (L : LinkedNormalLedger entries) : NormalPriceLedger where
  selector0Count := normalCategoryCount entries .selector0
  selector1Count := normalCategoryCount entries .selector1
  receiveCount := normalCategoryCount entries .receive
  spentWarmCount := normalCategoryCount entries .spentWarm
  jointPrepCount := normalCategoryCount entries .jointPrep
  calibratedRowCount := normalCategoryCount entries .calibratedRow
  propCrossingCount := normalCategoryCount entries .propCrossing
  selector0Ok := L.selector0Ok
  selector1Ok := L.selector1Ok
  receiveOk := L.receiveOk
  spentWarmOk := L.spentWarmOk
  jointPrepOk := L.jointPrepOk
  crossingMatch := L.crossingMatch
  normalError := pricedSum entries

theorem LinkedNormalLedger.normalError_eq_pricedSum {entries : List NormalPriceEntry}
    (L : LinkedNormalLedger entries) :
    L.toLedger.normalError = pricedSum entries := rfl

/-! ### Section 2: Constructive Nominal-State Ideal Endpoints (ZERO Supplied `hsupport`/`hblock`/`hideal`) -/

/-- Nominal exact-flag, exact-handler record attached to each `c : Fine`. -/
def nominalRecord (c : Fine) : FullRecord :=
  (c.2, (c, decide (c ∈ completedRecords)))

theorem nominalRecord_injective : Function.Injective nominalRecord := by
  intro c₁ c₂ h
  exact congrArg (fun x : FullRecord => x.2.1) h

/-- Complete Kraus channel mapping `ρ_port : Density (Port R)` directly to the exact post-handler
diagonal record density on `Port R × FullRecord`, placing `blocks (test R) ρ_port c` at
`nominalRecord c`. -/
def nominalBellKraus (R : Type) [Fintype R] [DecidableEq R] :
    KrausFamily (Port R) (Port R × FullRecord) Fine where
  op c := basisEncoding (fun o : Port R => (o, nominalRecord c)) * (test R).op c ()
  complete := by
    have hiso : ∀ c : Fine,
        (basisEncoding (fun o : Port R => (o, nominalRecord c)))ᴴ *
          basisEncoding (fun o : Port R => (o, nominalRecord c)) = 1 := fun c =>
      basisEncoding_isometry _ (fun _ _ h => congrArg Prod.fst h)
    have hterm : ∀ c : Fine,
        (basisEncoding (fun o : Port R => (o, nominalRecord c)) * (test R).op c ())ᴴ *
          (basisEncoding (fun o : Port R => (o, nominalRecord c)) * (test R).op c ()) =
        ((test R).op c ())ᴴ * (test R).op c () := fun c => by
      rw [Matrix.conjTranspose_mul, Matrix.mul_assoc,
        ← Matrix.mul_assoc (basisEncoding (fun o : Port R => (o, nominalRecord c)))ᴴ,
        hiso c, Matrix.one_mul]
    simp_rw [hterm]
    simpa [Fintype.sum_unique] using (test R).complete

/-- Reassociation bijection `(Port R × FullRecord) × Hidden ≃ Port R × FullRecord × Hidden`. -/
def bellRecordAssocEquiv (R Hidden : Type) :
    ((Port R × FullRecord) × Hidden) ≃ (Port R × FullRecord × Hidden) :=
  Equiv.prodAssoc (Port R) FullRecord Hidden

/-- **Constructed Nominal Post-Handler Bell Density (`nominalBellDensity`):**
Explicitly constructs a valid `Density (Port R × FullRecord × Hidden)` from `ρ_port` and ANY
normalized hidden density `σ_hid : Density Hidden`. -/
def nominalBellDensity {R Hidden : Type} [Fintype R] [DecidableEq R]
    [Fintype Hidden] [DecidableEq Hidden]
    (ρ_port : Density (Port R)) (σ_hid : Density Hidden) :
    Density (Port R × FullRecord × Hidden) :=
  (equivFrame (bellRecordAssocEquiv R Hidden)).push
    (((nominalBellKraus R).apply ρ_port).tensor σ_hid)

/-- Exact entry formula for `deliver (bellRawInstrument R Hidden) (nominalBellDensity ρ_port σ_hid).matrix`. -/
theorem nominalBellDensity_raw_deliver {R Hidden : Type} [Fintype R] [DecidableEq R]
    [Fintype Hidden] [DecidableEq Hidden]
    (ρ_port : Density (Port R)) (σ_hid : Density Hidden) (x : FullRecord) :
    deliver (bellRawInstrument R Hidden) (nominalBellDensity ρ_port σ_hid).matrix x =
      if x = nominalRecord x.2.1 then blocks (test R) ρ_port x.2.1 else 0 := by
  ext o₁ o₂
  rw [bellRawInstrument, coordBraInstrument_deliver_entry]
  have hmat : ∀ (h : Hidden),
      (nominalBellDensity ρ_port σ_hid).matrix (o₁, (x, h)) (o₂, (x, h)) =
      (((nominalBellKraus R).apply ρ_port).matrix (o₁, x) (o₂, x)) * σ_hid.matrix h h := fun h => by
    unfold nominalBellDensity
    change ((equivFrame (bellRecordAssocEquiv R Hidden)).V *
        (((nominalBellKraus R).apply ρ_port).tensor σ_hid).matrix *
        (equivFrame (bellRecordAssocEquiv R Hidden)).Vᴴ) (o₁, (x, h)) (o₂, (x, h)) = _
    have hV : (equivFrame (bellRecordAssocEquiv R Hidden)).V =
        (equivFrame (bellRecordAssocEquiv R Hidden).symm).Vᴴ := by
      ext a b
      simp only [equivFrame, basisEncoding, Matrix.conjTranspose_apply]
      by_cases hab : a = bellRecordAssocEquiv R Hidden b
      · subst hab; simp
      · have hba : b ≠ (bellRecordAssocEquiv R Hidden).symm a := fun hb => hab (by simp [hb])
        simp [hab, hba]
    rw [hV, Matrix.conjTranspose_conjTranspose]
    simp only [equivFrame, basisEncoding, Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [Finset.sum_eq_single ((o₂, x), h)]
    · rw [Finset.sum_eq_single ((o₁, x), h)]
      · simp [bellRecordAssocEquiv, Density.tensor, Matrix.kroneckerMap_apply]
      · intro p _ hp; simp [bellRecordAssocEquiv, hp]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    · intro p _ hp; simp [bellRecordAssocEquiv, hp]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  simp_rw [hmat, ← Finset.mul_sum]
  rw [show (∑ h : Hidden, σ_hid.matrix h h) = σ_hid.matrix.trace from rfl, σ_hid.trace_one, mul_one]
  -- Now evaluate `((nominalBellKraus R).apply ρ_port).matrix (o₁, x) (o₂, x)`
  change (krausMap (nominalBellKraus R).op ρ_port.matrix) (o₁, x) (o₂, x) = _
  unfold krausMap nominalBellKraus
  simp only [Matrix.sum_apply]
  have hterm : ∀ c : Fine,
      ((basisEncoding (fun o : Port R => (o, nominalRecord c)) * (test R).op c ()) * ρ_port.matrix *
        (basisEncoding (fun o : Port R => (o, nominalRecord c)) * (test R).op c ())ᴴ)
        (o₁, x) (o₂, x) =
      if x = nominalRecord c then blocks (test R) ρ_port c o₁ o₂ else 0 := fun c => by
    have hmul :
        (basisEncoding (fun o : Port R => (o, nominalRecord c)) * (test R).op c ()) * ρ_port.matrix *
          (basisEncoding (fun o : Port R => (o, nominalRecord c)) * (test R).op c ())ᴴ =
        basisEncoding (fun o : Port R => (o, nominalRecord c)) *
          ((test R).op c () * ρ_port.matrix * ((test R).op c ())ᴴ) *
          (basisEncoding (fun o : Port R => (o, nominalRecord c)))ᴴ := by
      rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
    rw [hmul]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, basisEncoding]
    rw [Finset.sum_eq_single o₂]
    · rw [Finset.sum_eq_single o₁]
      · by_cases hx : x = nominalRecord c
        · subst hx
          simp only [if_true, star_one, one_mul, mul_one, blocks, Instrument.branch, krausMap,
            Fintype.sum_unique, Matrix.mul_apply, Matrix.conjTranspose_apply]
        · have hne : (o₁, x) ≠ (o₁, nominalRecord c) := fun h => hx (congrArg Prod.snd h)
          simp [hx, hne]
      · intro p _ hp
        have hne : (o₁, x) ≠ (p, nominalRecord c) := fun h => hp (congrArg Prod.fst h).symm
        simp [hne]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    · intro p _ hp
      have hne : (o₂, x) ≠ (p, nominalRecord c) := fun h => hp (congrArg Prod.fst h).symm
      simp [hne]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  simp_rw [hterm]
  by_cases hx : x = nominalRecord x.2.1
  · rw [if_pos hx, Finset.sum_eq_single x.2.1]
    · rw [if_pos hx]
    · intro c _ hc
      have hne : x ≠ nominalRecord c := fun h => hc (nominalRecord_injective (hx.symm.trans h)).symm
      rw [if_neg hne]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  · rw [if_neg hx, Matrix.zero_apply]
    apply Finset.sum_eq_zero; intro c _
    have hne : x ≠ nominalRecord c := fun h => by
      have hc : x.2.1 = c := congrArg (fun z : FullRecord => z.2.1) h
      exact hx (hc ▸ h)
    rw [if_neg hne]

/-- Constructive support theorem (ZERO supplied `hsupport` hypothesis). -/
theorem nominalBellDensity_support {R Hidden : Type} [Fintype R] [DecidableEq R]
    [Fintype Hidden] [DecidableEq Hidden]
    (ρ_port : Density (Port R)) (σ_hid : Density Hidden) (x : FullRecord)
    (hx : x.1 ≠ x.2.1.2 ∨ x.2.2 ≠ decide (x.2.1 ∈ completedRecords)) :
    deliver (bellRawInstrument R Hidden) (nominalBellDensity ρ_port σ_hid).matrix x = 0 := by
  rw [nominalBellDensity_raw_deliver]
  have hne : x ≠ nominalRecord x.2.1 := fun heq => by
    rcases hx with h1 | h2
    · exact h1 (congrArg Prod.fst heq)
    · exact h2 (congrArg (fun z : FullRecord => z.2.2) heq)
  rw [if_neg hne]

/-- Constructive block theorem (ZERO supplied `hblock` hypothesis). -/
theorem nominalBellDensity_blocks {R Hidden : Type} [Fintype R] [DecidableEq R]
    [Fintype Hidden] [DecidableEq Hidden]
    (ρ_port : Density (Port R)) (σ_hid : Density Hidden) (c : Fine) :
    deliver (bellRawInstrument R Hidden) (nominalBellDensity ρ_port σ_hid).matrix
        (c.2, c, decide (c ∈ completedRecords)) =
      blocks (test R) ρ_port c := by
  simpa [nominalRecord] using nominalBellDensity_raw_deliver ρ_port σ_hid (nominalRecord c)

/-- Constructive grouped Bell ideal delivery theorem on `nominalBellDensity`. -/
theorem nominalBellDensity_deliver_eq {R Hidden : Type} [Fintype R] [DecidableEq R]
    [Fintype Hidden] [DecidableEq Hidden]
    (ρ_port : Density (Port R)) (σ_hid : Density Hidden) :
    deliver (bellTerminalInstrument R Hidden) (nominalBellDensity ρ_port σ_hid).matrix =
      appendIdeal (blocks (test R) ρ_port) :=
  bellTerminal_ideal_eq_appendIdeal ρ_port (nominalBellDensity ρ_port σ_hid)
    (nominalBellDensity_support ρ_port σ_hid) (nominalBellDensity_blocks ρ_port σ_hid)

/-- **Constructed Nominal Raw-Stock Bell Density (`nominalBellRawDensity`):**
Places `b` and `b.flag` in the raw radiation `TaggedRadiationContact.source` slots (post-`receipt.send`),
so pulling back by the TWO concrete exterior `TaggedRadiationContact.fire` pullbacks delivers
`appendIdeal (blocks (test R) ρ_port)` constructively! -/
def nominalBellRawDensity {R Hidden : Type} [Fintype R] [DecidableEq R]
    [Fintype Hidden] [DecidableEq Hidden]
    (ρ_port : Density (Port R)) (σ_hid : Density Hidden)
    (n_b n_bf : ℕ) (f_b f_bf : Qubit) :
    Density (BellStockSpace R Hidden n_b n_bf) :=
  (bellSourceFrame R Hidden n_b n_bf f_b f_bf).push (nominalBellDensity ρ_port σ_hid)

theorem nominalBellRawDensity_deliver_eq {R Hidden : Type} [Fintype R] [DecidableEq R]
    [Fintype Hidden] [DecidableEq Hidden]
    (ρ_port : Density (Port R)) (σ_hid : Density Hidden)
    (n_b n_bf : ℕ) (f_b f_bf : Qubit) :
    deliver (bellTerminalWithTwoExteriorPullbacks R Hidden n_b n_bf f_b f_bf)
        (nominalBellRawDensity ρ_port σ_hid n_b n_bf f_b f_bf).matrix =
      appendIdeal (blocks (test R) ρ_port) := by
  unfold nominalBellRawDensity
  rw [bellTerminalWithTwoExteriorPullbacks_on_source_eq, nominalBellDensity_deliver_eq]

/-- **Constructed Nominal Bare-Cut Density (`nominalBareDensity`):**
Pairs the encoded marked density `A.push τ` with ANY normalized rest density `σ_rest`,
discharging `partialTraceSpec` constructively with ZERO supplied `hideal` hypothesis. -/
def nominalBareDensity {I Marked Rest : Type} [Fintype I] [DecidableEq I]
    [Fintype Marked] [DecidableEq Marked] [Fintype Rest] [DecidableEq Rest]
    (A : Frame I Marked) (τ : Density I) (σ_rest : Density Rest) :
    Density (Marked × Rest) :=
  (A.push τ).tensor σ_rest

theorem nominalBareDensity_deliver_eq {I Marked Rest : Type} [Fintype I] [DecidableEq I]
    [Fintype Marked] [DecidableEq Marked] [Fintype Rest] [DecidableEq Rest]
    (A : Frame I Marked) (τ : Density I) (σ_rest : Density Rest) :
    deliver (rawPartialTraceInstrument Marked Rest) (nominalBareDensity A τ σ_rest).matrix =
      fun _ : Unit => (A.push τ).matrix := by
  rw [rawPartialTraceInstrument_deliver, nominalBareDensity, partialTraceSpec_tensor]

/-! ### Section 3: Strict Chronological Calendar (`StrictBareCalendar`) & Negative Controls -/

/-- **Strict Chronological Bare-Cut Calendar (`StrictBareCalendar`, closes B-4):**
Enforces strict monotonicity (`StrictMonoOn`) across all distinct early marks (`11..21`) and
all distinct paired/receipt marks (`22..33`), forbidding constant or repeated cut indices. -/
structure StrictBareCalendar {T : Type} [LinearOrder T] (first both receipt : T) where
  earlyIdx : T → BareCutIndex
  earlyKind : ∀ t, first ≤ t → t < both → bareCutKind (earlyIdx t) = .earlyB
  earlyStrictMono : StrictMonoOn earlyIdx (Set.Ico first both)
  pairedIdx : T → BareCutIndex
  pairedKind : ∀ t, t ∈ Set.Icc first receipt → both ≤ t → t < receipt →
    bareCutKind (pairedIdx t) = .pairedBFlag
  pairedStrictMono : StrictMonoOn pairedIdx (Set.Icc both receipt)
  receiptIdx : pairedIdx receipt = ⟨33, by decide⟩

theorem StrictBareCalendar.early_inj {T : Type} [LinearOrder T] {first both receipt : T}
    (cal : StrictBareCalendar first both receipt) :
    Set.InjOn cal.earlyIdx (Set.Ico first both) :=
  cal.earlyStrictMono.injOn

theorem StrictBareCalendar.paired_inj {T : Type} [LinearOrder T] {first both receipt : T}
    (cal : StrictBareCalendar first both receipt) :
    Set.InjOn cal.pairedIdx (Set.Icc both receipt) :=
  cal.pairedStrictMono.injOn

theorem StrictBareCalendar.early_lt_33 {T : Type} [LinearOrder T] {first both receipt : T}
    (cal : StrictBareCalendar first both receipt) {t : T} (h1 : first ≤ t) (h2 : t < both) :
    (cal.earlyIdx t).val < 33 := by
  have hk := cal.earlyKind t h1 h2
  unfold bareCutKind at hk
  split_ifs at hk
  omega

theorem StrictBareCalendar.paired_lt_33 {T : Type} [LinearOrder T] {first both receipt : T}
    (cal : StrictBareCalendar first both receipt) {t : T}
    (h1 : both ≤ t) (h2 : t < receipt) :
    (cal.pairedIdx t).val < 33 := by
  have hlt := cal.pairedStrictMono ⟨h1, h2.le⟩ ⟨h1.trans h2.le, le_rfl⟩ h2
  rw [cal.receiptIdx] at hlt
  exact hlt

/-- **Negative Control (B-4):** No `StrictBareCalendar` admits a repeated early index on two
distinct early marks `t₁ < t₂` in `[first, both)`. -/
theorem strictCalendar_rejects_repeated_early {T : Type} [LinearOrder T]
    {first both receipt : T} (cal : StrictBareCalendar first both receipt)
    {t₁ t₂ : T} (h₁ : first ≤ t₁) (hlt : t₁ < t₂) (h₂ : t₂ < both) :
    cal.earlyIdx t₁ ≠ cal.earlyIdx t₂ :=
  (cal.earlyStrictMono ⟨h₁, hlt.trans h₂⟩ ⟨h₁.trans hlt.le, h₂⟩ hlt).ne

/-- **Negative Control (B-4):** No `StrictBareCalendar` admits a repeated paired index on two
distinct paired marks `t₁ < t₂` in `[both, receipt]`. -/
theorem strictCalendar_rejects_repeated_paired {T : Type} [LinearOrder T]
    {first both receipt : T} (cal : StrictBareCalendar first both receipt)
    {t₁ t₂ : T} (h₁ : both ≤ t₁) (hlt : t₁ < t₂) (h₂ : t₂ ≤ receipt) :
    cal.pairedIdx t₁ ≠ cal.pairedIdx t₂ :=
  (cal.pairedStrictMono ⟨h₁, hlt.le.trans h₂⟩ ⟨h₁.trans hlt.le, h₂⟩ hlt).ne

/-! ### Section 4: Structured Executed Schedule (`ExecutedStep` / `ExecutedSchedule`) & Full Return -/

/-- Single audited physical step of the matched-readout schedule. Every constructor invokes ONLY
a primitive rule (`ofCleanEq`, `ofField`, `ofMove`, `ofDeployed`, `ofContact`, `ofReindex`) or
one of the concrete instantiated macro blocks (`thermalBlankBlock`, `selectorBlock_deployed`,
`receiveBlock`, `physFullCZBlock`, `physFullCXBlock`, `physTransferBlock`, `physTwirlSealBlock`,
`physDetachHandoffBlock`, `acousticResetBlock`). No constructor accepts an arbitrary `Block`,
`PricedBlock`, `Program`, `Runs`, or `ReplayChain`. -/
inductive ExecutedStep (p : Accuracy) :
    {I J : Type} → [Fintype I] → [DecidableEq I] → [Fintype J] → [DecidableEq J] →
    Density I → Density J → ℕ → List NormalPriceEntry → Type 1
  | cleanEq {I : Type} [Fintype I] [DecidableEq I] {ρ₁ ρ₂ : Density I} (h : ρ₁ = ρ₂) :
      ExecutedStep p ρ₁ ρ₂ 0 []
  | field {I J L : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype L]
      {ρ : Density I} {τ : Density J} (E : KrausFamily I J L) (e : NormalPriceEntry)
      (hprim : e.category.isPrimitive)
      (h : normal (E.apply ρ) τ e.price) :
      ExecutedStep p ρ τ 0 [e]
  | move {I J L : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype L]
      (ρ : Density I) (E : KrausFamily I J L) :
      ExecutedStep p ρ (E.apply ρ) 0 []
  | blank {I : Type} [Fintype I] [DecidableEq I] (ρ : Density I) :
      ExecutedStep p ρ (ρ.tensor (basisState (0 : Qubit))) 1 []
  | deployed {R I J : Type} [Fintype R] [DecidableEq R] [Fintype I] [DecidableEq I]
      [Fintype J] [DecidableEq J]
      {U : CMatrix I I} (ρ : Density (R × I)) (A : Frame (R × I) J) (d : Issued p U 1) :
      ExecutedStep p (A.push ρ) (A.push (changed d ρ)) 1 []
  | contact {R I G J L : Type} [Fintype R] [DecidableEq R] [Fintype I] [DecidableEq I]
      [Fintype G] [DecidableEq G] [Fintype J] [DecidableEq J] [Fintype L]
      {U : CMatrix I I} (ρ : Density (R × I)) (A : Frame (R × I) J) (d : Issued p U 1)
      (σ : Density G) (E : KrausFamily G J L) (es : List NormalPriceEntry)
      (hprim : ∀ e ∈ es, e.category.isPrimitive)
      (h : normal (E.apply σ) (A.push (labState d ρ)) (pricedSum es)) :
      ExecutedStep p σ (A.push (changed d ρ)) 1 es
  | reindex {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
      (ρ : Density I) (e : I ≃ J) :
      ExecutedStep p ρ ((equivFrame e).push ρ) 0 []
  | selector {l : Lab} {R G J L : Type}
      [Fintype R] [DecidableEq R] [Fintype G] [DecidableEq G]
      [Fintype J] [DecidableEq J] [Fintype L]
      (ρ : Density (R × SelectorCarrier l)) (D : Frame (R × SelectorCarrier l) J)
      (σ : Density G) (E : KrausFamily G J L) (v₀ v₁ : SelectorCarrier l → ℤ)
      (hv₀ : ∀ x, x.2 ∈ centralOrbital → v₀ x = 0) (hv₁ : ∀ x, x.2 ∈ centralOrbital → v₁ x = 0)
      (s₀ s₁ u_X : ℝ) (d₀ : Issued p (SpectralContact.run (energyRow v₀) 0 (signed l.χ s₀)) 1)
      (d₁ : Issued p (SpectralContact.run (energyRow v₁) 0 (signed l.χ s₁)) 1)
      (hu_X : |u_X - (-π / 2)| ≤ radius p (1 - PeriodMatchedSelector.X)
        (one_sub_hermitian PhysicalProcessor.hermitians.2.1) (-π / 2))
      (hs₀ : |s₀ - selectTime p l| ≤ selectWidth p l)
      (hs₁ : |s₁ - selectTime p l| ≤ selectWidth p l)
      (e₀ e₁ : NormalPriceEntry)
      (he₀ : e₀.category = .selector0) (he₁ : e₁.category = .selector1)
      (hfield : normal (E.apply σ) (D.push (ρ.encode ((1 : CMatrix R R) ⊗ₖ
          (selectorStepSimultaneous p l v₁ 1 s₁ * selectorStepSimultaneous p l v₀ 0 s₀))
          (local_product_isometry _ _ (by simp [IsEncoding]) (Matrix.mem_unitaryGroup_iff'.mp
            (selectorStepSimultaneous_mul_unitary p l v₀ v₁ hv₀ hv₁ s₀ s₁)))))
        (e₀.price + e₁.price)) :
      ExecutedStep p σ
        (D.push (changed (Issued.control centralOrbital (Issued.choose l s₀ s₁ hs₀ hs₁)) ρ))
        4 [e₀, e₁]
  | receive {l : Lab} {Sector R G J L : Type}
      [Fintype Sector] [DecidableEq Sector] [Fintype R] [DecidableEq R]
      [Fintype G] [DecidableEq G] [Fintype J] [DecidableEq J] [Fintype L]
      (active : Finset Sector)
      (ρ : Density (R × ReceiveCarrier Sector)) (D : Frame (R × ReceiveCarrier Sector) J)
      (σ : Density G) (E : KrausFamily G J L)
      (v_rec : ReceiveCarrier Sector → ℤ) (hv_rec : ∀ x, x.2 ∈ active → v_rec x = 0) (w : ℝ)
      (d_free : Issued p (SpectralContact.run (energyRow v_rec) 0 (signed l.χ w)) 1)
      (hw : |w - LaboratoryExchange.length l.χ| ≤ swapWidth p l)
      (e : NormalPriceEntry) (he : e.category = .receive)
      (hfield : normal (E.apply σ)
        (D.push (ρ.encode ((1 : CMatrix R R) ⊗ₖ receiveStepSimultaneous l active v_rec w)
          (local_product_isometry _ _ (by simp [IsEncoding])
            (Matrix.mem_unitaryGroup_iff'.mp (by
              rw [receive_simultaneous_factorization l active v_rec hv_rec w]
              exact Submonoid.mul_mem _ (CalibratedCommands.bound p d_free).actual
                (CalibratedCommands.bound p
                  (Issued.control active (Issued.receive l w hw))).actual))))) e.price) :
      ExecutedStep p σ (D.push (changed (Issued.control active (Issued.receive l w hw)) ρ)) 2 [e]
  | physCZ {R J : Type} [Fintype R] [DecidableEq R] [Fintype J] [DecidableEq J]
      (ρ : Density (R × TwoWireOrb)) (A : Frame (R × TwoWireOrb) J) (tour : PhysCZTourPulses p) :
      ExecutedStep p (A.push ρ)
        (A.push (ρ.encode
          ((1 : CMatrix R R) ⊗ₖ (OccupiedGateInputs.CZ ⊗ₖ (1 : CMatrix (Orbital × Orbital) (Orbital × Orbital))))
          (local_product_isometry _ _ (by simp [IsEncoding])
            (local_product_isometry _ _ (Matrix.mem_unitaryGroup_iff'.mp cz_unitary) (by simp [IsEncoding])))))
        fullCZCharge []
  | physCX {R J : Type} [Fintype R] [DecidableEq R] [Fintype J] [DecidableEq J]
      (ρ : Density (R × TwoWireOrb)) (A : Frame (R × TwoWireOrb) J) (pulses : PhysCXPulses p) :
      ExecutedStep p (A.push ρ)
        (A.push (ρ.encode
          ((1 : CMatrix R R) ⊗ₖ (cxMatrix ⊗ₖ (1 : CMatrix (Orbital × Orbital) (Orbital × Orbital))))
          (local_product_isometry _ _ (by simp [IsEncoding])
            (local_product_isometry _ _ (Matrix.mem_unitaryGroup_iff'.mp cxMatrix_unitary) (by simp [IsEncoding])))))
        fullCXCharge []
  | physTransfer {R J : Type} [Fintype R] [DecidableEq R] [Fintype J] [DecidableEq J]
      (ρ : Density (R × TwoWireOrb)) (A : Frame (R × TwoWireOrb) J) (pulses : PhysTransferPulses p) :
      ExecutedStep p (A.push ρ)
        (A.push (ρ.encode
          ((1 : CMatrix R R) ⊗ₖ (qubitSwapMat ⊗ₖ (1 : CMatrix (Orbital × Orbital) (Orbital × Orbital))))
          (local_product_isometry _ _ (by simp [IsEncoding])
            (local_product_isometry _ _ (Matrix.mem_unitaryGroup_iff'.mp qubitSwapMat_unitary)
              (by simp [IsEncoding])))))
        transferCharge []
  | physTwirlSeal {Rest : Type} [Fintype Rest] [DecidableEq Rest]
      (ρ : Density ((Rest × (Orbital × Orbital)) × Qubit)) (tour : PhysCZTourPulses p) :
      ExecutedStep p ρ
        ((remember (Prod.snd : (Rest × (Orbital × Orbital)) × Qubit → Qubit)).apply
          ((remember (Prod.snd : (Rest × (Orbital × Orbital)) × Qubit → Qubit)).apply ρ).marginalRight)
        33 []
  | physDetachHandoff {R G J L : Type} [Fintype R] [DecidableEq R] [Fintype G] [DecidableEq G]
      [Fintype J] [DecidableEq J] [Fintype L]
      (n : ℕ) (f r_rem : Qubit) {u₁ u₄ : ℝ}
      (hu₁ : |u₁ - (-π / 2)| ≤ radius p (A₁ n f r_rem) (OccupiedContact.hermitian (depart f) (arrive r_rem)) (-π / 2))
      (hu₄ : |u₄ - (-π / 2)| ≤ radius p A₄ (OccupiedContact.hermitian occupied delivered) (-π / 2))
      (ρ₁ : Density (R × Tagged n)) (A_han : Frame ((R × (Raw n × Bool)) × (Charge × Charge)) J)
      (σ : Density G) (E : KrausFamily G J L)
      (e : NormalPriceEntry) (he : e.category = .matchedHeld)
      (hfield : normal (E.apply σ) ((frameComp (admitLiftFrame R n) A_han).push
        (labState (issued_detach_A1 p n f r_rem hu₁) ρ₁)) e.price) :
      ExecutedStep p σ (A_han.push (changed (issued_handoff_A4 p hu₄)
        ((admitLiftFrame R n).push (changed (issued_detach_A1 p n f r_rem hu₁) ρ₁)))) 2 [e]
  | acousticReset {R G J L : Type} [Fintype R] [DecidableEq R] [Fintype G] [DecidableEq G]
      [Fintype J] [DecidableEq J] [Fintype L]
      (v : AcousticControls.Level → ℝ) (ang : Fin (count p v) → ℝ)
      (hang : ‖ang - angles p v‖ < width p v)
      (ρ : Density (R × (Qubit × Option AcousticControls.Level)))
      (A : Frame (R × (Qubit × Option AcousticControls.Level)) J)
      (σ : Density G) (E : KrausFamily G J L)
      (e : NormalPriceEntry) (he : e.category = .heldContact)
      (hfield : normal (E.apply σ) (A.push (labState (Issued.sound v ang hang) ρ)) e.price) :
      ExecutedStep p σ (A.push (changed (Issued.sound v ang hang) ρ)) 1 [e]

/-- Interpret any single `ExecutedStep` directly into its concrete `PricedBlock`. -/
def ExecutedStep.toBlock {p : Accuracy} {I J : Type} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] {ρ_in : Density I} {τ_out : Density J}
    {c : ℕ} {entries : List NormalPriceEntry}
    (st : ExecutedStep p ρ_in τ_out c entries) : PricedBlock p ρ_in τ_out c entries := by
  induction st with
  | cleanEq h => exact PricedBlock.ofZero (Block.ofCleanEq p h)
  | field E e _ h => exact PricedBlock.ofSingle e (Block.ofField p _ E h)
  | move ρ E => exact PricedBlock.ofZero (Block.ofMove p ρ E)
  | blank ρ => exact PricedBlock.ofZero (thermalBlankBlock p ρ)
  | deployed ρ A d => exact PricedBlock.ofZero (Block.ofDeployed ρ A d)
  | contact ρ A d σ E es _ h => exact Block.ofContact ρ A d σ E h
  | reindex ρ e => exact PricedBlock.ofZero (Block.ofReindex p ρ e)
  | selector ρ D σ E v₀ v₁ hv₀ hv₁ s₀ s₁ u_X d₀ d₁ hu_X hs₀ hs₁ e₀ e₁ _ _ hfield =>
      exact (selectorBlock_deployed ρ D σ E v₀ v₁ hv₀ hv₁ s₀ s₁ u_X d₀ d₁ hu_X hs₀ hs₁ hfield).castCost
        rfl (by simp [pricedSum])
  | receive active ρ D σ E v_rec hv_rec w d_free hw e _ hfield =>
      exact PricedBlock.ofSingle e (receiveBlock active ρ D σ E v_rec hv_rec w d_free hw hfield)
  | physCZ ρ A tour => exact PricedBlock.ofZero (physFullCZBlock ρ A tour)
  | physCX ρ A pulses => exact PricedBlock.ofZero (physFullCXBlock ρ A pulses)
  | physTransfer ρ A pulses => exact PricedBlock.ofZero (physTransferBlock ρ A pulses)
  | physTwirlSeal ρ tour => exact PricedBlock.ofZero (physTwirlSealBlock p ρ tour)
  | physDetachHandoff n f r_rem hu₁ hu₄ ρ₁ A_han σ E e _ hfield =>
      exact PricedBlock.ofSingle e (physDetachHandoffBlock n f r_rem hu₁ hu₄ ρ₁ A_han σ E hfield)
  | acousticReset v ang hang ρ A σ E e _ hfield =>
      exact PricedBlock.ofSingle e (acousticResetBlock v ang hang ρ A σ E hfield)

/-- Finite interpreted schedule path built strictly from `ExecutedStep` constructors. -/
inductive ExecutedSchedule (p : Accuracy) :
    {I J : Type} → [Fintype I] → [DecidableEq I] → [Fintype J] → [DecidableEq J] →
    Density I → Density J → ℕ → List NormalPriceEntry → Type 1
  | nil {I : Type} [Fintype I] [DecidableEq I] (ρ : Density I) :
      ExecutedSchedule p ρ ρ 0 []
  | cons {I J K : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
      [Fintype K] [DecidableEq K] {ρ₁ : Density I} {ρ₂ : Density J} {ρ₃ : Density K}
      {c₁ c₂ : ℕ} {e₁ e₂ : List NormalPriceEntry}
      (head : ExecutedStep p ρ₁ ρ₂ c₁ e₁)
      (tail : ExecutedSchedule p ρ₂ ρ₃ c₂ e₂) :
      ExecutedSchedule p ρ₁ ρ₃ (c₁ + c₂) (e₁ ++ e₂)

/-- Fold an `ExecutedSchedule` into its continuation-preserving `PricedBlock` by structural
recursion over its audited steps (ZERO free `Block`/`ReplayChain` witnesses). -/
def ExecutedSchedule.fold {p : Accuracy} {I J : Type} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] {ρ : Density I} {τ : Density J}
    {c : ℕ} {entries : List NormalPriceEntry}
    (sched : ExecutedSchedule p ρ τ c entries) : PricedBlock p ρ τ c entries := by
  induction sched with
  | nil ρ => exact PricedBlock.ofZero (Block.id p ρ)
  | cons head _ ih => exact PricedBlock.comp head.toBlock ih

/-- Exact finite charge of the `3,469`-row common prefix shared by Bell (`a.parity`) and bare
(`2.0`) arms (`3469` rows minus `13` zero-charge `field`/`move`/`history`/`labs` rows = `3456`). -/
def commonPrefixCharge : ℕ := 3456

/-- Every bare cut `j < 23` (`0.open..2.open`) lies strictly inside the common prefix (`≤ 3454 < 3456`),
and every bare cut `j ≥ 23` (`2.0..4.1`) branches strictly after it (`3456 < 3459 ≤ charge`). -/
theorem bareCutCharge_vs_commonPrefix (j : BareCutIndex) :
    (j.val < 23 → bareCutCharge j < commonPrefixCharge) ∧
    (23 ≤ j.val → commonPrefixCharge < bareCutCharge j) := by
  unfold bareCutCharge commonPrefixCharge
  split_ifs <;> omega

/-- One shared executed schedule prefix anchored at a single initial density `ρ₀` and common
mid-state `ρ_mid`, constructed strictly by folding `prefixSched : ExecutedSchedule` at the exact
`3,469`-row common prefix charge `commonPrefixCharge = 3456` shared by Bell and bare cuts. -/
structure SharedPrefixAnchor (p : Accuracy) where
  I₀ : Type
  [fI₀ : Fintype I₀]
  [dI₀ : DecidableEq I₀]
  I_mid : Type
  [fMid : Fintype I_mid]
  [dMid : DecidableEq I_mid]
  ρ₀ : Density I₀
  ρ_mid : Density I_mid
  e_pre : List NormalPriceEntry
  prefixSched : ExecutedSchedule p ρ₀ ρ_mid commonPrefixCharge e_pre
  prefixLedger : LinkedNormalLedger e_pre

attribute [instance] SharedPrefixAnchor.fI₀ SharedPrefixAnchor.dI₀
  SharedPrefixAnchor.fMid SharedPrefixAnchor.dMid

def SharedPrefixAnchor.prefixBlock {p : Accuracy} (anchor : SharedPrefixAnchor p) :
    PricedBlock p anchor.ρ₀ anchor.ρ_mid commonPrefixCharge anchor.e_pre :=
  anchor.prefixSched.fold

/-- Concrete Bell-arm execution extending a `SharedPrefixAnchor` (`prefixSched.fold.comp bellSuffixSched.fold`)
to `nominalBellRawDensity` at exact charge `bellCutCharge = 11894` (`3456 + 8438`), with linked
per-row normal prices `e_pre ++ e_suf` and closed through the TWO concrete exterior
`TaggedRadiationContact.fire` pullbacks `bellTerminalWithTwoExteriorPullbacks`. -/
structure SharedBellCut {R : Type} [Fintype R] [DecidableEq R]
    (p : Accuracy) (ρ_port : Density (Port R)) (anchor : SharedPrefixAnchor p) where
  Hidden : Type
  [fHid : Fintype Hidden]
  [dHid : DecidableEq Hidden]
  n_b : ℕ
  n_bf : ℕ
  f_b : Qubit
  f_bf : Qubit
  σ_hid : Density Hidden
  c_suf : ℕ
  e_suf : List NormalPriceEntry
  hcharge : commonPrefixCharge + c_suf = bellCutCharge
  bellSuffixSched : ExecutedSchedule p anchor.ρ_mid
    (nominalBellRawDensity ρ_port σ_hid n_b n_bf f_b f_bf) c_suf e_suf
  ledger : LinkedNormalLedger (anchor.e_pre ++ e_suf)

attribute [instance] SharedBellCut.fHid SharedBellCut.dHid

/-- Composed Bell-arm `PricedBlock` anchored on the shared prefix (`charge = 11894`, normal price
`= pricedSum (anchor.e_pre ++ cut.e_suf)`). -/
def SharedBellCut.composedBlock {R : Type} [Fintype R] [DecidableEq R]
    {p : Accuracy} {ρ_port : Density (Port R)} {anchor : SharedPrefixAnchor p}
    (cut : SharedBellCut p ρ_port anchor) :
    PricedBlock p anchor.ρ₀ (nominalBellRawDensity ρ_port cut.σ_hid cut.n_b cut.n_bf cut.f_b cut.f_bf)
      bellCutCharge (anchor.e_pre ++ cut.e_suf) :=
  (PricedBlock.comp anchor.prefixBlock cut.bellSuffixSched.fold).castCost cut.hcharge rfl

/-- Actual delivered Bell output of `SharedBellCut` through BOTH exterior pullbacks. -/
def SharedBellCut.actualDelivered {R : Type} [Fintype R] [DecidableEq R]
    {p : Accuracy} {ρ_port : Density (Port R)} {anchor : SharedPrefixAnchor p}
    (cut : SharedBellCut p ρ_port anchor) : CQ Delivered (Port R) :=
  deliver (bellTerminalWithTwoExteriorPullbacks R cut.Hidden cut.n_b cut.n_bf cut.f_b cut.f_bf)
    (cut.composedBlock.channel.apply anchor.ρ₀).matrix

/-- **Constructive Bell `Runs` Theorem (`SharedBellCut.toRuns`):**
Derives `Executed.Runs` directly from `SharedBellCut` (folded from `ExecutedSchedule`, ZERO free
`ReplayChain`/`Block`, ZERO supplied `hsupport`/`hblock`, linked per-row `pricedSum` normal price,
and both concrete exterior pullbacks). -/
theorem SharedBellCut.toRuns {R : Type} [Fintype R] [DecidableEq R]
    {p : Accuracy} {ρ_port : Density (Port R)} {anchor : SharedPrefixAnchor p}
    (cut : SharedBellCut p ρ_port anchor) :
    Runs p cut.actualDelivered (appendIdeal (blocks (test R) ρ_port))
      bellCutCharge (pricedSum (anchor.e_pre ++ cut.e_suf)) := by
  have hruns := cut.composedBlock.closeRuns
    (bellTerminalWithTwoExteriorPullbacks R cut.Hidden cut.n_b cut.n_bf cut.f_b cut.f_bf)
  rwa [nominalBellRawDensity_deliver_eq] at hruns

/-- Concrete bare-cut execution anchored on a `SharedPrefixAnchor` at chronological index `j : BareCutIndex`:
- Prefix cuts (`j.val < 23`, `0.open..2.open`, charge `≤ 3454 < 3456`): exact stopping point INSIDE
  `anchor.prefixSched` (`pre.fold ∘ rem.fold = prefixBlock`), sharing the exact initial state `ρ₀`
  and prefix channel!
- Post-prefix cuts (`j.val ≥ 23`, `2.0..4.1`, charge `≥ 3459 > 3456`): exact extension
  `anchor.prefixBlock.comp bareSuffixSched.fold`! -/
inductive SharedBareCut {I Marked : Type} [Fintype I] [DecidableEq I]
    [Fintype Marked] [DecidableEq Marked]
    (p : Accuracy) (j : BareCutIndex) (A : Frame I Marked) (τ : Density I)
    (anchor : SharedPrefixAnchor p) : Type 1
  | prefixStop (hj : j.val < 23)
      (Rest : Type) [Fintype Rest] [DecidableEq Rest]
      (σ_rest : Density Rest)
      (c_rem : ℕ) (e_cut e_rem : List NormalPriceEntry)
      (hc_split : bareCutCharge j + c_rem = commonPrefixCharge)
      (he_split : e_cut ++ e_rem = anchor.e_pre)
      (preSched : ExecutedSchedule p anchor.ρ₀ (nominalBareDensity A τ σ_rest) (bareCutCharge j) e_cut)
      (remSched : ExecutedSchedule p (nominalBareDensity A τ σ_rest) anchor.ρ_mid c_rem e_rem)
      (hprefix_chan : ∀ X : CMatrix anchor.I₀ anchor.I₀,
        blockChannelMap (PricedBlock.comp preSched.fold remSched.fold) X =
          blockChannelMap anchor.prefixBlock X)
      (ledger : LinkedNormalLedger e_cut) :
      SharedBareCut p j A τ anchor
  | postBranch (hj : 23 ≤ j.val)
      (Rest : Type) [Fintype Rest] [DecidableEq Rest]
      (σ_rest : Density Rest)
      (c_suf : ℕ) (e_suf : List NormalPriceEntry)
      (hcharge : commonPrefixCharge + c_suf = bareCutCharge j)
      (bareSuffixSched : ExecutedSchedule p anchor.ρ_mid (nominalBareDensity A τ σ_rest) c_suf e_suf)
      (ledger : LinkedNormalLedger (anchor.e_pre ++ e_suf)) :
      SharedBareCut p j A τ anchor

def SharedBareCut.entries {I Marked : Type} [Fintype I] [DecidableEq I]
    [Fintype Marked] [DecidableEq Marked]
    {p : Accuracy} {j : BareCutIndex} {A : Frame I Marked} {τ : Density I}
    {anchor : SharedPrefixAnchor p} (cut : SharedBareCut p j A τ anchor) : List NormalPriceEntry := by
  cases cut with
  | prefixStop _ _ _ _ e_cut _ _ _ _ _ _ _ => exact e_cut
  | postBranch _ _ _ _ e_suf _ _ _ => exact anchor.e_pre ++ e_suf

def SharedBareCut.normalLedger {I Marked : Type} [Fintype I] [DecidableEq I]
    [Fintype Marked] [DecidableEq Marked]
    {p : Accuracy} {j : BareCutIndex} {A : Frame I Marked} {τ : Density I}
    {anchor : SharedPrefixAnchor p} (cut : SharedBareCut p j A τ anchor) :
    LinkedNormalLedger cut.entries := by
  cases cut with
  | prefixStop _ _ _ _ _ _ _ _ _ _ _ led => exact led
  | postBranch _ _ _ _ _ _ _ led => exact led

def SharedBareCut.actualDelivered {I Marked : Type} [Fintype I] [DecidableEq I]
    [Fintype Marked] [DecidableEq Marked]
    {p : Accuracy} {j : BareCutIndex} {A : Frame I Marked} {τ : Density I}
    {anchor : SharedPrefixAnchor p} (cut : SharedBareCut p j A τ anchor) : CQ Unit Marked := by
  cases cut with
  | prefixStop _ Rest _ _ _ _ _ _ preSched _ _ _ =>
      exact deliver (rawPartialTraceInstrument Marked Rest) (preSched.fold.channel.apply anchor.ρ₀).matrix
  | postBranch _ Rest _ _ _ hcharge bareSuffixSched _ =>
      let b := (PricedBlock.comp anchor.prefixBlock bareSuffixSched.fold).castCost hcharge rfl
      exact deliver (rawPartialTraceInstrument Marked Rest) (b.channel.apply anchor.ρ₀).matrix

/-- **Constructive Bare `Runs` Theorem (`SharedBareCut.toRuns`):**
Derives `Executed.Runs` directly from `SharedBareCut` (folded from `ExecutedSchedule`, ZERO free
`ReplayChain`/`Block`, ZERO supplied `hideal`, decoder-free `rawPartialTraceInstrument`, linked
per-row `pricedSum` normal price). -/
theorem SharedBareCut.toRuns {I Marked : Type} [Fintype I] [DecidableEq I]
    [Fintype Marked] [DecidableEq Marked]
    {p : Accuracy} {j : BareCutIndex} {A : Frame I Marked} {τ : Density I}
    {anchor : SharedPrefixAnchor p} (cut : SharedBareCut p j A τ anchor) :
    Runs p cut.actualDelivered (fun _ : Unit => (A.push τ).matrix)
      (bareCutCharge j) (pricedSum cut.entries) := by
  cases cut with
  | prefixStop hj Rest σ_rest c_rem e_cut e_rem hc he preSched remSched hch _ =>
      have hruns := preSched.fold.closeRuns (rawPartialTraceInstrument Marked Rest)
      rw [nominalBareDensity_deliver_eq] at hruns
      exact hruns
  | postBranch hj Rest σ_rest c_suf e_suf hcharge bareSuffixSched _ =>
      let b := (PricedBlock.comp anchor.prefixBlock bareSuffixSched.fold).castCost hcharge rfl
      have hruns := b.closeRuns (rawPartialTraceInstrument Marked Rest)
      rw [nominalBareDensity_deliver_eq] at hruns
      exact hruns

/-- Continuum physical normal-compression witness paired with a concrete `SharedBellCut` anchored
on the FIXED shared `anchor : SharedPrefixAnchor p` (ZERO free `Program`, `Runs`, `Working`,
`ReplayChain`, arbitrary `Block`, `hsupport`, `hblock`, or detached `normalError`). -/
def SharedBellApproximation {R : Type} [Fintype R] [DecidableEq R]
    {p : Accuracy} (anchor : SharedPrefixAnchor p)
    (ρ_port : Density (Port R)) (X : CQ Delivered (Port R)) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ (cut : SharedBellCut p ρ_port anchor) (r : ℝ),
      r + pricedSum (anchor.e_pre ++ cut.e_suf) ≤ 33 / 64000 + ε ∧
      physical X cut.actualDelivered r

theorem bell_working_of_shared_schedule {R : Type} [Fintype R] [DecidableEq R]
    {u : ℝ} {hu : 0 < u} {hs : u ≤ 1}
    (anchor : SharedPrefixAnchor (dial totalReplayCharge hu hs))
    (ρ_port : Density (Port R)) (X : CQ Delivered (Port R))
    (h : SharedBellApproximation anchor ρ_port X) :
    Working (dial totalReplayCharge hu hs) totalReplayCharge (33 / 64000) X
      (appendIdeal (blocks (test R) ρ_port)) := by
  intro ε hε
  obtain ⟨cut, r, hcap, hphys⟩ := h ε hε
  exact ⟨cut.actualDelivered, bellCutCharge, r, pricedSum (anchor.e_pre ++ cut.e_suf),
    hphys, cut.toRuns, all_cuts_le_total.1, hcap⟩

/-- Two-quantifier continuum bare-cut source paired with a concrete `SharedBareCut` anchored on the
FIXED shared `anchor : SharedPrefixAnchor p` (ZERO free `ReplayChain`, arbitrary `Block`, or
supplied `hideal`; linked per-row `pricedSum` normal price; preserves the unfactored joint
spectator energy bound `≤ 2⁻²²`). -/
def SharedBareApproximation {I : Type} [Fintype I] [DecidableEq I]
    {S : ℕ → Type} [∀ n, Fintype (S n)] [∀ n, DecidableEq (S n)]
    {p : Accuracy} (anchor : SharedPrefixAnchor p)
    (j : BareCutIndex) (A : ∀ n, Frame I (S n)) (τ : Density I) (P : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ (n m : ℕ) (ρ_raw : Density (S n × Fin (m + 1))) (k : Fin (m + 1) → ℕ),
      |P - purity ρ_raw| ≤ ε ∧
      (∀ s, s ≠ 0 → 1 ≤ k s) ∧
      RawBareReadouts.energy ρ_raw k ≤ RawBareReadouts.limit ∧
      ∀ δ : ℝ, 0 < δ →
        ∃ (cut : SharedBareCut p j (A n) τ anchor) (r : ℝ),
          r + pricedSum cut.entries ≤ (1 / 256 + ε) + δ ∧
          physical (fun _ : Unit => partialTraceSpec ρ_raw.matrix) cut.actualDelivered r

theorem emitted_of_shared_schedule {I : Type} [Fintype I] [DecidableEq I]
    {S : ℕ → Type} [∀ n, Fintype (S n)] [∀ n, DecidableEq (S n)]
    {u : ℝ} {hu : 0 < u} {hs : u ≤ 1}
    (anchor : SharedPrefixAnchor (dial totalReplayCharge hu hs))
    {j : BareCutIndex} {A : ∀ n, Frame I (S n)} {τ : Density I} {P : ℝ}
    (h : SharedBareApproximation anchor j A τ P) :
    Emitted (dial totalReplayCharge hu hs) totalReplayCharge A τ P := by
  intro ε hε
  obtain ⟨n, m, ρ_raw, k, hp, hk, henergy, hinner⟩ := h ε hε
  refine ⟨n, m, ρ_raw, k, hp, hk, henergy, ?_⟩
  intro δ hδ
  obtain ⟨cut, r, hcap, hphys⟩ := hinner δ hδ
  exact ⟨cut.actualDelivered, bareCutCharge j, r, pricedSum cut.entries,
    hphys, cut.toRuns, all_cuts_le_total.2 j, hcap⟩

/-- **COMPLETE CREDITED A3.4-R APPLICATION OF `ExecutedFaces.installed` (`thm:bell`, `prop:prefix`):**
Uses:
- ONE common accuracy dial `dial totalReplayCharge hu hs` (`N = 163448`, `1/[6(N+1)]` multiplying `u`);
- ONE shared `anchor : SharedPrefixAnchor` (`ρ₀`, `prefixSched : ExecutedSchedule`) shared
  simultaneously across the Bell arm (`hbell`), EVERY early bare mark (`early`), EVERY paired bare
  mark (`paired`), and the final D release (`last`);
- TWO concrete exterior `TaggedRadiationContact.fire` pullbacks (`bellTerminalWithTwoExteriorPullbacks`);
- Constructive nominal endpoints (`nominalBellRawDensity`, `nominalBareDensity` — ZERO supplied
  `hsupport`, `hblock`, `hideal`);
- Structured `ExecutedSchedule` folds built strictly from primitive + instantiated physical steps
  (including `physFullCZBlock`, `physFullCXBlock`, `physTransferBlock`, `physTwirlSealBlock`,
  `selectorBlock_deployed`, `receiveBlock`, `physDetachHandoffBlock`, `acousticResetBlock`,
  `thermalBlankBlock`) with linked per-row `pricedSum` normal prices (ZERO detached
  `NormalPriceLedger.normalError` and ZERO arbitrary `Block`/`ReplayChain`/`Program`/`Runs`);
- Strictly monotone chronological calendar `StrictBareCalendar` (forbidding repeated early/paired cuts).

Returns ALL SIX conclusions of `ExecutedFaces.installed` PLUS the `147559/207360` strict lower
bound carried onto the actual validated central Bell YES event through both exterior pullbacks. -/
theorem installed_from_shared_executed_schedule {R Hidden T : Type}
    [Fintype R] [DecidableEq R] [Fintype Hidden] [DecidableEq Hidden]
    [Fintype T] [LinearOrder T]
    {u : ℝ} {hu : 0 < u} {hs : u ≤ 1} (small : u ≤ 1 / 1024)
    (anchor : SharedPrefixAnchor (dial totalReplayCharge hu hs))
    (ρ : Density (Port R))
    (hc : (1 / 2 : ℝ) * traceNorm ((ports ρ).matrix - source.matrix) < 1 / 20)
    (n_b n_bf : ℕ) (f_b f_bf : Qubit)
    (σ : Density (BellStockSpace R Hidden n_b n_bf))
    (hbell : SharedBellApproximation anchor ρ
      (deliver (bellTerminalWithTwoExteriorPullbacks R Hidden n_b n_bf f_b f_bf) σ.matrix))
    (scale step reference actual : ℝ) (hM : 0 < scale)
    (hstep : 8 * step < 21 / 100) (hr : reference < 5 * step) (ha : actual - reference ≤ 3 * step)
    (f : Qubit → ℂ) (hf : ∑ i, f i * star (f i) = 1) (P : T → ℝ)
    (first both receipt release : T) (hfirst : first ≤ both) (hboth : both ≤ receipt)
    (idle : ∀ t < first, WholeBareCalendar.Quiet (P t))
    (cal : StrictBareCalendar first both receipt)
    (early : ∀ t, first ≤ t → t < both →
      SharedBareApproximation anchor (cal.earlyIdx t)
        signal (outer (ports ρ)).marginalRight (P t))
    (paired : ∀ t, t ∈ Set.Icc first receipt → both ≤ t →
      SharedBareApproximation anchor (cal.pairedIdx t)
        pair (outer (ports ρ)) (P t))
    (last : SharedBareApproximation anchor ⟨44, by decide⟩
      diary (joint (outer (ports ρ)) (Density.pure f hf)).marginalRight (P release)) :
    (∀ b, 147559 / 207360 <
        mass (AppendedHandler.yes b)
          (deliver (bellTerminalWithTwoExteriorPullbacks R Hidden n_b n_bf f_b f_bf) σ.matrix)) ∧
    147559 / 207360 <
      mass (AppendedHandler.yes true)
        (deliver
          (via (exteriorTwoPullbackFrame R Hidden n_b n_bf f_b f_bf)
            (via (equivFrame (bellStockEquiv R Hidden n_b n_bf))
              (Executed.group Prod.snd (bellRawInstrument R (StockHidden Hidden n_b n_bf)))))
          σ.matrix) ∧
    scale * actual < 21 / 100 * scale ∧
    (∀ t ≤ receipt, k11EarlyPurityFloor < P t ∧ floorBits (P t) = 0) ∧
    (0 < P release ∧ P release < k11LatePurityCeil ∧ 1 ≤ floorBits (P release)) ∧
    receipt < release ∧
    ∃ t, receipt < t ∧ (∀ s, floorBits (P s) ≤ floorBits (P t)) ∧
      ∀ s < t, floorBits (P s) < floorBits (P t) := by
  have hbase := Executed.installed (N := totalReplayCharge) (hu := hu) (hs := hs) small ρ hc σ
    (bellTerminalWithTwoExteriorPullbacks R Hidden n_b n_bf f_b f_bf)
    (bell_working_of_shared_schedule anchor ρ _ hbell)
    scale step reference actual hM hstep hr ha f hf P first both receipt release hfirst hboth
    idle
    (fun t h1 h2 => emitted_of_shared_schedule anchor (early t h1 h2))
    (fun t h1 h2 => emitted_of_shared_schedule anchor (paired t h1 h2))
    (emitted_of_shared_schedule anchor last)
  have hincl := bellTerminalWithTwoExteriorPullbacks_counted_le_central n_b n_bf f_b f_bf σ
  exact ⟨hbase.1, (hbase.1 true).trans_le hincl, hbase.2.1, hbase.2.2.1, hbase.2.2.2.1,
    hbase.2.2.2.2.1, hbase.2.2.2.2.2⟩

end SixBirdsBH.Closure.Smoothness.ExecutedReplay
