import SixBirdsBH.Closure.Smoothness.ExecutedReplayBlocks

/-!
# Complete Bell Terminal (512 → 128), Raw Bare Terminals, and Exact 46-Cut Accounting (A3.4 Module 3)

Constructs:
1. Complete coordinate-bra instrument `coordBraInstrument` tracing all hidden factors while
   retaining visible ports and references, and the grouped Bell terminal `bellTerminalInstrument`
   partitioning all `512` full histories `FullRecord = Flags × Delivered` into `128` delivered
   outcomes `Delivered = Fine × Bool` via `JointFlagTerminal.group counted`:
   - `card_fullRecord : Fintype.card FullRecord = 512`, `card_delivered : Fintype.card Delivered = 128`;
   - `bellTerminal_mass_one`: total mass `= 1` across all 512 histories (including failed/noisy trials);
   - `bellTerminal_ideal_eq_appendIdeal`: exact ideal grouped output equals `appendIdeal (blocks (test R) ρ)`;
   - `bellTerminal_counted_le_central`: counted YES included in actual validated central YES;
   - `bellTerminal_failed_flag_rejected`: adversarial failed-flag control (`s = (1, 0)` with zero
     arrivals and `y = true` passes local test `yes true` yet is rejected by `counted`).
   Exterior simultaneous comparison `via` pullbacks (`bellWithExteriorPullback`) remain outside
   the physical handler pulse count (`Program` charge unchanged).
2. Raw bare-cut terminal `rawPartialTraceInstrument` (NO terminal decoder), delivering
   `fun _ : Unit => partialTraceSpec X` identically for ALL matrices `X : CMatrix (Marked × Rest) (Marked × Rest)`.
3. Exact 46-cut schedule & cost accounting (`bellCutCharge = 11894`, 45 bare cuts `3128..3593`
   with `∑ bare = 151554`, `totalReplayCharge = 163448`, `commonPrefixRows = 3469`, common dial
   `dial 163448 hu hs` with coefficient `1/[6(N+1)]` multiplying `u`, separate `NormalPriceLedger`,
   and shared-prefix `shared_prefix_runs` assembly theorem).
-/

noncomputable section
open scoped Matrix Kronecker Matrix.Norms.L2Operator BigOperators
namespace SixBirdsBH.Closure.Smoothness.ExecutedReplay

open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Instruments
open SixBirdsBH.Closure.Smoothness.CompleteSuffix
open SixBirdsBH.Closure.Smoothness.CalibratedCommands
open SixBirdsBH.Closure.Smoothness.JointWordErrors
open SixBirdsBH.Closure.Smoothness.NormalRecordPrices
open SixBirdsBH.Closure.Smoothness.ReadoutReplacements
open SixBirdsBH.Closure.Smoothness.CalibratedPulses
open SixBirdsBH.Closure.Smoothness.CompletedFlaggedBell
open SixBirdsBH.Closure.Smoothness.GroupedBellRecords
open SixBirdsBH.Closure.Smoothness.WholeRadiationChart
open SixBirdsBH.Closure.Smoothness.Executed
open SixBirdsBH.Closure.Smoothness.AppendedHandler
open SixBirdsBH.Closure.Smoothness.FilteredPortSource
open SixBirdsBH.Access.TerminalField

set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1700000

/-! ### Section 1: Complete Coordinate-Bra Instrument & 512 → 128 Grouped Bell Terminal -/

/-- Exact cardinalities of the complete Bell history space (`512`) and delivered space (`128`). -/
theorem card_fine : Fintype.card Fine = 64 := by
  simp [Fine, AB, Flags, Qubit, Fintype.card_prod]

theorem card_delivered : Fintype.card Delivered = 128 := by
  simp [Delivered, Fintype.card_prod]

theorem card_fullRecord : Fintype.card FullRecord = 512 := by
  simp [FullRecord, Flags, Qubit, Fintype.card_prod]

/-- Complete coordinate-bra instrument projecting onto classical record `c : C` and tracing
every hidden basis label `h : H` while retaining the visible port and reference `O`. -/
def coordBraInstrument (O C H : Type) [Fintype O] [DecidableEq O]
    [Fintype C] [DecidableEq C] [Fintype H] [DecidableEq H] :
    Instrument (O × C × H) O C H where
  op c h := fun o p => if p = (o, c, h) then 1 else 0
  complete := by
    ext ⟨o₁, c₁, h₁⟩ ⟨o₂, c₂, h₂⟩
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply]
    have hterm : ∀ (c : C) (h : H),
        (∑ o : O,
          star (if (o₁, c₁, h₁) = (o, c, h) then (1 : ℂ) else 0) *
            (if (o₂, c₂, h₂) = (o, c, h) then 1 else 0)) =
        if c₁ = c ∧ h₁ = h ∧ (o₁, c₁, h₁) = (o₂, c₂, h₂) then 1 else 0 := fun c h => by
      rw [Finset.sum_eq_single o₁]
      · by_cases h1 : (o₁, c₁, h₁) = (o₁, c, h)
        · have hc : c₁ = c := congrArg (fun p => p.2.1) h1
          have hh : h₁ = h := congrArg (fun p => p.2.2) h1
          subst hc hh
          simp [eq_comm]
        · have hnot : ¬ (c₁ = c ∧ h₁ = h) := fun ⟨hc, hh⟩ => h1 (by subst hc hh; rfl)
          rw [if_neg h1]
          simp only [star_zero, zero_mul]
          by_cases hc : c₁ = c
          · by_cases hh : h₁ = h
            · exact (hnot ⟨hc, hh⟩).elim
            · simp [hh]
          · simp [hc]
      · intro o _ ho
        have hne : (o₁, c₁, h₁) ≠ (o, c, h) := fun heq => ho (congrArg Prod.fst heq).symm
        simp [hne]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    simp_rw [hterm]
    rw [Finset.sum_eq_single c₁]
    · rw [Finset.sum_eq_single h₁]
      · simp
      · intro h _ hh; simp [Ne.symm hh]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    · intro c _ hc; simp [Ne.symm hc]
    · intro hm; exact (hm (Finset.mem_univ _)).elim

theorem coordBraInstrument_deliver_entry {O C H : Type} [Fintype O] [DecidableEq O]
    [Fintype C] [DecidableEq C] [Fintype H] [DecidableEq H]
    (X : CMatrix (O × C × H) (O × C × H)) (c : C) (o₁ o₂ : O) :
    deliver (coordBraInstrument O C H) X c o₁ o₂ = ∑ h : H, X (o₁, c, h) (o₂, c, h) := by
  simp only [deliver, Instrument.branch, krausMap, coordBraInstrument, Matrix.sum_apply,
    Matrix.mul_apply, Matrix.conjTranspose_apply]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Finset.sum_eq_single (o₂, c, h)]
  · rw [Finset.sum_eq_single (o₁, c, h)]
    · simp
    · intro p _ hp; simp [hp]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  · intro p _ hp; simp [hp]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

/-- Raw 512-history Bell instrument on `Port R × FullRecord × Hidden`. -/
def bellRawInstrument (R Hidden : Type) [Fintype R] [DecidableEq R]
    [Fintype Hidden] [DecidableEq Hidden] :
    Instrument (Port R × FullRecord × Hidden) (Port R) FullRecord Hidden :=
  coordBraInstrument (Port R) FullRecord Hidden

/-- Grouped 128-outcome Bell terminal instrument summing all 512 histories via `counted`. -/
def bellTerminalInstrument (R Hidden : Type) [Fintype R] [DecidableEq R]
    [Fintype Hidden] [DecidableEq Hidden] :
    Instrument (Port R × FullRecord × Hidden) (Port R) Delivered (FullRecord × Hidden) :=
  Executed.group counted (bellRawInstrument R Hidden)

/-- Precomposing exterior tagged-exchange comparison pullbacks via `via` does NOT add any
physical handler pulses (exact `via` pullback outside handler charge). -/
def bellWithExteriorPullback {R Hidden G : Type} [Fintype R] [DecidableEq R]
    [Fintype Hidden] [DecidableEq Hidden] [Fintype G] [DecidableEq G]
    (E_ext : Frame G (Port R × FullRecord × Hidden)) :
    Instrument G (Port R) Delivered (FullRecord × Hidden) :=
  via E_ext (bellTerminalInstrument R Hidden)

theorem bellTerminal_mass_one {R Hidden : Type} [Fintype R] [DecidableEq R]
    [Fintype Hidden] [DecidableEq Hidden]
    (σ : Density (Port R × FullRecord × Hidden)) :
    ∑ d : Delivered, ((deliver (bellTerminalInstrument R Hidden) σ.matrix d).trace).re = 1 :=
  Executed.total σ (bellTerminalInstrument R Hidden)

set_option maxRecDepth 8192 in
/-- **Exact ideal grouped Bell output:**
If the ideal terminal density `τ` on `Port R × FullRecord × Hidden` is supported on exact-flag,
exact-handler records `(c.2, c, decide (c ∈ completedRecords))` whose hidden-traced block at
`c : Fine` equals `blocks (test R) ρ c`, then `deliver bellTerminalInstrument τ.matrix` equals
`appendIdeal (blocks (test R) ρ)` identically. -/
theorem bellTerminal_ideal_eq_appendIdeal {R Hidden : Type} [Fintype R] [DecidableEq R]
    [Fintype Hidden] [DecidableEq Hidden]
    (ρ : Density (Port R)) (τ : Density (Port R × FullRecord × Hidden))
    (hsupport : ∀ (x : FullRecord),
      x.1 ≠ x.2.1.2 ∨ x.2.2 ≠ decide (x.2.1 ∈ completedRecords) →
      deliver (bellRawInstrument R Hidden) τ.matrix x = 0)
    (hblock : ∀ (c : Fine),
      deliver (bellRawInstrument R Hidden) τ.matrix (c.2, c, decide (c ∈ completedRecords)) =
        blocks (test R) ρ c) :
    deliver (bellTerminalInstrument R Hidden) τ.matrix = appendIdeal (blocks (test R) ρ) := by
  unfold bellTerminalInstrument
  rw [Executed.grouping]
  funext ⟨c, y⟩
  unfold Executed.merge appendIdeal
  by_cases hy : y = decide (c ∈ completedRecords)
  · subst hy
    rw [if_pos rfl]
    rw [Finset.sum_eq_single (c.2, c, decide (c ∈ completedRecords))]
    · rw [if_pos (Executed.exact_flag c c.2 (decide (c ∈ completedRecords)) rfl rfl)]
      exact hblock c
    · intro x _ hx
      by_cases hok : x.1 = x.2.1.2 ∧ x.2.2 = decide (x.2.1 ∈ completedRecords)
      · have hcnt := Executed.exact_flag x.2.1 x.1 x.2.2 hok.1.symm hok.2
        by_cases hEq : counted x = (c, decide (c ∈ completedRecords))
        · rw [hcnt] at hEq
          have hc : x.2.1 = c := congrArg Prod.fst hEq
          have h1 : x.1 = c.2 := by rw [hok.1, hc]
          have h2 : x.2.2 = decide (c ∈ completedRecords) := by rw [hok.2, hc]
          exact (hx (Prod.ext h1 (Prod.ext hc h2))).elim
        · simp [hEq]
      · have hdisj : x.1 ≠ x.2.1.2 ∨ x.2.2 ≠ decide (x.2.1 ∈ completedRecords) := by
          tauto
        simp [hsupport x hdisj]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  · rw [if_neg hy]
    apply Finset.sum_eq_zero
    intro x _
    by_cases hok : x.1 = x.2.1.2 ∧ x.2.2 = decide (x.2.1 ∈ completedRecords)
    · have hcnt := Executed.exact_flag x.2.1 x.1 x.2.2 hok.1.symm hok.2
      have hne : counted x ≠ (c, y) := by
        rw [hcnt]
        intro heq
        have hc : x.2.1 = c := congrArg Prod.fst heq
        have h2 : x.2.2 = y := congrArg Prod.snd heq
        exact hy (by rw [← h2, hok.2, hc])
      simp [hne]
    · have hdisj : x.1 ≠ x.2.1.2 ∨ x.2.2 ≠ decide (x.2.1 ∈ completedRecords) := by tauto
      simp [hsupport x hdisj]

/-- Counted Bell YES event is always included in the actual validated central YES event. -/
theorem bellTerminal_counted_le_central {R Hidden : Type} [Fintype R] [DecidableEq R]
    [Fintype Hidden] [DecidableEq Hidden]
    (σ : Density (Port R × FullRecord × Hidden)) :
    mass (yes true) (deliver (bellTerminalInstrument R Hidden) σ.matrix) ≤
      mass (yes true) (deliver (Executed.group Prod.snd (bellRawInstrument R Hidden)) σ.matrix) :=
  Executed.inclusion (bellRawInstrument R Hidden) σ

/-- **Adversarial failed-flag control:**
An original failed source flag `s = (1, 0)` followed by a faulty copy producing zero arrivals
`c = (((0, 0), (0, 0)), (0, 0)) ∈ completedRecords` and an asserted handler bit `y = true`
passes the local validated central test (`x.2 ∈ yes true`) yet is REJECTED by the counted
joint event (`counted x ∉ yes true` and `counted x ∉ yes false`). -/
theorem bellTerminal_failed_flag_rejected :
    let c₀ : Fine := (((0, 0), (0, 0)), (0, 0))
    let x_bad : FullRecord := ((1, 0), (c₀, true))
    c₀ ∈ completedRecords ∧
    x_bad.2 ∈ yes true ∧
    counted x_bad ∉ yes true ∧
    counted x_bad ∉ yes false := by
  simp [completedRecords, yes, counted]

/-! ### Section 2: Complete Raw Bare-Cut Terminal (NO Terminal Decoder) -/

/-- Complete raw partial-trace instrument tracing `Rest` and retaining the exact marked outgoing
factors `Marked` with NO terminal decoder. -/
def rawPartialTraceInstrument (Marked Rest : Type) [Fintype Marked] [DecidableEq Marked]
    [Fintype Rest] [DecidableEq Rest] :
    Instrument (Marked × Rest) Marked Unit Rest where
  op _ r := (partialTraceRightKraus Marked Rest).op r
  complete := by
    simpa [Fintype.sum_unique] using (partialTraceRightKraus Marked Rest).complete

theorem rawPartialTraceInstrument_deliver {Marked Rest : Type} [Fintype Marked] [DecidableEq Marked]
    [Fintype Rest] [DecidableEq Rest] (X : CMatrix (Marked × Rest) (Marked × Rest)) :
    deliver (rawPartialTraceInstrument Marked Rest) X = fun _ : Unit => partialTraceSpec X := by
  funext u
  cases u
  have h1 : deliver (rawPartialTraceInstrument Marked Rest) X () =
      krausMap (partialTraceRightKraus Marked Rest).op X := rfl
  rw [h1, partialTraceRightKraus_map]
  rfl

/-! ### Section 3: Exact 46-Cut Schedule, Cost Sequence, Common Prefix, and Common Dial -/

/-- Classification of the 45 bare cuts in the executed schedule. -/
inductive BareCutKind : Type
  | empty
  | earlyB
  | pairedBFlag
  | receipt
  | threeFactorF
  | finalD
  deriving DecidableEq, Repr

/-- Index over the 45 chronological bare cuts (`0..44`). -/
abbrev BareCutIndex := Fin 45

def bareCutKind (j : BareCutIndex) : BareCutKind :=
  if j.val < 11 then .empty
  else if j.val < 22 then .earlyB
  else if j.val < 33 then .pairedBFlag
  else if j.val = 33 then .receipt
  else if j.val < 44 then .threeFactorF
  else .finalD

/-- Exact finite charged call count at each of the 45 bare cuts:
- Empty (`0..10`): `3128 + j`
- B only (`11..21`): `3280 + 3 * (j - 11)`
- Paired (`22..32`): `3454 + 5 * (j - 22)`
- Receipt (`33`): `3509`
- F-bearing (`34..43`): `3516 + 7 * (j - 34)`
- Final D (`44`): `3593`. -/
def bareCutCharge (j : BareCutIndex) : ℕ :=
  if j.val < 11 then 3128 + j.val
  else if j.val < 22 then 3280 + 3 * (j.val - 11)
  else if j.val < 33 then 3454 + 5 * (j.val - 22)
  else if j.val = 33 then 3509
  else if j.val < 44 then 3516 + 7 * (j.val - 34)
  else 3593

/-- Exact Bell cut charge (`11,894`), total bare charge (`151,554`), total charged calls (`163,448`),
and corrected common-prefix row count (`3,469`, including both analytical history refinements). -/
def bellCutCharge : ℕ := 11894
def bareTotalCharge : ℕ := 151554
def totalReplayCharge : ℕ := 163448
def commonPrefixRows : ℕ := 3469

theorem bareCut_kind_counts :
    (Finset.univ.filter fun j : BareCutIndex => bareCutKind j = .empty).card = 11 ∧
    (Finset.univ.filter fun j : BareCutIndex => bareCutKind j = .earlyB).card = 11 ∧
    (Finset.univ.filter fun j : BareCutIndex => bareCutKind j = .pairedBFlag).card = 11 ∧
    (Finset.univ.filter fun j : BareCutIndex => bareCutKind j = .receipt).card = 1 ∧
    (Finset.univ.filter fun j : BareCutIndex => bareCutKind j = .threeFactorF).card = 10 ∧
    (Finset.univ.filter fun j : BareCutIndex => bareCutKind j = .finalD).card = 1 := by
  decide

theorem sum_bareCutCharge_eq :
    (∑ j : BareCutIndex, bareCutCharge j) = bareTotalCharge := by
  decide

theorem landmark_bareCutCharges :
    bareCutCharge ⟨0, by decide⟩ = 3128 ∧
    bareCutCharge ⟨11, by decide⟩ = 3280 ∧
    bareCutCharge ⟨22, by decide⟩ = 3454 ∧
    bareCutCharge ⟨33, by decide⟩ = 3509 ∧
    bareCutCharge ⟨34, by decide⟩ = 3516 ∧
    bareCutCharge ⟨44, by decide⟩ = 3593 := by
  decide

theorem totalReplayCharge_eq :
    bellCutCharge + (∑ j : BareCutIndex, bareCutCharge j) = totalReplayCharge := by
  rw [sum_bareCutCharge_eq]
  decide

theorem all_cuts_le_total :
    bellCutCharge ≤ totalReplayCharge ∧ ∀ j : BareCutIndex, bareCutCharge j ≤ totalReplayCharge := by
  refine ⟨by decide, fun j => ?_⟩
  have hle : bareCutCharge j ≤ ∑ k : BareCutIndex, bareCutCharge k :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  rw [sum_bareCutCharge_eq] at hle
  exact hle.trans (by decide)

/-- **Common dial budget theorem (`1/[6(N+1)]` share multiplying `u`, `N = 163448`):**
Establishes that the rational share `1 / (6 * (163448 + 1))` multiplies `u` (never an absolute
tolerance), and bounds every single cut AND the full 46-cut sum strictly below `u`. -/
theorem common_dial_budget_shares {u : ℝ} (hu : 0 < u) (hs : u ≤ 1) :
    let p := dial totalReplayCharge hu hs
    p.b = u / (6 * ((totalReplayCharge : ℝ) + 1)) ∧
    6 * p.b = u / ((totalReplayCharge : ℝ) + 1) ∧
    (bellCutCharge : ℝ) * (6 * p.b) < u ∧
    (∀ j : BareCutIndex, (bareCutCharge j : ℝ) * (6 * p.b) < u) ∧
    ((bellCutCharge + ∑ j : BareCutIndex, bareCutCharge j : ℕ) : ℝ) * (6 * p.b) < u := by
  intro p
  have hNpos : (0 : ℝ) < (totalReplayCharge : ℝ) + 1 := by
    unfold totalReplayCharge; positivity
  have hpb : p.b = u / (6 * ((totalReplayCharge : ℝ) + 1)) := by
    simp [p, dial, share, div_div, mul_comm]
  have h6 : 6 * p.b = u / ((totalReplayCharge : ℝ) + 1) := by
    rw [hpb]
    have hNne : (totalReplayCharge : ℝ) + 1 ≠ 0 := hNpos.ne'
    field_simp [hNne]
  have hlt_of_le : ∀ n : ℕ, n ≤ totalReplayCharge → (n : ℝ) * (6 * p.b) < u := fun n hn => by
    rw [h6]
    have hnR : (n : ℝ) < (totalReplayCharge : ℝ) + 1 := by
      have : (n : ℝ) ≤ (totalReplayCharge : ℝ) := by exact_mod_cast hn
      linarith
    calc
      (n : ℝ) * (u / ((totalReplayCharge : ℝ) + 1))
          = ((n : ℝ) / ((totalReplayCharge : ℝ) + 1)) * u := by ring
      _ < 1 * u := by
            apply mul_lt_mul_of_pos_right _ hu
            exact (div_lt_one hNpos).mpr hnR
      _ = u := one_mul u
  refine ⟨hpb, h6, hlt_of_le bellCutCharge all_cuts_le_total.1,
    fun j => hlt_of_le (bareCutCharge j) (all_cuts_le_total.2 j), ?_⟩
  rw [totalReplayCharge_eq]
  exact hlt_of_le totalReplayCharge le_rfl

/-- Separate normal-price ledger for a replayed cut (strictly separated from unit finite charges):
records the exact category multiplicities (`6` selector-0, `6` selector-1, `6` receive, `1` spent-warm,
`1` joint-prep, matching calibrated-radiation and propagation/crossing counts) and real error totals. -/
structure NormalPriceLedger where
  selector0Count : ℕ
  selector1Count : ℕ
  receiveCount : ℕ
  spentWarmCount : ℕ
  jointPrepCount : ℕ
  calibratedRowCount : ℕ
  propCrossingCount : ℕ
  selector0Ok : selector0Count = 6
  selector1Ok : selector1Count = 6
  receiveOk : receiveCount = 6
  spentWarmOk : spentWarmCount = 1
  jointPrepOk : jointPrepCount = 1
  crossingMatch : calibratedRowCount = propCrossingCount
  normalError : ℝ

/-- **Shared-prefix compositional cut assembly:**
Given ONE shared prefix `Block` (`b_pre`, covering the common producer/early-clock prefix) and
separate Bell and bare suffix `Block`s closing at `bellTerminalInstrument` and
`rawPartialTraceInstrument`, constructs BOTH `Executed.Runs` witnesses simultaneously from
the identical prefix block with exact additive finite charges and normal prices. -/
theorem shared_prefix_runs {p : Accuracy}
    {I₀ I_mid I_bell I_bare R Hidden Marked Rest : Type}
    [Fintype I₀] [DecidableEq I₀] [Fintype I_mid] [DecidableEq I_mid]
    [Fintype I_bell] [DecidableEq I_bell] [Fintype I_bare] [DecidableEq I_bare]
    [Fintype R] [DecidableEq R] [Fintype Hidden] [DecidableEq Hidden]
    [Fintype Marked] [DecidableEq Marked] [Fintype Rest] [DecidableEq Rest]
    {ρ₀ : Density I₀} {ρ_mid : Density I_mid}
    {τ_bell : Density (Port R × FullRecord × Hidden)}
    {τ_bare : Density (Marked × Rest)}
    {c_pre c_bell c_bare : ℕ} {d_pre d_bell d_bare : ℝ}
    (b_pre : Block p ρ₀ ρ_mid c_pre d_pre)
    (b_bell : Block p ρ_mid τ_bell c_bell d_bell)
    (b_bare : Block p ρ_mid τ_bare c_bare d_bare) :
    let M_bell := bellTerminalInstrument R Hidden
    let M_bare := rawPartialTraceInstrument Marked Rest
    Runs p (deliver M_bell ((b_pre.comp b_bell).channel.apply ρ₀).matrix)
      (deliver M_bell τ_bell.matrix) (c_pre + c_bell) (d_pre + d_bell) ∧
    Runs p (deliver M_bare ((b_pre.comp b_bare).channel.apply ρ₀).matrix)
      (deliver M_bare τ_bare.matrix) (c_pre + c_bare) (d_pre + d_bare) :=
  ⟨(b_pre.comp b_bell).closeRuns (bellTerminalInstrument R Hidden),
   (b_pre.comp b_bare).closeRuns (rawPartialTraceInstrument Marked Rest)⟩

end SixBirdsBH.Closure.Smoothness.ExecutedReplay
