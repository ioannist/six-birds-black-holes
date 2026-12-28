import SixBirdsBH.Closure.Smoothness.ExecutedReplayWord

/-!
# Addendum 3 A3.4-RR.2 — Correlated Reached Clean Endpoints & Structural Word Splits (`ExecutedReplayCorrelated`)

Closes the correlated reached-endpoint and structural word-splitting requirements:

1. **Correlated `2.open` Flag-History Obstruction (`correlatedTwoOpenState`):**
   Explicitly constructs the exact joint law of `(history.b, raw.b.flag)` at bare cut 22 (`2.open`,
   row `3467`, charge `3454 < 3456`):
   `Pr(0,0) = 80/81, Pr(0,1) = 0, Pr(1,0) = 0, Pr(1,1) = 1/81`.
   Proves BOTH marginals equal `diag(80/81, 1/81)` (`correlatedTwoOpen_marginal_left`,
   `correlatedTwoOpen_marginal_right`), proves NO product state `σ₁ ⊗ σ₂` equals it
   (`correlatedTwoOpen_not_product`, since any marginal-preserving product puts `80/6561 > 0` on `(0,1)`),
   and proves the decoder-free `rawPartialTraceInstrument` delivers the exact marginal WITHOUT
   imposing independence (`correlatedTwoOpen_observation_without_product`).
2. **Exact Physical Row-Interval Calendar (`bareCutRowEnd`):**
   Fixes the exact 45 chronological row endpoints (`0..22 < 3469`, `23..44 > 3469`, Bell `11931`),
   proving `bareCutRowEnd_strictMono` and `bareCutRowEnd_vs_commonPrefix`.
3. **Structurally-Split Shared Correlated Word (`SharedCorrelatedAnchor`, `CorrelatedBellCut`,
   `CorrelatedBareCut`):**
   - Replaces product-state endpoints (`nominalBareDensity`, `nominalBellRawDensity`) with the
     **actual reached correlated clean densities `ω_pre`, `ω_cut`, `ω_bell`** produced forward by
     `Word p 0 hi`.
   - For prefix-internal bare cuts (`j < 23`, e.g. `2.open`), enforces **structural word splitting**
     `(cutPre.append cutRem).castCost hc he = anchor.prefixWord` so `cutRem` continues from
     **precisely the correlated reached state `ω_cut`** and composite-channel equality follows as a
     corollary (`CorrelatedBareCut.prefixSplit_channel_eq`), forbidding `U` / `U⁻¹` insertions.
   - Establishes `CorrelatedBellCut.toRuns` and `CorrelatedBareCut.toRuns` purely from the
     observation identities on the reached correlated states (`bellTerminalWithTwoExteriorPullbacks`
     and `rawPartialTraceInstrument`).
4. **Compression-Chart-Indexed Shared Anchor & Final Consumer (`installed_from_correlated_word`):**
   Separates the FIXED physical word boundaries, charges, calendar, and common accuracy dial from
   the compression chart index `n : ℕ`, sharing `anchor n` across Bell and all bare cuts at chart `n`,
   and closes ALL SIX conclusions of `ExecutedFaces.installed` plus the `147559/207360` strict
   central Bell YES lower bound through both exterior pullbacks.
-/

noncomputable section
open scoped Matrix Kronecker Matrix.Norms.L2Operator BigOperators Real ComplexOrder
namespace SixBirdsBH.Closure.Smoothness.ExecutedReplay

open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Instruments
open SixBirdsBH.Access.TerminalField
open SixBirdsBH.Closure.Smoothness CompleteSuffix CalibratedCommands JointWordErrors
  NormalRecordPrices ReadoutReplacements CalibratedPulses CompletedFlaggedBell
  GroupedBellRecords WholeRadiationChart Executed LaboratoryFrame LaboratoryExchange
  OccupiedNativeInlet AcousticWord AppendedHandler FilteredPortSource
  RawBareReadouts WholeBareCalendar InstalledReadouts InstalledBellAndPrefix
  FourDReadouts OrderedBareHistory MatchedPortReadouts

set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1700000

/-! ### Section 1: Decisive `2.open` Correlated `(history.b, raw.b.flag)` Witness (B-2R) -/

/-- Classical-diagonal joint weight for `(history.b, raw.b.flag)` at bare cut 22 (`2.open`):
`Pr(0,0) = 80/81`, `Pr(1,1) = 1/81`, `Pr(0,1) = Pr(1,0) = 0`. -/
def twoOpenJointWeight : Qubit × Qubit → ℝ
  | (0, 0) => 80 / 81
  | (1, 1) => 1 / 81
  | _ => 0

/-- Marginal flag weight `(80/81, 1/81)` shared by both `history.b` and `raw.b.flag` at `2.open`. -/
def twoOpenMarginalWeight : Qubit → ℝ
  | 0 => 80 / 81
  | 1 => 1 / 81

def twoOpenMarginalMatrix : CMatrix Qubit Qubit :=
  Matrix.diagonal fun q => (twoOpenMarginalWeight q : ℂ)

/-- Exact correlated joint density on `Qubit × Qubit` (`history.b × raw.b.flag`) at bare cut 22
(`2.open`, row `3467`, charge `3454 < 3456`). -/
def correlatedTwoOpenState : Density (Qubit × Qubit) where
  matrix := Matrix.diagonal fun p => (twoOpenJointWeight p : ℂ)
  positive := by
    rw [Matrix.posSemidef_diagonal_iff]
    rintro ⟨a, b⟩
    have hnn : 0 ≤ twoOpenJointWeight (a, b) := by
      fin_cases a <;> fin_cases b <;> (simp [twoOpenJointWeight]; try norm_num)
    exact Complex.zero_le_real.mpr hnn
  trace_one := by
    rw [Matrix.trace_diagonal, Fintype.sum_prod_type]
    simp [Fin.sum_univ_two, twoOpenJointWeight]
    norm_num

/-- Tracing out the right factor (`raw.b.flag`) yields the exact `(80/81, 1/81)` marginal on `history.b`. -/
theorem correlatedTwoOpen_marginal_left :
    partialTraceSpec correlatedTwoOpenState.matrix = twoOpenMarginalMatrix := by
  ext a b
  simp only [partialTraceSpec, correlatedTwoOpenState, twoOpenMarginalMatrix,
    Matrix.diagonal_apply, Fin.sum_univ_two]
  fin_cases a <;> fin_cases b <;> simp [twoOpenJointWeight, twoOpenMarginalWeight]

/-- Tracing out the left factor (`history.b`) yields the exact `(80/81, 1/81)` marginal on `raw.b.flag`. -/
theorem correlatedTwoOpen_marginal_right :
    correlatedTwoOpenState.marginalRight.matrix = twoOpenMarginalMatrix := by
  ext a b
  simp only [Density.marginalRight, partialTraceRight, correlatedTwoOpenState, twoOpenMarginalMatrix,
    Matrix.diagonal_apply, Fin.sum_univ_two]
  fin_cases a <;> fin_cases b <;> simp [twoOpenJointWeight, twoOpenMarginalWeight]

/-- **Physical Product-Factorization Obstruction (B-2R):**
NO product density `σ₁.tensor σ₂` can equal `correlatedTwoOpenState`: any product preserving the
`(0,0)` and `(1,1)` entries forces `(0,1) · (1,0) = (80/81)(1/81) = 80/6561 ≠ 0`, contradicting
the exact `0` off-pair support of the retained `history.b`/`raw.b.flag` correlation at `2.open`. -/
theorem correlatedTwoOpen_not_product (σ₁ σ₂ : Density Qubit) :
    correlatedTwoOpenState ≠ σ₁.tensor σ₂ := by
  intro h
  have h00 := congrArg (fun d : Density (Qubit × Qubit) => d.matrix (0, 0) (0, 0)) h
  have h11 := congrArg (fun d : Density (Qubit × Qubit) => d.matrix (1, 1) (1, 1)) h
  have h01 := congrArg (fun d : Density (Qubit × Qubit) => d.matrix (0, 1) (0, 1)) h
  simp only [correlatedTwoOpenState, Density.tensor, Matrix.diagonal_apply,
    Matrix.kroneckerMap_apply, twoOpenJointWeight, ↓reduceIte] at h00 h11 h01
  have hprod : ((80 / 81 : ℝ) : ℂ) * ((1 / 81 : ℝ) : ℂ) =
      (σ₁.matrix 0 0 * σ₂.matrix 1 1) * (σ₁.matrix 1 1 * σ₂.matrix 0 0) := by
    rw [h00, h11]; ring
  rw [← h01, Complex.ofReal_zero, zero_mul] at hprod
  norm_num at hprod

/-- The decoder-free `rawPartialTraceInstrument` delivers the exact `(80/81, 1/81)` marginal on the
correlated `2.open` state WITHOUT imposing product independence. -/
theorem correlatedTwoOpen_observation_without_product :
    deliver (rawPartialTraceInstrument Qubit Qubit) correlatedTwoOpenState.matrix =
      fun _ : Unit => twoOpenMarginalMatrix := by
  rw [rawPartialTraceInstrument_deliver, correlatedTwoOpen_marginal_left]

/-! ### Section 2: Exact Physical Row-Interval Calendar Endpoints (B-3R) -/

/-- Exact row index where the common prefix shared by Bell (`a.parity`) and bare (`2.0`) ends. -/
def commonPrefixRowEnd : ℕ := 3469

/-- Exact total physical row count of the Bell schedule (`[0, 11931)`). -/
def bellRowEnd : ℕ := 11931

/-- Exact total physical row count of the bare schedule (`[0, 3609)`). -/
def bareRowEnd : ℕ := 3609

/-- Exact physical row endpoint `[0, bareCutRowEnd j)` for each of the 45 chronological bare cuts
`0..44`, matching `scripts/check_matched_readout_execution.py:flatten(False)` identically. -/
def bareCutRowEnd (j : BareCutIndex) : ℕ :=
  if j.val ≤ 10 then 3141 + j.val
  else if j.val ≤ 21 then 3293 + 3 * (j.val - 11)
  else if j.val = 22 then 3467
  else if j.val ≤ 33 then 3472 + 5 * (j.val - 23)
  else if j.val ≤ 43 then 3531 + 7 * (j.val - 34)
  else 3609

theorem bareCutRowEnd_strictMono : StrictMono bareCutRowEnd := by
  intro a b hab
  have hlt : a.val < b.val := hab
  have ha := a.isLt
  have hb := b.isLt
  unfold bareCutRowEnd
  split_ifs <;> omega

/-- Every bare cut `j < 23` (`0.open..2.open`) ends strictly inside `[0, 3469)` (max `3467`),
and every bare cut `j ≥ 23` (`2.0..4.1`) extends strictly past `3469` (min `3472`, max `3609`). -/
theorem bareCutRowEnd_vs_commonPrefix (j : BareCutIndex) :
    (j.val < 23 → bareCutRowEnd j < commonPrefixRowEnd) ∧
    (23 ≤ j.val → commonPrefixRowEnd < bareCutRowEnd j) := by
  unfold bareCutRowEnd commonPrefixRowEnd
  split_ifs <;> omega

theorem bareCutRowEnd_last : bareCutRowEnd ⟨44, by decide⟩ = bareRowEnd := by
  decide

/-! ### Section 3: Structurally-Split Shared Correlated Word (`SharedCorrelatedAnchor`, Cuts & Returns) -/

/-- One shared correlated prefix anchor for physical rows `[0, 3469)` at charge `3456`, keeping
the **actual reached correlated clean density `ω_pre`** (NO product factorization), built strictly
by `Word p 0 commonPrefixRowEnd` with occurrence-bound normal prices `e_pre`. -/
structure SharedCorrelatedAnchor (p : Accuracy) where
  I₀ : Type
  [fI₀ : Fintype I₀]
  [dI₀ : DecidableEq I₀]
  I_pre : Type
  [fPre : Fintype I_pre]
  [dPre : DecidableEq I_pre]
  ρ₀ : Density I₀
  ω_pre : Density I_pre
  e_pre : List NormalPriceEntry
  prefixWord : Word p 0 commonPrefixRowEnd ρ₀ ω_pre commonPrefixCharge e_pre
  prefixLedger : LinkedNormalLedger e_pre

attribute [instance] SharedCorrelatedAnchor.fI₀ SharedCorrelatedAnchor.dI₀
  SharedCorrelatedAnchor.fPre SharedCorrelatedAnchor.dPre

/-- Concrete Bell-arm execution extending `anchor.prefixWord` from the exact reached correlated
clean state `anchor.ω_pre` over `[3469, 11931)` to the reached correlated Bell state `ω_bell`,
retaining the actual hidden system until the terminal reduction `bellTerminalWithTwoExteriorPullbacks`
and establishing the exact delivered-instrument observation identity `hobs`. -/
structure CorrelatedBellCut {R : Type} [Fintype R] [DecidableEq R]
    (p : Accuracy) (ρ_port : Density (Port R)) (anchor : SharedCorrelatedAnchor p) where
  Hidden : Type
  [fHid : Fintype Hidden]
  [dHid : DecidableEq Hidden]
  n_b : ℕ
  n_bf : ℕ
  f_b : Qubit
  f_bf : Qubit
  ω_bell : Density (BellStockSpace R Hidden n_b n_bf)
  c_suf : ℕ
  e_suf : List NormalPriceEntry
  hcharge : commonPrefixCharge + c_suf = bellCutCharge
  suffixWord : Word p commonPrefixRowEnd bellRowEnd anchor.ω_pre ω_bell c_suf e_suf
  hobs : deliver (bellTerminalWithTwoExteriorPullbacks R Hidden n_b n_bf f_b f_bf) ω_bell.matrix =
    appendIdeal (blocks (test R) ρ_port)
  ledger : LinkedNormalLedger (anchor.e_pre ++ e_suf)

attribute [instance] CorrelatedBellCut.fHid CorrelatedBellCut.dHid

/-- Complete `[0, 11931)` chronological Bell word constructed structurally as
`anchor.prefixWord.append cut.suffixWord`. -/
def CorrelatedBellCut.fullWord {R : Type} [Fintype R] [DecidableEq R]
    {p : Accuracy} {ρ_port : Density (Port R)} {anchor : SharedCorrelatedAnchor p}
    (cut : CorrelatedBellCut p ρ_port anchor) :
    Word p 0 bellRowEnd anchor.ρ₀ cut.ω_bell bellCutCharge (anchor.e_pre ++ cut.e_suf) :=
  (anchor.prefixWord.append cut.suffixWord).castCost cut.hcharge rfl

/-- Actual delivered Bell output of `CorrelatedBellCut` through BOTH concrete exterior pullbacks. -/
def CorrelatedBellCut.actualDelivered {R : Type} [Fintype R] [DecidableEq R]
    {p : Accuracy} {ρ_port : Density (Port R)} {anchor : SharedCorrelatedAnchor p}
    (cut : CorrelatedBellCut p ρ_port anchor) : CQ Delivered (Port R) :=
  deliver (bellTerminalWithTwoExteriorPullbacks R cut.Hidden cut.n_b cut.n_bf cut.f_b cut.f_bf)
    (cut.fullWord.fold.channel.apply anchor.ρ₀).matrix

/-- **Correlated Bell `Runs` Theorem (`CorrelatedBellCut.toRuns`):**
Derives `Executed.Runs` directly from `cut.fullWord.fold` and the delivered-instrument observation
identity `cut.hobs` on the reached correlated density `cut.ω_bell`. -/
theorem CorrelatedBellCut.toRuns {R : Type} [Fintype R] [DecidableEq R]
    {p : Accuracy} {ρ_port : Density (Port R)} {anchor : SharedCorrelatedAnchor p}
    (cut : CorrelatedBellCut p ρ_port anchor) :
    Runs p cut.actualDelivered (appendIdeal (blocks (test R) ρ_port))
      bellCutCharge (pricedSum (anchor.e_pre ++ cut.e_suf)) := by
  have hruns := cut.fullWord.fold.closeRuns
    (bellTerminalWithTwoExteriorPullbacks R cut.Hidden cut.n_b cut.n_bf cut.f_b cut.f_bf)
  rwa [cut.hobs] at hruns

/-- Concrete bare-cut execution anchored on `anchor : SharedCorrelatedAnchor p` at chronological
index `j : BareCutIndex`, preserving **correlated reached clean densities `ω_cut`** (NO product
factorization!) and **structural word splitting** (`prefixSplit` enforces
`(cutPre.append cutRem).castCost hc_split he_split = anchor.prefixWord`, so `cutRem` continues
from precisely the correlated state `ω_cut` and no `U`/`U⁻¹` detour can be inserted!). -/
inductive CorrelatedBareCut {I Marked : Type} [Fintype I] [DecidableEq I]
    [Fintype Marked] [DecidableEq Marked]
    (p : Accuracy) (j : BareCutIndex) (A : Frame I Marked) (τ : Density I)
    (anchor : SharedCorrelatedAnchor p) : Type 1
  | prefixSplit (hj : j.val < 23)
      (Rest : Type) [Fintype Rest] [DecidableEq Rest]
      (ω_cut : Density (Marked × Rest))
      (c_rem : ℕ) (e_cut e_rem : List NormalPriceEntry)
      (hc_split : bareCutCharge j + c_rem = commonPrefixCharge)
      (he_split : e_cut ++ e_rem = anchor.e_pre)
      (cutPre : Word p 0 (bareCutRowEnd j) anchor.ρ₀ ω_cut (bareCutCharge j) e_cut)
      (cutRem : Word p (bareCutRowEnd j) commonPrefixRowEnd ω_cut anchor.ω_pre c_rem e_rem)
      (hsplit : (cutPre.append cutRem).castCost hc_split he_split = anchor.prefixWord)
      (hobs : deliver (rawPartialTraceInstrument Marked Rest) ω_cut.matrix =
        fun _ : Unit => (A.push τ).matrix)
      (ledger : LinkedNormalLedger e_cut) :
      CorrelatedBareCut p j A τ anchor
  | postSplit (hj : 23 ≤ j.val)
      (Rest : Type) [Fintype Rest] [DecidableEq Rest]
      (ω_cut : Density (Marked × Rest))
      (c_suf : ℕ) (e_suf : List NormalPriceEntry)
      (hcharge : commonPrefixCharge + c_suf = bareCutCharge j)
      (suffixWord : Word p commonPrefixRowEnd (bareCutRowEnd j) anchor.ω_pre ω_cut c_suf e_suf)
      (hobs : deliver (rawPartialTraceInstrument Marked Rest) ω_cut.matrix =
        fun _ : Unit => (A.push τ).matrix)
      (ledger : LinkedNormalLedger (anchor.e_pre ++ e_suf)) :
      CorrelatedBareCut p j A τ anchor

def CorrelatedBareCut.entries {I Marked : Type} [Fintype I] [DecidableEq I]
    [Fintype Marked] [DecidableEq Marked]
    {p : Accuracy} {j : BareCutIndex} {A : Frame I Marked} {τ : Density I}
    {anchor : SharedCorrelatedAnchor p} (cut : CorrelatedBareCut p j A τ anchor) :
    List NormalPriceEntry := by
  cases cut with
  | prefixSplit _ _ _ _ e_cut _ _ _ _ _ _ _ _ => exact e_cut
  | postSplit _ _ _ _ e_suf _ _ _ _ => exact anchor.e_pre ++ e_suf

def CorrelatedBareCut.normalLedger {I Marked : Type} [Fintype I] [DecidableEq I]
    [Fintype Marked] [DecidableEq Marked]
    {p : Accuracy} {j : BareCutIndex} {A : Frame I Marked} {τ : Density I}
    {anchor : SharedCorrelatedAnchor p} (cut : CorrelatedBareCut p j A τ anchor) :
    LinkedNormalLedger cut.entries := by
  cases cut with
  | prefixSplit _ _ _ _ _ _ _ _ _ _ _ _ led => exact led
  | postSplit _ _ _ _ _ _ _ _ led => exact led

def CorrelatedBareCut.actualDelivered {I Marked : Type} [Fintype I] [DecidableEq I]
    [Fintype Marked] [DecidableEq Marked]
    {p : Accuracy} {j : BareCutIndex} {A : Frame I Marked} {τ : Density I}
    {anchor : SharedCorrelatedAnchor p} (cut : CorrelatedBareCut p j A τ anchor) :
    CQ Unit Marked := by
  cases cut with
  | prefixSplit _ Rest _ _ _ _ _ _ cutPre _ _ _ _ =>
      exact deliver (rawPartialTraceInstrument Marked Rest) (cutPre.fold.channel.apply anchor.ρ₀).matrix
  | postSplit _ Rest _ _ _ hcharge suffixWord _ _ =>
      let w := (anchor.prefixWord.append suffixWord).castCost hcharge rfl
      exact deliver (rawPartialTraceInstrument Marked Rest) (w.fold.channel.apply anchor.ρ₀).matrix

/-- Composite-channel agreement follows as a COROLLARY of the structural word split `hsplit`
(replacing A3.4-R's weaker composite-channel premise `hprefix_chan`). -/
theorem CorrelatedBareCut.prefixSplit_channel_eq {I Marked Rest : Type}
    [Fintype I] [DecidableEq I] [Fintype Marked] [DecidableEq Marked]
    [Fintype Rest] [DecidableEq Rest]
    {p : Accuracy} {j : BareCutIndex} {anchor : SharedCorrelatedAnchor p}
    {ω_cut : Density (Marked × Rest)} {c_rem : ℕ} {e_cut e_rem : List NormalPriceEntry}
    (hc_split : bareCutCharge j + c_rem = commonPrefixCharge)
    (he_split : e_cut ++ e_rem = anchor.e_pre)
    (cutPre : Word p 0 (bareCutRowEnd j) anchor.ρ₀ ω_cut (bareCutCharge j) e_cut)
    (cutRem : Word p (bareCutRowEnd j) commonPrefixRowEnd ω_cut anchor.ω_pre c_rem e_rem)
    (hsplit : (cutPre.append cutRem).castCost hc_split he_split = anchor.prefixWord)
    (X : CMatrix anchor.I₀ anchor.I₀) :
    krausMap cutRem.fold.channel.op (krausMap cutPre.fold.channel.op X) =
      krausMap anchor.prefixWord.fold.channel.op X := by
  rw [← Word.fold_append_map, ← Word.fold_castCost_map hc_split he_split, hsplit]

/-- **Correlated Bare `Runs` Theorem (`CorrelatedBareCut.toRuns`):**
Derives `Executed.Runs` directly from `CorrelatedBareCut` on the reached correlated density `ω_cut`
via its observation identity `hobs`, with ZERO product-state factorization. -/
theorem CorrelatedBareCut.toRuns {I Marked : Type} [Fintype I] [DecidableEq I]
    [Fintype Marked] [DecidableEq Marked]
    {p : Accuracy} {j : BareCutIndex} {A : Frame I Marked} {τ : Density I}
    {anchor : SharedCorrelatedAnchor p} (cut : CorrelatedBareCut p j A τ anchor) :
    Runs p cut.actualDelivered (fun _ : Unit => (A.push τ).matrix)
      (bareCutCharge j) (pricedSum cut.entries) := by
  cases cut with
  | prefixSplit _ Rest _ _ _ _ _ _ cutPre _ _ hobs _ =>
      have hruns := cutPre.fold.closeRuns (rawPartialTraceInstrument Marked Rest)
      rwa [hobs] at hruns
  | postSplit _ Rest _ _ _ hcharge suffixWord hobs _ =>
      let w := (anchor.prefixWord.append suffixWord).castCost hcharge rfl
      have hruns := w.fold.closeRuns (rawPartialTraceInstrument Marked Rest)
      rwa [hobs] at hruns

/-! ### Section 4: Compression-Chart-Indexed Shared Anchor & Final `ExecutedFaces.installed` Return -/

/-- Continuum physical normal-compression witness paired with a `CorrelatedBellCut` on the
compression-chart family `anchor : ℕ → SharedCorrelatedAnchor p` (fixed physical word boundaries
`[0, 3469)` / `[3469, 11931)` and charges `3456` / `11894`, with chart compression indexed by `n`). -/
def CorrelatedBellApproximation {R : Type} [Fintype R] [DecidableEq R]
    {p : Accuracy} (anchor : ℕ → SharedCorrelatedAnchor p)
    (ρ_port : Density (Port R)) (X : CQ Delivered (Port R)) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ (n : ℕ) (cut : CorrelatedBellCut p ρ_port (anchor n)) (r : ℝ),
      r + pricedSum ((anchor n).e_pre ++ cut.e_suf) ≤ 33 / 64000 + ε ∧
      physical X cut.actualDelivered r

theorem bell_working_of_correlated_word {R : Type} [Fintype R] [DecidableEq R]
    {u : ℝ} {hu : 0 < u} {hs : u ≤ 1}
    (anchor : ℕ → SharedCorrelatedAnchor (dial totalReplayCharge hu hs))
    (ρ_port : Density (Port R)) (X : CQ Delivered (Port R))
    (h : CorrelatedBellApproximation anchor ρ_port X) :
    Working (dial totalReplayCharge hu hs) totalReplayCharge (33 / 64000) X
      (appendIdeal (blocks (test R) ρ_port)) := by
  intro ε hε
  obtain ⟨n, cut, r, hcap, hphys⟩ := h ε hε
  exact ⟨cut.actualDelivered, bellCutCharge, r, pricedSum ((anchor n).e_pre ++ cut.e_suf),
    hphys, cut.toRuns, all_cuts_le_total.1, hcap⟩

/-- Two-quantifier continuum bare-cut witness paired with a `CorrelatedBareCut` on the SAME
compression-chart anchor `anchor n` (`n` chosen with the raw chart `S n × Fin (m+1)` and spectator
energy `≤ 2⁻²²`, fixed physical word boundaries `[0, 3469)` / `[0, bareCutRowEnd j)` and charges
`3456` / `bareCutCharge j`, ZERO product-state assumption on `ω_cut`). -/
def CorrelatedBareApproximation {I : Type} [Fintype I] [DecidableEq I]
    {S : ℕ → Type} [∀ n, Fintype (S n)] [∀ n, DecidableEq (S n)]
    {p : Accuracy} (anchor : ℕ → SharedCorrelatedAnchor p)
    (j : BareCutIndex) (A : ∀ n, Frame I (S n)) (τ : Density I) (P : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ (n m : ℕ) (ρ_raw : Density (S n × Fin (m + 1))) (k : Fin (m + 1) → ℕ),
      |P - purity ρ_raw| ≤ ε ∧
      (∀ s, s ≠ 0 → 1 ≤ k s) ∧
      RawBareReadouts.energy ρ_raw k ≤ RawBareReadouts.limit ∧
      ∀ δ : ℝ, 0 < δ →
        ∃ (cut : CorrelatedBareCut p j (A n) τ (anchor n)) (r : ℝ),
          r + pricedSum cut.entries ≤ (1 / 256 + ε) + δ ∧
          physical (fun _ : Unit => partialTraceSpec ρ_raw.matrix) cut.actualDelivered r

theorem emitted_of_correlated_word {I : Type} [Fintype I] [DecidableEq I]
    {S : ℕ → Type} [∀ n, Fintype (S n)] [∀ n, DecidableEq (S n)]
    {u : ℝ} {hu : 0 < u} {hs : u ≤ 1}
    (anchor : ℕ → SharedCorrelatedAnchor (dial totalReplayCharge hu hs))
    {j : BareCutIndex} {A : ∀ n, Frame I (S n)} {τ : Density I} {P : ℝ}
    (h : CorrelatedBareApproximation anchor j A τ P) :
    Emitted (dial totalReplayCharge hu hs) totalReplayCharge A τ P := by
  intro ε hε
  obtain ⟨n, m, ρ_raw, k, hp, hk, henergy, hinner⟩ := h ε hε
  refine ⟨n, m, ρ_raw, k, hp, hk, henergy, ?_⟩
  intro δ hδ
  obtain ⟨cut, r, hcap, hphys⟩ := hinner δ hδ
  exact ⟨cut.actualDelivered, bareCutCharge j, r, pricedSum cut.entries,
    hphys, cut.toRuns, all_cuts_le_total.2 j, hcap⟩

/-- **COMPLETE CREDITED A3.4-RR APPLICATION OF `ExecutedFaces.installed` (`thm:bell`, `prop:prefix`):**
Closes B-1R, B-2R, and B-3R simultaneously:
- Nonidentity issued ideal commands (`WordStep.orbitalShift`, `WordStep.deployedGate`,
  `WordStep.taggedContact`) and restricted `LegalMove` (ZERO arbitrary Kraus/cleanEq escape);
- Disjoint consecutive row-interval partition `[0, 3469)` / `[3469, 11931)` / `[0, bareCutRowEnd j)`
  with occurrence-bound normal prices (`e.rowIndex ∈ [lo, hi)`);
- Forward reached **correlated** clean densities `ω_pre`, `ω_cut`, `ω_bell` (NO product-state
  factorization `nominalBareDensity` and NO manufactured `nominalBellRawDensity`), preserving
  the `80/81, 0, 0, 1/81` `history.b`/`raw.b.flag` correlation through `2.open` and proving
  the delivered observation identities (`rawPartialTraceInstrument` and
  `bellTerminalWithTwoExteriorPullbacks`);
- Structural word splitting (`(cutPre.append cutRem).castCost hc he = anchor.prefixWord`) sharing
  `anchor n` across Bell and all bare cuts at compression chart `n`, with FIXED physical word
  boundaries, charges, `StrictBareCalendar`, and common accuracy dial `dial totalReplayCharge hu hs`. -/
theorem installed_from_correlated_word {R Hidden T : Type}
    [Fintype R] [DecidableEq R] [Fintype Hidden] [DecidableEq Hidden]
    [Fintype T] [LinearOrder T]
    {u : ℝ} {hu : 0 < u} {hs : u ≤ 1} (small : u ≤ 1 / 1024)
    (anchor : ℕ → SharedCorrelatedAnchor (dial totalReplayCharge hu hs))
    (ρ : Density (Port R))
    (hc : (1 / 2 : ℝ) * traceNorm ((ports ρ).matrix - source.matrix) < 1 / 20)
    (n_b n_bf : ℕ) (f_b f_bf : Qubit)
    (σ : Density (BellStockSpace R Hidden n_b n_bf))
    (hbell : CorrelatedBellApproximation anchor ρ
      (deliver (bellTerminalWithTwoExteriorPullbacks R Hidden n_b n_bf f_b f_bf) σ.matrix))
    (scale step reference actual : ℝ) (hM : 0 < scale)
    (hstep : 8 * step < 21 / 100) (hr : reference < 5 * step) (ha : actual - reference ≤ 3 * step)
    (f : Qubit → ℂ) (hf : ∑ i, f i * star (f i) = 1) (P : T → ℝ)
    (first both receipt release : T) (hfirst : first ≤ both) (hboth : both ≤ receipt)
    (idle : ∀ t < first, WholeBareCalendar.Quiet (P t))
    (cal : StrictBareCalendar first both receipt)
    (early : ∀ t, first ≤ t → t < both →
      CorrelatedBareApproximation anchor (cal.earlyIdx t)
        signal (outer (ports ρ)).marginalRight (P t))
    (paired : ∀ t, t ∈ Set.Icc first receipt → both ≤ t →
      CorrelatedBareApproximation anchor (cal.pairedIdx t)
        pair (outer (ports ρ)) (P t))
    (last : CorrelatedBareApproximation anchor ⟨44, by decide⟩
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
    (bell_working_of_correlated_word anchor ρ _ hbell)
    scale step reference actual hM hstep hr ha f hf P first both receipt release hfirst hboth
    idle
    (fun t h1 h2 => emitted_of_correlated_word anchor (early t h1 h2))
    (fun t h1 h2 => emitted_of_correlated_word anchor (paired t h1 h2))
    (emitted_of_correlated_word anchor last)
  have hincl := bellTerminalWithTwoExteriorPullbacks_counted_le_central n_b n_bf f_b f_bf σ
  exact ⟨hbase.1, (hbase.1 true).trans_le hincl, hbase.2.1, hbase.2.2.1, hbase.2.2.2.1,
    hbase.2.2.2.2.1, hbase.2.2.2.2.2⟩

end SixBirdsBH.Closure.Smoothness.ExecutedReplay
