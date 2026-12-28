import SixBirdsBH.Closure.Smoothness.ExecutedReplayCuts

/-!
# Constructed `Runs`, `Working`, `Emitted`, and Full `ExecutedFaces.installed` Return (A3.4 Module 4)

Closes the finite-to-continuum construction boundary of `thm:bell` and `prop:prefix`
(`ExecutedFaces.lean:28-96`) without retaining any free `Program`, `Runs`, `Working`,
`Emitted`, `Passage`, or `record` argument:

1. `runs_of_bell_replay` and `runs_of_bare_replay`: explicitly construct existential
   `Executed.Runs` witnesses from typed `ReplayChain` derivations closed with the
   512→128 `bellTerminalInstrument` and decoder-free `rawPartialTraceInstrument`.
2. `working_of_replay` and `bell_working_of_replay`: construct `Executed.Working` at
   the common total charge `N = totalReplayCharge = 163448` (Bell cut `11,894`, cap
   `33/64000`), separating the finite `ReplayChain` construction cleanly from the
   named continuum normal-state compression input.
3. `emitted_of_replay`: constructs `Executed.Emitted` while preserving BOTH tolerance
   quantifiers (outer raw-chart purity/spectator-energy tolerance `ε` on the unfactored
   joint state `ρ_raw : Density (S n × Fin (m + 1))` with `energy ρ_raw k ≤ 2⁻²²`, and
   inner `Working` tolerance `δ` on that fixed output).
4. `installed_from_executed_replay` and `installed_from_executed_replay_with_central_inclusion`:
   apply `ExecutedFaces.installed` at the exact common dial `dial 163448 hu hs` and
   carry the `147559/207360` lower bound through `JointFlagTerminal.inclusion` to the
   actual validated central Bell event.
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
open SixBirdsBH.Closure.Smoothness.RawBareReadouts
open SixBirdsBH.Closure.Smoothness.WholeBareCalendar
open SixBirdsBH.Closure.Smoothness.InstalledReadouts
open SixBirdsBH.Closure.Smoothness.InstalledBellAndPrefix
open SixBirdsBH.Closure.Smoothness.FourDReadouts
open SixBirdsBH.Closure.Smoothness.OrderedBareHistory
open SixBirdsBH.Closure.Smoothness.MatchedPortReadouts
open SixBirdsBH.Replica.Scrambling
open SixBirdsBH.Access.TerminalField

set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1700000

/-! ### Section 1: Explicit `Runs` Construction from Typed `ReplayChain` + Terminals -/

/-- Explicit `Executed.Runs` construction for the Bell cut using the grouped 512→128
`bellTerminalInstrument` and `bellTerminal_ideal_eq_appendIdeal`. -/
theorem runs_of_bell_replay {p : Accuracy} {I₀ R Hidden : Type}
    [Fintype I₀] [DecidableEq I₀] [Fintype R] [DecidableEq R]
    [Fintype Hidden] [DecidableEq Hidden]
    (ρ_port : Density (Port R)) (ρ₀ : Density I₀)
    (τ : Density (Port R × FullRecord × Hidden))
    {c : ℕ} {d : ℝ} (ch : ReplayChain p ρ₀ τ c d)
    (hsupport : ∀ (x : FullRecord),
      x.1 ≠ x.2.1.2 ∨ x.2.2 ≠ decide (x.2.1 ∈ completedRecords) →
      deliver (bellRawInstrument R Hidden) τ.matrix x = 0)
    (hblock : ∀ (c₀ : Fine),
      deliver (bellRawInstrument R Hidden) τ.matrix (c₀.2, c₀, decide (c₀ ∈ completedRecords)) =
        blocks (test R) ρ_port c₀) :
    Runs p (deliver (bellTerminalInstrument R Hidden) ((ch.toBlock.channel).apply ρ₀).matrix)
      (appendIdeal (blocks (test R) ρ_port)) c d := by
  have hruns := ch.toRuns (bellTerminalInstrument R Hidden)
  rwa [bellTerminal_ideal_eq_appendIdeal ρ_port τ hsupport hblock] at hruns

/-- Explicit `Executed.Runs` construction for any bare cut using the decoder-free
`rawPartialTraceInstrument`, returning `fun _ : Unit => partialTraceSpec ...` identically. -/
theorem runs_of_bare_replay {p : Accuracy} {I₀ Marked Rest : Type}
    [Fintype I₀] [DecidableEq I₀] [Fintype Marked] [DecidableEq Marked]
    [Fintype Rest] [DecidableEq Rest]
    (ρ₀ : Density I₀) (τ_bare : Density (Marked × Rest))
    {c : ℕ} {d : ℝ} (ch : ReplayChain p ρ₀ τ_bare c d)
    {Y_mat : CMatrix Marked Marked}
    (hideal : partialTraceSpec τ_bare.matrix = Y_mat) :
    Runs p (fun _ : Unit => partialTraceSpec ((ch.toBlock.channel).apply ρ₀).matrix)
      (fun _ : Unit => Y_mat) c d := by
  have hruns := ch.toRuns (rawPartialTraceInstrument Marked Rest)
  rw [rawPartialTraceInstrument_deliver, rawPartialTraceInstrument_deliver, hideal] at hruns
  exact hruns

/-- Helper: if `τ_active : Density Marked` is paired with any normalized spectator `σ_spec : Density Rest`,
then `partialTraceSpec (τ_active.tensor σ_spec).matrix = τ_active.matrix`. -/
theorem partialTraceSpec_tensor {Marked Rest : Type} [Fintype Marked] [DecidableEq Marked]
    [Fintype Rest] [DecidableEq Rest]
    (τ_active : Density Marked) (σ_spec : Density Rest) :
    partialTraceSpec (τ_active.tensor σ_spec).matrix = τ_active.matrix := by
  ext a₁ a₂
  simp only [partialTraceSpec, Matrix.of_apply, Density.tensor, Matrix.kroneckerMap_apply,
    ← Finset.mul_sum]
  have htr : ∑ s : Rest, σ_spec.matrix s s = 1 := σ_spec.trace_one
  rw [htr, mul_one]

/-! ### Section 2: Named Continuum Compression Input & Constructed `Working` -/

/-- Named continuum-to-finite replay approximation at fixed settings `p` and cap `cap`.
Contains ZERO `Program`, `Runs`, `Working`, `Emitted`, `Passage`, or `record` fields:
every finite `Runs` witness is constructed inside `working_of_replay` from the typed
`ReplayChain` and complete terminal instrument `M`. -/
def ContinuumReplayApproximation (p : Accuracy) (N : ℕ) (cap : ℝ)
    {C O : Type} [Fintype C] [Fintype O] [DecidableEq O] (X Y : CQ C O) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ (I₀ J K : Type) (_ : Fintype I₀) (_ : DecidableEq I₀)
      (_ : Fintype J) (_ : DecidableEq J) (_ : Fintype K)
      (ρ₀ : Density I₀) (τ : Density J) (M : Instrument J O C K)
      (n : ℕ) (r s : ℝ) (ch : ReplayChain p ρ₀ τ n s),
      deliver M τ.matrix = Y ∧
      n ≤ N ∧
      r + s ≤ cap + ε ∧
      physical X (deliver M ((ch.toBlock.channel).apply ρ₀).matrix) r

/-- Construct `Executed.Working` directly from a typed `ReplayChain` approximation
(ZERO free `Program` or `Runs` hypothesis). -/
theorem working_of_replay {p : Accuracy} {N : ℕ} {cap : ℝ}
    {C O : Type} [Fintype C] [Fintype O] [DecidableEq O] {X Y : CQ C O}
    (h : ContinuumReplayApproximation p N cap X Y) :
    Working p N cap X Y := by
  intro ε hε
  obtain ⟨I₀, J, K, fI, dI, fJ, dJ, fK, ρ₀, τ, M, n, r, s, ch, hY, hn, hcap, hphys⟩ := h ε hε
  letI := fI
  letI := dI
  letI := fJ
  letI := dJ
  letI := fK
  refine ⟨deliver M ((ch.toBlock.channel).apply ρ₀).matrix, n, r, s, hphys, ?_, hn, hcap⟩
  have hruns := ch.toRuns M
  rwa [hY] at hruns

/-- Specialized Bell-arm continuum approximation at the exact common dial `N = totalReplayCharge = 163448`,
Bell cut charge `bellCutCharge = 11894`, cap `33/64000`, and grouped 512→128 `bellTerminalInstrument`. -/
def BellReplayApproximation {R : Type} [Fintype R] [DecidableEq R]
    (p : Accuracy) (ρ_port : Density (Port R)) (X : CQ Delivered (Port R)) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ (I₀ Hidden : Type) (_ : Fintype I₀) (_ : DecidableEq I₀)
      (_ : Fintype Hidden) (_ : DecidableEq Hidden)
      (ρ₀ : Density I₀) (τ : Density (Port R × FullRecord × Hidden))
      (r s : ℝ) (ch : ReplayChain p ρ₀ τ bellCutCharge s),
      (∀ x : FullRecord,
        x.1 ≠ x.2.1.2 ∨ x.2.2 ≠ decide (x.2.1 ∈ completedRecords) →
        deliver (bellRawInstrument R Hidden) τ.matrix x = 0) ∧
      (∀ c₀ : Fine,
        deliver (bellRawInstrument R Hidden) τ.matrix (c₀.2, c₀, decide (c₀ ∈ completedRecords)) =
          blocks (test R) ρ_port c₀) ∧
      r + s ≤ 33 / 64000 + ε ∧
      physical X
        (deliver (bellTerminalInstrument R Hidden) ((ch.toBlock.channel).apply ρ₀).matrix) r

/-- Construct the Bell `Executed.Working` witness at `N = totalReplayCharge = 163448` and cap
`33/64000` directly from `BellReplayApproximation` (using `bellCutCharge = 11894 ≤ 163448`,
512→128 `bellTerminalInstrument`, and `runs_of_bell_replay`). -/
theorem bell_working_of_replay {R : Type} [Fintype R] [DecidableEq R]
    {u : ℝ} {hu : 0 < u} {hs : u ≤ 1}
    (ρ_port : Density (Port R)) (X : CQ Delivered (Port R))
    (h : BellReplayApproximation (dial totalReplayCharge hu hs) ρ_port X) :
    Working (dial totalReplayCharge hu hs) totalReplayCharge (33 / 64000) X
      (appendIdeal (blocks (test R) ρ_port)) := by
  intro ε hε
  obtain ⟨I₀, Hidden, fI, dI, fH, dH, ρ₀, τ, r, s, ch, hsup, hblk, hcap, hphys⟩ := h ε hε
  letI := fI
  letI := dI
  letI := fH
  letI := dH
  refine ⟨deliver (bellTerminalInstrument R Hidden) ((ch.toBlock.channel).apply ρ₀).matrix,
    bellCutCharge, r, s, hphys,
    runs_of_bell_replay ρ_port ρ₀ τ ch hsup hblk,
    all_cuts_le_total.1, hcap⟩

/-! ### Section 3: Two-Quantifier Preserving `Emitted` Construction on Joint Raw Charts -/

/-- Named continuum-to-finite bare-cut replay source preserving BOTH tolerance quantifiers:
- Outer quantifier `ε > 0`: fixes an unfactored joint raw state `ρ_raw : Density (S n × Fin (m + 1))`
  and occupation indexing `k : Fin (m + 1) → ℕ` with `|P - purity ρ_raw| ≤ ε`, `∀ s ≠ 0, 1 ≤ k s`,
  and `RawBareReadouts.energy ρ_raw k ≤ RawBareReadouts.limit` (`2⁻²²`).
- Inner quantifier `δ > 0` (on THAT fixed `ρ_raw`): supplies a typed `ReplayChain` at cut charge
  `bareCutCharge j ≤ totalReplayCharge` closing at the decoder-free `rawPartialTraceInstrument`,
  together with the continuum normal compression at `r + s ≤ (1/256 + ε) + δ`. -/
def EmittedReplaySource {I : Type} [Fintype I] [DecidableEq I]
    {S : ℕ → Type} [∀ n, Fintype (S n)] [∀ n, DecidableEq (S n)]
    (p : Accuracy) (j : BareCutIndex) (A : ∀ n, Frame I (S n)) (τ : Density I) (P : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ (n m : ℕ) (ρ_raw : Density (S n × Fin (m + 1))) (k : Fin (m + 1) → ℕ),
      |P - purity ρ_raw| ≤ ε ∧
      (∀ s, s ≠ 0 → 1 ≤ k s) ∧
      RawBareReadouts.energy ρ_raw k ≤ RawBareReadouts.limit ∧
      ∀ δ : ℝ, 0 < δ →
        ∃ (I₀ Rest : Type) (_ : Fintype I₀) (_ : DecidableEq I₀)
          (_ : Fintype Rest) (_ : DecidableEq Rest)
          (ρ₀ : Density I₀) (τ_bare : Density (S n × Rest)) (r s : ℝ)
          (ch : ReplayChain p ρ₀ τ_bare (bareCutCharge j) s),
          partialTraceSpec τ_bare.matrix = ((A n).push τ).matrix ∧
          r + s ≤ (1 / 256 + ε) + δ ∧
          physical (fun _ : Unit => partialTraceSpec ρ_raw.matrix)
            (fun _ : Unit => partialTraceSpec ((ch.toBlock.channel).apply ρ₀).matrix) r

/-- Construct `Executed.Emitted` at the exact common dial `N = totalReplayCharge = 163448`
directly from `EmittedReplaySource`, preserving both tolerance quantifiers and the joint
spectator energy bound `energy ρ_raw k ≤ 2⁻²²` (with non-vacuum leakage certified by
`RawBareReadouts.leakage`). -/
theorem emitted_of_replay {I : Type} [Fintype I] [DecidableEq I]
    {S : ℕ → Type} [∀ n, Fintype (S n)] [∀ n, DecidableEq (S n)]
    {u : ℝ} {hu : 0 < u} {hs : u ≤ 1}
    {j : BareCutIndex} {A : ∀ n, Frame I (S n)} {τ : Density I} {P : ℝ}
    (h : EmittedReplaySource (dial totalReplayCharge hu hs) j A τ P) :
    Emitted (dial totalReplayCharge hu hs) totalReplayCharge A τ P := by
  intro ε hε
  obtain ⟨n, m, ρ_raw, k, hp, hk, henergy, hinner⟩ := h ε hε
  refine ⟨n, m, ρ_raw, k, hp, hk, henergy, ?_⟩
  intro δ hδ
  obtain ⟨I₀, Rest, fI, dI, fR, dR, ρ₀, τ_bare, r, s, ch, hideal, hcap, hphys⟩ := hinner δ hδ
  letI := fI
  letI := dI
  letI := fR
  letI := dR
  refine ⟨fun _ : Unit => partialTraceSpec ((ch.toBlock.channel).apply ρ₀).matrix,
    bareCutCharge j, r, s, hphys,
    runs_of_bare_replay ρ₀ τ_bare ch hideal,
    all_cuts_le_total.2 j, hcap⟩

/-- Spectator non-vacuum leakage on any joint raw state satisfying the `Emitted` energy cap
is explicitly bounded by `RawBareReadouts.limit = 2⁻²²` (without factoring `ρ_raw`). -/
theorem emitted_joint_spectator_leakage {I : Type} [Fintype I] [DecidableEq I] {m : ℕ}
    (ρ_raw : Density (I × Fin (m + 1))) (k : Fin (m + 1) → ℕ)
    (hk : ∀ s, s ≠ 0 → 1 ≤ k s)
    (henergy : RawBareReadouts.energy ρ_raw k ≤ RawBareReadouts.limit) :
    1 - (∑ i, (ρ_raw.matrix (i, 0) (i, 0)).re) ≤ RawBareReadouts.limit :=
  (RawBareReadouts.leakage ρ_raw k hk).trans henergy

/-! ### Section 4: Full `ExecutedFaces.installed` Application & Grouped-Event Central Inclusion -/

/-- **Complete Credited A3.4 Application of `ExecutedFaces.installed` (`thm:bell`, `prop:prefix`):**
Constructs Bell `Working` (`bellCutCharge = 11894`, 512→128 `bellTerminalInstrument`) and every
required early, paired, receipt, and final `Emitted` witness (`bareCutCharge j`, decoder-free
`rawPartialTraceInstrument`) at the SINGLE common total charge `N = totalReplayCharge = 163448`
(`dial 163448 hu hs`, `1/[6(163448+1)]` share multiplying `u`), with ZERO free `Working`,
`Emitted`, `Program`, `Runs`, `Passage`, or `record` premises. -/
theorem installed_from_executed_replay {R G K T : Type}
    [Fintype R] [DecidableEq R] [Fintype G] [DecidableEq G] [Fintype K]
    [Fintype T] [LinearOrder T]
    {u : ℝ} {hu : 0 < u} {hs : u ≤ 1} (small : u ≤ 1 / 1024)
    (ρ : Density (Port R))
    (hc : (1 / 2 : ℝ) * traceNorm ((ports ρ).matrix - source.matrix) < 1 / 20)
    (σ : Density G) (M : Instrument G (Port R) Delivered K)
    (hbell : BellReplayApproximation (dial totalReplayCharge hu hs) ρ (deliver M σ.matrix))
    (scale step reference actual : ℝ) (hM : 0 < scale)
    (hstep : 8 * step < 21 / 100) (hr : reference < 5 * step) (ha : actual - reference ≤ 3 * step)
    (f : Qubit → ℂ) (hf : ∑ i, f i * star (f i) = 1) (P : T → ℝ)
    (first both receipt release : T) (hfirst : first ≤ both) (hboth : both ≤ receipt)
    (idle : ∀ t < first, WholeBareCalendar.Quiet (P t))
    (earlyIdx : T → BareCutIndex)
    (_hearlyKind : ∀ t, first ≤ t → t < both → bareCutKind (earlyIdx t) = .earlyB)
    (early : ∀ t, first ≤ t → t < both →
      EmittedReplaySource (dial totalReplayCharge hu hs) (earlyIdx t)
        signal (outer (ports ρ)).marginalRight (P t))
    (pairedIdx : T → BareCutIndex)
    (_hpairedKind : ∀ t, t ∈ Set.Icc first receipt → both ≤ t → t < receipt →
      bareCutKind (pairedIdx t) = .pairedBFlag)
    (_hreceiptIdx : pairedIdx receipt = ⟨33, by decide⟩)
    (paired : ∀ t, t ∈ Set.Icc first receipt → both ≤ t →
      EmittedReplaySource (dial totalReplayCharge hu hs) (pairedIdx t)
        pair (outer (ports ρ)) (P t))
    (last : EmittedReplaySource (dial totalReplayCharge hu hs) ⟨44, by decide⟩
      diary (joint (outer (ports ρ)) (Density.pure f hf)).marginalRight (P release)) :
    (∀ b, 147559 / 207360 < mass (AppendedHandler.yes b) (deliver M σ.matrix)) ∧
    scale * actual < 21 / 100 * scale ∧
    (∀ t ≤ receipt, k11EarlyPurityFloor < P t ∧ floorBits (P t) = 0) ∧
    (0 < P release ∧ P release < k11LatePurityCeil ∧ 1 ≤ floorBits (P release)) ∧
    receipt < release ∧
    ∃ t, receipt < t ∧ (∀ s, floorBits (P s) ≤ floorBits (P t)) ∧
      ∀ s < t, floorBits (P s) < floorBits (P t) := by
  exact Executed.installed (N := totalReplayCharge) (hu := hu) (hs := hs) small ρ hc σ M
    (bell_working_of_replay ρ (deliver M σ.matrix) hbell)
    scale step reference actual hM hstep hr ha f hf P first both receipt release hfirst hboth
    idle
    (fun t h1 h2 => emitted_of_replay (early t h1 h2))
    (fun t h1 h2 => emitted_of_replay (paired t h1 h2))
    (emitted_of_replay last)

/-- **Grouped-Event Return (`bellTerminalInstrument` + `JointFlagTerminal.inclusion`):**
Specializes `installed_from_executed_replay` directly to the actual 512→128 grouped Bell
terminal `bellTerminalInstrument R Hidden`, returning ALL SIX conclusions of
`ExecutedFaces.installed` PLUS the strict lower bound `147559/207360` carried onto the actual
validated central Bell YES event `mass (yes true) (deliver (group Prod.snd (bellRawInstrument R Hidden)) σ.matrix)`. -/
theorem installed_from_executed_replay_with_central_inclusion {R Hidden T : Type}
    [Fintype R] [DecidableEq R] [Fintype Hidden] [DecidableEq Hidden]
    [Fintype T] [LinearOrder T]
    {u : ℝ} {hu : 0 < u} {hs : u ≤ 1} (small : u ≤ 1 / 1024)
    (ρ : Density (Port R))
    (hc : (1 / 2 : ℝ) * traceNorm ((ports ρ).matrix - source.matrix) < 1 / 20)
    (σ : Density (Port R × FullRecord × Hidden))
    (hbell : BellReplayApproximation (dial totalReplayCharge hu hs) ρ
      (deliver (bellTerminalInstrument R Hidden) σ.matrix))
    (scale step reference actual : ℝ) (hM : 0 < scale)
    (hstep : 8 * step < 21 / 100) (hr : reference < 5 * step) (ha : actual - reference ≤ 3 * step)
    (f : Qubit → ℂ) (hf : ∑ i, f i * star (f i) = 1) (P : T → ℝ)
    (first both receipt release : T) (hfirst : first ≤ both) (hboth : both ≤ receipt)
    (idle : ∀ t < first, WholeBareCalendar.Quiet (P t))
    (earlyIdx : T → BareCutIndex)
    (hearlyKind : ∀ t, first ≤ t → t < both → bareCutKind (earlyIdx t) = .earlyB)
    (early : ∀ t, first ≤ t → t < both →
      EmittedReplaySource (dial totalReplayCharge hu hs) (earlyIdx t)
        signal (outer (ports ρ)).marginalRight (P t))
    (pairedIdx : T → BareCutIndex)
    (hpairedKind : ∀ t, t ∈ Set.Icc first receipt → both ≤ t → t < receipt →
      bareCutKind (pairedIdx t) = .pairedBFlag)
    (hreceiptIdx : pairedIdx receipt = ⟨33, by decide⟩)
    (paired : ∀ t, t ∈ Set.Icc first receipt → both ≤ t →
      EmittedReplaySource (dial totalReplayCharge hu hs) (pairedIdx t)
        pair (outer (ports ρ)) (P t))
    (last : EmittedReplaySource (dial totalReplayCharge hu hs) ⟨44, by decide⟩
      diary (joint (outer (ports ρ)) (Density.pure f hf)).marginalRight (P release)) :
    (∀ b, 147559 / 207360 <
        mass (AppendedHandler.yes b) (deliver (bellTerminalInstrument R Hidden) σ.matrix)) ∧
    147559 / 207360 <
      mass (AppendedHandler.yes true)
        (deliver (Executed.group Prod.snd (bellRawInstrument R Hidden)) σ.matrix) ∧
    scale * actual < 21 / 100 * scale ∧
    (∀ t ≤ receipt, k11EarlyPurityFloor < P t ∧ floorBits (P t) = 0) ∧
    (0 < P release ∧ P release < k11LatePurityCeil ∧ 1 ≤ floorBits (P release)) ∧
    receipt < release ∧
    ∃ t, receipt < t ∧ (∀ s, floorBits (P s) ≤ floorBits (P t)) ∧
      ∀ s < t, floorBits (P s) < floorBits (P t) := by
  have hbase := installed_from_executed_replay (hu := hu) (hs := hs) small ρ hc σ
    (bellTerminalInstrument R Hidden) hbell scale step reference actual hM hstep hr ha f hf P
    first both receipt release hfirst hboth idle earlyIdx hearlyKind early pairedIdx hpairedKind
    hreceiptIdx paired last
  have hincl := bellTerminal_counted_le_central σ
  exact ⟨hbase.1, (hbase.1 true).trans_le hincl, hbase.2.1, hbase.2.2.1, hbase.2.2.2.1,
    hbase.2.2.2.2.1, hbase.2.2.2.2.2⟩

end SixBirdsBH.Closure.Smoothness.ExecutedReplay
