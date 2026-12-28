import SixBirdsBH.AllSixFinite.Obstructions
import SixBirdsBH.AllSixFinite.Minimality
import SixBirdsBH.AllSixFinite.Schedule
import SixBirdsBH.AllSixFinite.RecoveryAndDepth
import SixBirdsBH.AllSixFinite.CoreClosure
import SixBirdsBH.AllSixFinite.LateAccessC5
import SixBirdsBH.AllSixFinite.SectorsT1T2T3
import SixBirdsBH.AllSixFinite.SectorsT7T8T9

/-!
# Unified All-Six Finite Unification Theorem (Positive 5-Wire Instance + All-`n` Obstructions)

This module assembles the standalone `SixBirdsBH.AllSixFinite` development into one
machine-checked positive+negative theorem pair without modifying any signed-off repository file:

1. `all_six_obstructions_and_minimality`: proves that the conjunction of exact conditioned
   physical classical tropicality (including full-support `Exact.Law.Gamma` floor-grid saturation)
   with a nontrivial (`>= 2`-sector) locally readable T1 shared center on the same physical cut is
   impossible at every wire count `n` (whereas Dictionary H1 permits a single sector and literal
   H4 specifies a stochastic adapter that already failed on the primary spectral lens), alongside
   five exact clause-level unitary/fixed-`n` obstructions (T2.2 storage contraction, T3 closed
   unitary reset, T7 literal `9/25` non-dyadic synthesis, T8 tropical double-peak valley, T9
   fixed-`n` vanishing localization), the exact C5 generic `Translation.Access.Record` clock-0
   `idle` boundary, and two independent `n >= 5` minimality theorems for the specified positive
   block.

2. `all_six_five_wire_unified_closure`: exhibits the single minimal 5-wire `(n=5, m=1, k=2, z=2)`
   9-gate legal schedule `allSixSchedule` / `sourceSchedule` simultaneously carrying:
   - exact classical and quantum conditioned closure (`Exact.conditional_closure`,
     `core_translation`, `ResourceReturn`, Hawking mismatch sets, first saturation clocks, and the
     source-independence point-prior test);
   - early physical Bell overlap `= 1` at clock `1`;
   - exact recovery budgets `(1,1,1,0,0,0)`, exterior split-pair counts `(16,16,16,0,0,0)`,
     Ref–hole–formation decoupling `2 -> 0`, all-cap depth-0 exclusion, and depth-1 `H_D` recovery;
   - T5 physical traceless diary tangent residual (`4I -> 0`), supported Petz return, and
     matrix-unit co-growth;
   - late clock `3 -> 4` AMPS/C5 non-joint access: exact joint raw & target-first Born tables
     across all 8 raw `G0` strings and all 15 preparations, F37 complementarity on the matched
     `c5Admitted` whole-record class (`c5_matched_G0_F37`, with `c5_g0_compiled_law` and
     `c5_earlier_binary_calibration` proved as companion theorems; an end-to-end equality for the
     composed target-first native instrument on the 5-wire source is not claimed here), quantum
     `SharedBCompatibility`, attained `5/8` `FlaggedPortOptimum`, and contextual Čech `H^1`
     pairing `1` on the selected YES arm (including all three edge-port masses `AB`, `BR`, `AR`);
   - source-linked finite readouts on the same 5-wire carrier for scalar-center Dictionary T1
     (clock-1 maximally mixed radiation, terminal inverse & injectivity, 3-bit hidden fiber),
     T2.1 finite Gibbs thermodynamics with terminal energy transport, T3 fixed-cut reversible
     noncommuting `LA` interventions at clock 1 linked via formation-label action to the separate
     fair-coin/phase stationary scan (`P_3 = 1`, zero entropy production), T7 stabilizer
     non-isometric interior map `V_X = [I_2 X]` (minimax radius `1/2` on the collision fiber,
     error `1` at endpoint guesses, `0` singleton control), T8 diary later-marker with proved
     2-state storage bound + comparative `SPT6` `threeSlice` table (operational sweep coupling
     remains open), and T9 clock-4 pair support expiry + clock-1 `K = 4` anti-localization
     (`eta = 1/4`, `Cap = 1/2 < 1`, with actual frame-column readout identification).

3. `all_six_finite_unification_master`: single joint conjunction of both halves.

See `docs/research/ALL_SIX_FINITE_UNIFICATION_HUB.md` for full design rationale, honest optional-gate
boundaries (`Stage2.lean` shell/BMS/curvature gates are unmatched by this finite build, and the
C5 clock-0 `idle` boundary leaves generic `Translation.Access.diagnosticDefect` open), and
independent review records.
-/

namespace SixBirdsBH.AllSixFinite

open scoped ComplexOrder

/-- Negative, boundary, and minimality half of the finite unification theorem:
proves the all-`n` T1–Page impossibility (including full-support `Exact.Law.Gamma`),
all five clause-level unitary/fixed-`n` obstructions, the C5 generic `idle` clock-0 boundary,
and both independent `n >= 5` minimality lower bounds for the specified positive block. -/
structure AllSixObstructionAndMinimality : Prop where
  t1_page_no_shared_center :
    ∀ {P X : Type} [Fintype P] [DecidableEq P] {n : ℕ} {order : P ≃ Fin n}
      (S : SixBirdsBH.Evaporation.LegalSchedule order)
      (ρ : X → SixBirdsQGGR.Density (SixBirdsBH.Evaporation.Basis P × SixBirdsBH.Evaporation.Basis Empty))
      (t : SixBirdsBH.Evaporation.EvaporationClock n) (x y : X),
      SixBirdsBH.Evaporation.HasPureKet (ρ x) →
      SixBirdsBH.Evaporation.HasPureKet (ρ y) →
      S.entropy (ρ x) t.val = ((min t.val (n - t.val) : ℕ) : ℝ) →
      S.entropy (ρ y) t.val = ((min t.val (n - t.val) : ℕ) : ℝ) →
      ∀ (R : SixBirdsQGGR.CMatrix
            (SixBirdsBH.Evaporation.Basis (SixBirdsBH.Evaporation.Radiation order t.val))
            (SixBirdsBH.Evaporation.Basis (SixBirdsBH.Evaporation.Radiation order t.val)))
        (B : SixBirdsQGGR.CMatrix
            (SixBirdsBH.Evaporation.Basis (SixBirdsBH.Evaporation.Hole order t.val))
            (SixBirdsBH.Evaporation.Basis (SixBirdsBH.Evaporation.Hole order t.val))),
        ¬((R * (classicalPhysicalCut S ρ t x).marginalRight.matrix).trace.re = 1 ∧
          (R * (classicalPhysicalCut S ρ t y).marginalRight.matrix).trace.re = 0 ∧
          (B * (SixBirdsQGGR.Density.reindex
            (Equiv.prodComm
              (SixBirdsBH.Evaporation.Basis (SixBirdsBH.Evaporation.Radiation order t.val))
              (SixBirdsBH.Evaporation.Basis (SixBirdsBH.Evaporation.Hole order t.val)))
            (classicalPhysicalCut S ρ t x)).marginalRight.matrix).trace.re = 1 ∧
          (B * (SixBirdsQGGR.Density.reindex
            (Equiv.prodComm
              (SixBirdsBH.Evaporation.Basis (SixBirdsBH.Evaporation.Radiation order t.val))
              (SixBirdsBH.Evaporation.Basis (SixBirdsBH.Evaporation.Hole order t.val)))
            (classicalPhysicalCut S ρ t y)).marginalRight.matrix).trace.re = 0)
  t1_full_support_gamma_excludes_shared_native :
    ∀ {P X : Type} [Fintype P] [DecidableEq P] [Fintype X] [DecidableEq X]
      {n : ℕ} {order : P ≃ Fin n}
      (S : SixBirdsBH.Evaporation.LegalSchedule order)
      (ρ : X → SixBirdsQGGR.Density (SixBirdsBH.Evaporation.Basis P × SixBirdsBH.Evaporation.Basis Empty))
      {K : Type} [Fintype K] [DecidableEq K]
      {I E : K → Type} [(k : K) → Fintype (I k)] [(k : K) → DecidableEq (I k)]
      [(k : K) → Fintype (E k)] [(k : K) → DecidableEq (E k)]
      (μ : SixBirdsBH.FiniteLaw (SixBirdsBH.Evaporation.EvaporationClock n × X)),
      SixBirdsBH.Closure.Exact.Law.Gamma S ρ μ 0 →
      (∀ h, 0 < μ.mass h) →
      (∀ x, SixBirdsBH.Evaporation.HasPureKet (ρ x)) →
      ∀ (t : SixBirdsBH.Evaporation.EvaporationClock n)
        (e₀ : (k : K) → E k)
        (label : X → SixBirdsBH.Horizon.SharedInterior I)
        (eR : SixBirdsBH.Evaporation.Basis (SixBirdsBH.Evaporation.Radiation order t.val) ≃
              SixBirdsBH.Evaporation.Basis (SixBirdsBH.Horizon.SharedExterior E))
        (eB : SixBirdsBH.Evaporation.Basis (SixBirdsBH.Evaporation.Hole order t.val) ≃
              SixBirdsBH.Evaporation.Basis (SixBirdsBH.Horizon.SharedInterior I)),
        (∀ x,
          SixBirdsQGGR.Density.reindex
            ((eR.prodCongr eB).trans
              (Equiv.prodComm
                (SixBirdsBH.Evaporation.Basis (SixBirdsBH.Horizon.SharedExterior E))
                (SixBirdsBH.Evaporation.Basis (SixBirdsBH.Horizon.SharedInterior I))))
            (classicalPhysicalCut S ρ t x) =
          (SixBirdsBH.Horizon.sharedFixedExteriorCatalog I E e₀ (label x)).encode
            (SixBirdsBH.Horizon.sharedNativeProductEncoding I E)
            (SixBirdsBH.Horizon.shared_native_product_isometry I E)) →
        ∀ x y, (label x).fst = (label y).fst
  t1_balanced_sector_one_bit_deficit :
    ∀ {W : Type} [Fintype W] [DecidableEq W] {n : ℕ} {order : W ≃ Fin n}
      (S : SixBirdsBH.Evaporation.LegalSchedule order)
      (ρ : SixBirdsQGGR.Density (SixBirdsBH.Evaporation.Basis W × SixBirdsBH.Evaporation.Basis Empty))
      (t : SixBirdsBH.Evaporation.EvaporationClock n),
      SixBirdsBH.Evaporation.HasPureKet ρ →
      (have cut := classicalPhysicalCut S (fun _ : Unit => ρ) t ()
       have R := cut.marginalRight
       have B := (SixBirdsQGGR.Density.reindex
         (Equiv.prodComm
           (SixBirdsBH.Evaporation.Basis (SixBirdsBH.Evaporation.Radiation order t.val))
           (SixBirdsBH.Evaporation.Basis (SixBirdsBH.Evaporation.Hole order t.val))) cut).marginalRight
       (t.val ≤ n - t.val ∧
         ∃ P : SixBirdsQGGR.CMatrix
             (SixBirdsBH.Evaporation.Basis (SixBirdsBH.Evaporation.Radiation order t.val))
             (SixBirdsBH.Evaporation.Basis (SixBirdsBH.Evaporation.Radiation order t.val)),
           Matrix.PosSemidef P ∧ P * P = P ∧
           (P * R.matrix).trace.re = 1 ∧ 2 * Matrix.rank P ≤ 2 ^ t.val) ∨
       (n - t.val ≤ t.val ∧
         ∃ P : SixBirdsQGGR.CMatrix
             (SixBirdsBH.Evaporation.Basis (SixBirdsBH.Evaporation.Hole order t.val))
             (SixBirdsBH.Evaporation.Basis (SixBirdsBH.Evaporation.Hole order t.val)),
           Matrix.PosSemidef P ∧ P * P = P ∧
           (P * B.matrix).trace.re = 1 ∧ 2 * Matrix.rank P ≤ 2 ^ (n - t.val))) →
      S.entropy ρ t.val ≤ ((min t.val (n - t.val) : ℕ) : ℝ) - 1
  t2_2_no_storage_isometric_unitary :
    ∀ {I : Type} [Fintype I] [DecidableEq I]
      (V : SixBirdsQGGR.CMatrix I I),
      SixBirdsQGGR.IsEncoding V →
      ∀ (encode : (Fin 2 → ℚ) → I → ℂ),
        (∀ x : Fin 2 → ℚ,
          star (encode x) ⬝ᵥ encode x =
            (SixBirdsBH.Thermodynamics.quadraticStorage SixBirdsBH.Thermodynamics.PortControls.system.S x : ℂ)) →
        ∀ x : Fin 2 → ℚ, x ≠ 0 →
          encode (SixBirdsBH.Thermodynamics.midpointSolution
            SixBirdsBH.Thermodynamics.PortControls.system.drift
            SixBirdsBH.Thermodynamics.PortControls.system.B x 0) ≠ Matrix.mulVec V (encode x)
  t3_closed_unitary_suffix_injective :
    ∀ {P : Type} [Fintype P] [DecidableEq P] {n : ℕ} {order : P ≃ Fin n}
      (S : SixBirdsBH.Evaporation.LegalSchedule order) (t r cap : ℕ)
      (ρ₁ ρ₂ : SixBirdsQGGR.Density (SixBirdsBH.Evaporation.Basis P)),
      SixBirdsBH.Access.CodeLawEq cap 2
        (SixBirdsBH.Architecture.advancePhysical S t r ρ₁)
        (SixBirdsBH.Architecture.advancePhysical S t r ρ₂) ↔ ρ₁ = ρ₂
  t7_placed_word_excludes_p41 :
    ∀ {W : Type} [Fintype W] [DecidableEq W]
      (w : List (SixBirdsBH.Decoding.PlacedGate W))
      (input : SixBirdsBH.Evaporation.Basis W)
      (event : Finset (SixBirdsBH.Evaporation.Basis W)),
      ∑ i ∈ event, Complex.normSq (SixBirdsBH.Decoding.placedWordMatrix w i input) ≠
        Complex.normSq (SixBirdsBH.Interior.NonIsometric.V 0 2)
  t7_native_word_excludes_p41 :
    ∀ {W : Type} [Fintype W] [DecidableEq W]
      (w : List (SixBirdsBH.Limits.NativeWordSource.NativeLetter W))
      (input : SixBirdsBH.Evaporation.Basis W)
      (event : Finset (SixBirdsBH.Evaporation.Basis W)),
      ∑ i ∈ event, Complex.normSq (SixBirdsBH.Limits.NativeWordSource.nativeListMatrix w i input) ≠
        Complex.normSq (SixBirdsBH.Interior.NonIsometric.V 0 2)
  t8_tropical_no_strict_valley :
    ∀ (n m : ℕ) (t₁ t₂ t₃ : SixBirdsBH.Evaporation.EvaporationClock n),
      t₁.val < t₂.val → t₂.val < t₃.val →
      ¬(min t₂.val (n - t₂.val + m) < min t₁.val (n - t₁.val + m) ∧
        min t₂.val (n - t₂.val + m) < min t₃.val (n - t₃.val + m))
  t9_fixed_wire_no_vanishing_localization :
    ∀ {W : Type} [Fintype W] [DecidableEq W] {C : ℕ → Type}
      [(j : ℕ) → Fintype (C j)] [(j : ℕ) → DecidableEq (C j)] [∀ j, Nonempty (C j)]
      (U : ℕ → Submodule ℂ (SixBirdsBH.Evaporation.Basis W → ℂ))
      (cell : (j : ℕ) → SixBirdsBH.Evaporation.Basis W → C j),
      (∀ j, Function.Surjective (cell j)) →
      (∀ j, ∃ v ∈ U j, v ≠ 0) →
      ¬Filter.Tendsto
        (fun j => SixBirdsBH.Singularity.Localization.localizationIndex (U j) fun c => {b | cell j b = c})
        Filter.atTop (nhds 0)
  c5_generic_record_no_all_late_cover :
    ∀ {F₀ : Fin 6 → Type} [(t : Fin 6) → Fintype (F₀ t)]
      (cap : ℕ) (lim : SixBirdsBH.Closure.TemporalProgram.Limits)
      (Ω : Sigma F₀ → Type) {L : Type} (clock : L → Fin 6),
      (∀ l : L, clock l = latePreRelease) →
      ¬∃ cover : SixBirdsBH.Closure.Translation.Access.Record (order := order) (cap := cap) (lim := lim)
          (A := Bool) (B := Bool) Ω → L,
        ∀ r, clock (cover r) = SixBirdsBH.Closure.Contexts.endClock order cap F₀ lim r.fst
  minimality_early_bell_catalog :
    ∀ (n m k : ℕ), 2 ≤ n → 1 ≤ m →
      ∀ (f g : Equiv.Perm (Fin (2 ^ k))), ¬Commute f g →
      ∀ (ψ : Fin (2 ^ (m + k)) →
          EuclideanSpace ℂ ((SixBirdsBH.Evaporation.Qubit × SixBirdsBH.Evaporation.Qubit) × Fin (2 ^ (n - 2)))),
        Orthonormal ℂ ψ →
        (∀ x, 1 / 2 < (Matrix.kroneckerMap (· * ·)
          (SixBirdsBH.Evaporation.bellDensity SixBirdsBH.Evaporation.Qubit).matrix 1 *
          Matrix.vecMulVec (ψ x).ofLp (star (ψ x).ofLp)).trace.re) →
        2 ^ (m + k - 1) < 2 ^ (n - 2) ∧ m + k ≤ n - 2 ∧ 5 ≤ m + k + 2 ∧ m + k + 2 ≤ n
  minimality_fixed_bell_partner_decoder :
    ∀ {P E J : Type} [Fintype P] [DecidableEq P] [Fintype E] [DecidableEq E] [Fintype J] [DecidableEq J]
      {n : ℕ} {order : P ≃ Fin n}
      (S : SixBirdsBH.Evaporation.LegalSchedule order)
      (ρ : SixBirdsQGGR.Density (SixBirdsBH.Evaporation.Basis P × SixBirdsBH.Evaporation.Basis E))
      (p m : ℕ) (hp : p < n),
      p + 2 ≤ n → 1 ≤ m →
      ∀ (D : SixBirdsQGGR.CMatrix (J × SixBirdsBH.Evaporation.Qubit)
            (SixBirdsBH.Evaporation.Basis (SixBirdsBH.Evaporation.Radiation order p)))
        (hD : SixBirdsQGGR.IsEncoding D),
        (SixBirdsQGGR.Density.reindex
          (Equiv.prodComm
            (J × SixBirdsBH.Evaporation.Basis (SixBirdsBH.Evaporation.Hole order (p + 1)) ×
              SixBirdsBH.Evaporation.Basis E)
            (SixBirdsBH.Evaporation.Qubit × SixBirdsBH.Evaporation.Qubit))
          (decodedBellJoint (preReleaseBellCut S ρ p hp) D hD)).marginalRight =
            SixBirdsBH.Evaporation.bellDensity SixBirdsBH.Evaporation.Qubit →
        S.entropy ρ (p + 1) = ((min (p + 1) (n - p - 1 + m) : ℕ) : ℝ) →
        n + m ≤ 2 * p ∧ 5 ≤ m + 4 ∧ m + 4 ≤ n

/-- Proof of all-`n` obstructions, clause boundaries, and both `n >= 5` minimality theorems. -/
theorem all_six_obstructions_and_minimality : AllSixObstructionAndMinimality where
  t1_page_no_shared_center := @no_classical_shared_center
  t1_full_support_gamma_excludes_shared_native := @full_support_gamma_excludes_shared_native
  t1_balanced_sector_one_bit_deficit := @classical_cut_balanced_sector_deficit
  t2_2_no_storage_isometric_unitary := @p37_no_storage_isometric_intertwiner
  t3_closed_unitary_suffix_injective := @closed_suffix_law_eq_iff
  t7_placed_word_excludes_p41 := @placed_word_excludes_p41_probability
  t7_native_word_excludes_p41 := @native_word_excludes_p41_probability
  t8_tropical_no_strict_valley := tropical_no_strict_valley
  t9_fixed_wire_no_vanishing_localization := @fixed_wire_no_vanishing_localization
  c5_generic_record_no_all_late_cover := @c5_record_has_no_all_late_clock_preserving_cover
  minimality_early_bell_catalog := early_bell_catalog_minimality
  minimality_fixed_bell_partner_decoder := @scheduled_fixed_bell_partner_minimality

/-- Positive half on the single minimal 5-wire `(n=5, m=1, k=2, z=2)` schedule
`allSixSchedule` / `sourceSchedule`: bundles exact core closure (classical & quantum),
early smoothness, recovery budgets & depth-1 `ResourceReturn`, T5 physical residual & Petz,
late AMPS/C5 (exact 15-preparation Born tables, `c5Admitted` F37 complementarity,
`SharedBCompatibility`, `5/8` `FlaggedPortOptimum`, and 3-edge contextual Čech on the selected YES arm),
and finite readouts for T1 (scalar-center), T2.1 (Gibbs + terminal energy transport),
T3 (reversible `LA` interventions + linked separate fair-coin/phase scan `P_3=1, EPR=0`),
T7 (`V_X=[I_2 X]`), T8 (later-marker + proved 2-state store bound + comparative `SPT6`),
and T9 (clock-4 wire-support expiry + clock-1 `K=4` anti-localization). -/
structure AllSixFiveWireUnifiedClosure : Prop where
  core_classical :
    ∀ x : Bool × FormationFlag,
      SixBirdsBH.Closure.Translation.CoreTargets sourceSchedule classicalSource classicalPrior
          (SixBirdsBH.Prediction.islandKernel 0) earlyClock 1 1 1 x sourceEarlyOutgoing sourceEarlyInterior (3 / 10) ∧
      SixBirdsBH.Closure.Translation.coreResidual sourceSchedule classicalSource classicalPrior
          (SixBirdsBH.Prediction.islandKernel 0) earlyClock 1 1 1 x sourceEarlyOutgoing sourceEarlyInterior (3 / 10) =
          (0, 0, 0, 0, 0, 0) ∧
      SixBirdsBH.Closure.Exact.ResourceReturn sourceSchedule 1 ∧
      ∀ candidate,
        (∀ other,
            SixBirdsBH.Closure.Exact.Law.loss sourceSchedule classicalSource classicalPrior candidate ≤
            SixBirdsBH.Closure.Exact.Law.loss sourceSchedule classicalSource classicalPrior other) ↔
        ∀ y, 0 < (classicalPrior.push
            (SixBirdsBH.Closure.Translation.EntropyLaw.observation sourceSchedule classicalSource)).mass y →
          candidate y = SixBirdsBH.Prediction.islandKernel 0 y
  core_quantum :
    ∀ f : FormationFlag,
      SixBirdsBH.Closure.Translation.CoreTargets sourceSchedule quantumSource quantumPrior
          (SixBirdsBH.Prediction.islandKernel 1) earlyClock 1 1 1 f sourceEarlyOutgoing sourceEarlyInterior (3 / 10) ∧
      SixBirdsBH.Closure.Translation.coreResidual sourceSchedule quantumSource quantumPrior
          (SixBirdsBH.Prediction.islandKernel 1) earlyClock 1 1 1 f sourceEarlyOutgoing sourceEarlyInterior (3 / 10) =
          (0, 0, 0, 0, 0, 0) ∧
      SixBirdsBH.Closure.Exact.ResourceReturn sourceSchedule 1 ∧
      ∀ candidate,
        (∀ other,
            SixBirdsBH.Closure.Exact.Law.loss sourceSchedule quantumSource quantumPrior candidate ≤
            SixBirdsBH.Closure.Exact.Law.loss sourceSchedule quantumSource quantumPrior other) ↔
        ∀ y, 0 < (quantumPrior.push
            (SixBirdsBH.Closure.Translation.EntropyLaw.observation sourceSchedule quantumSource)).mass y →
          candidate y = SixBirdsBH.Prediction.islandKernel 1 y
  early_bell_smoothness :
    (∀ d f, SixBirdsBH.Closure.Translation.Smoothness.fidelity allSixSchedule (classicalInput d f) earlyClock earlyOutgoing earlyInterior = 1) ∧
    (∀ f, SixBirdsBH.Closure.Translation.Smoothness.fidelity allSixSchedule (quantumInput f) earlyClock earlyOutgoing earlyInterior = 1) ∧
    (∀ d, SixBirdsBH.Closure.Translation.Smoothness.fidelity allSixSchedule (classicalPurifiedInput d) earlyClock earlyOutgoing earlyInterior = 1) ∧
    SixBirdsBH.Closure.Translation.Smoothness.fidelity allSixSchedule quantumPurifiedInput earlyClock earlyOutgoing earlyInterior = 1
  recovery_three_budgets :
    ∀ t : SixBirdsBH.Evaporation.EvaporationClock 5,
      SixBirdsBH.Recovery.descriptiveBudget sourceSchedule t = ![1, 1, 1, 0, 0, 0] t ∧
      SixBirdsBH.Recovery.operationalBudget sourceSchedule t = ![1, 1, 1, 0, 0, 0] t ∧
      SixBirdsBH.Recovery.coherentBudget sourceSchedule t = ![1, 1, 1, 0, 0, 0] t
  resource_return : SixBirdsBH.Closure.Exact.ResourceReturn sourceSchedule 1
  t5_physical_xi :
    ∀ t : SixBirdsBH.Evaporation.EvaporationClock 5,
      SixBirdsBH.Adequacy.physicalXi sourceSchedule t ∅ =
        if t.val < 3 then (4 : ℝ) • ContinuousLinearMap.id ℝ ↥(SixBirdsQGGR.HS.TracelessSpace DiaryBasis) else 0
  t5_supported_petz :
    ∀ t : SixBirdsBH.Evaporation.EvaporationClock 5, 3 ≤ t.val →
      ∀ (f : Fin 2 → Bool) (X : SixBirdsQGGR.CMatrix DiaryBasis DiaryBasis),
        P2OriginalSupportedPetz.ordinaryPetz sourceSchedule t ∅
          (SixBirdsQGGR.krausMap (SixBirdsBH.Recovery.conditionedAccessChannel sourceSchedule t ∅ f).op X) = X
  c5_joint_tables_all_15 :
    ∀ (k : Option SixBirdsBH.Evaporation.Qubit) (b : Bool) (z : RawLateWord),
      have p := if k.isSome = true then if b = true then 1 / 64 else 3 / 64 else if b = true then 1 / 32 else 3 / 32
      (∀ d f, c5Born classicalEnvironment (classicalState d f 4) k b z = p) ∧
      (∀ f, c5Born quantumEnvironment (quantumState f 4) k b z = p) ∧
      (∀ d, c5Born classicalPurifiedEnvironment (classicalPurifiedState d 4) k b z = p) ∧
      c5Born refFormation (quantumPurifiedState 4) k b z = p
  c5_g0_f37_complementary :
    ∀ (cap : ℕ) (J : Type),
      SixBirdsMetaMath.FoundationsIV.SelfReferenceLimits.Complementarity.ComplementaryAtScope
        SixBirdsBH.P3UniversalNativeF37.BinaryReadoutEvidence
        SixBirdsBH.P3UniversalNativeF37.PartnerReadoutEvidence
        lateFlag latePartner lateFlag latePartner (c5Admitted (J := J) cap)
  c5_g0_no_joint_access :
    ∀ (cap : ℕ) (J : Type),
      ¬SixBirdsMetaMath.FoundationsIV.SelfReferenceLimits.Complementarity.JointAccessExists
        lateFlag latePartner (c5Admitted (J := J) cap)
  c5_quantum_shared_B_purified :
    have cq := SixBirdsBH.P3OriginalLudersG0History.bare.recorded.apply
      (latePhysicalAB refFormation (quantumPurifiedState 4))
    cq.matrix (true, 0, 0) (true, 1, 1) = 1 / 8 ∧
    ¬SixBirdsBH.P3SharedBCompatibility.SharedCompatible cq
      (decodedPartnerPort refFormation (quantumPurifiedState 4))
  c5_flagged_optimum_five_eighths_purified :
    have σ := lateABC refFormation (quantumPurifiedState 4)
    have yesBlock := SixBirdsBH.P3FlaggedPortOptimum.P * σ.matrix * SixBirdsBH.P3FlaggedPortOptimum.P
    have noBlock := SixBirdsBH.P3FlaggedPortOptimum.Q * σ.matrix * SixBirdsBH.P3FlaggedPortOptimum.Q
    yesBlock = SixBirdsBH.P3FlaggedPortOptimum.yes ∧
    noBlock = SixBirdsBH.P3FlaggedPortOptimum.no false ∧
    (SixBirdsBH.P3FlaggedPortOptimum.R false * yesBlock).trace.re = 1 / 16 ∧
    (SixBirdsBH.P3FlaggedPortOptimum.R false * noBlock).trace.re = 9 / 16 ∧
    (SixBirdsBH.P3FlaggedPortOptimum.R false * (yesBlock + noBlock)).trace.re = 5 / 8 ∧
    ∀ y n : SixBirdsQGGR.CMatrix SixBirdsBH.P3FlaggedPortOptimum.ABC SixBirdsBH.P3FlaggedPortOptimum.ABC,
      Matrix.PosSemidef y → Matrix.PosSemidef n →
      SixBirdsBH.P3FlaggedPortBound.abBlock y = SixBirdsBH.P3FlaggedPortBound.abBlock yesBlock →
      SixBirdsBH.P3FlaggedPortBound.abBlock n = SixBirdsBH.P3FlaggedPortBound.abBlock noBlock →
      (SixBirdsBH.P3FlaggedPortOptimum.R false * (y + n)).trace.re ≤ 5 / 8
  c5_cech_selected_yes_purified :
    have AB := (4 : ℂ) • SixBirdsBH.P3OriginalLudersG0History.bare.branch true
      (latePhysicalAB refFormation (quantumPurifiedState 4)).matrix
    have BR := (decodedPartnerPort refFormation (quantumPurifiedState 4)).matrix
    have AR := (decodedAR (lateABC refFormation (quantumPurifiedState 4))).matrix
    (Matrix.trace (SixBirdsBH.P3OriginalLudersG0History.bare.branch true
      (latePhysicalAB refFormation (quantumPurifiedState 4)).matrix)).re = 1 / 4 ∧
    (∀ a : Bool, SixBirdsBH.Access.CechSupport.pairYMass AB a a = 0 ∧
      SixBirdsBH.Access.CechSupport.pairYMass BR a a = 0) ∧
    SixBirdsBH.Access.CechSupport.pairYMass AR false true = 1 / 4 ∧
    SixBirdsBH.Access.CechPresheaf.C1coordinates SixBirdsBH.Access.CechComparisonReturn.actualDatum = (1, 1, -1) ∧
    SixBirdsBH.Access.CechComparison.cycle
      (SixBirdsBH.Access.CechPresheaf.C1coordinates SixBirdsBH.Access.CechComparisonReturn.actualDatum) = 1 ∧
    (∀ x, SixBirdsBH.Access.CechComparison.cycle
      (SixBirdsBH.Access.CechPresheaf.C1coordinates (SixBirdsBH.Access.CechPresheaf.coboundary x)) = 0) ∧
    SixBirdsBH.Access.CechComparisonReturn.actualClass ≠ 0
  t1_scalar_hidden_fiber :
    (∀ d f, clockOneRadiation (classicalState d f 1) = SixBirdsBH.Evaporation.maximallyMixed SixBirdsBH.Evaporation.Qubit) ∧
    (∀ x : ClassicalCatalog,
      (classicalState x.1 x.2 5).marginalRight.encode terminalInverse terminalInverse_isometry =
        SixBirdsBH.Evaporation.basisState (terminalCatalogWord x)) ∧
    Function.Injective terminalCatalogWord ∧
    Real.logb 2 (Fintype.card ClassicalCatalog : ℝ) = 3 ∧
    Real.logb 2 (Fintype.card FormationFlag : ℝ) = 2
  t2_1_actual_gibbs :
    (terminalInverse * scheduledFormationHamiltonian 5 * Matrix.conjTranspose terminalInverse =
      physicalFormationHamiltonian) ∧
    ∀ b : ℝ, 0 < b → b < 3 / 4 →
      (∀ d f, (physicalFormationHamiltonian (terminalCatalogWord (d, f)) (terminalCatalogWord (d, f))).re =
        SixBirdsBH.Thermodynamics.GibbsFourState.cost (formationIndex f)) ∧
      SixBirdsBH.Thermodynamics.GibbsPrice.inverseMean SixBirdsBH.Thermodynamics.GibbsFourState.cost b =
        Real.log (3 * (1 - b) / b) ∧
      (∀ f, (SixBirdsBH.Thermodynamics.GibbsCore.gibbs SixBirdsBH.Thermodynamics.GibbsFourState.cost
          (SixBirdsBH.Thermodynamics.GibbsFourState.activeLambda b)).mass (formationIndex f) =
        if f = (false, false) then 1 - b else b / 3) ∧
      SixBirdsBH.Thermodynamics.GibbsDifferential.variance
        (SixBirdsBH.Thermodynamics.GibbsCore.gibbs SixBirdsBH.Thermodynamics.GibbsFourState.cost
          (SixBirdsBH.Thermodynamics.GibbsFourState.activeLambda b))
        SixBirdsBH.Thermodynamics.GibbsFourState.cost = b * (1 - b) ∧
      HasDerivAt
        (SixBirdsBH.Thermodynamics.GibbsPrice.inverseMean SixBirdsBH.Thermodynamics.GibbsFourState.cost)
        (-(b * (1 - b))⁻¹) b
  t3_reversible_noncommuting_hair :
    (∀ p ρ, clockOneRadiation (hairIntervene p ρ) = clockOneRadiation ρ) ∧
    (∀ d, hairIntervene true (hairIntervene false (classicalState d (false, true) 1)) = classicalState d (true, true) 1 ∧
          hairIntervene false (hairIntervene true (classicalState d (false, true) 1)) = classicalState d (true, false) 1) ∧
    (∀ d,
      have a := (hairIntervene true (hairIntervene false (classicalState d (false, true) 1))).encode
        hairTerminalSuffix hairTerminalSuffix_isometry
      have b := (hairIntervene false (hairIntervene true (classicalState d (false, true) 1))).encode
        hairTerminalSuffix hairTerminalSuffix_isometry
      a.marginalRight.encode terminalInverse terminalInverse_isometry =
        SixBirdsBH.Evaporation.basisState (terminalCatalogWord (d, true, true)) ∧
      b.marginalRight.encode terminalInverse terminalInverse_isometry =
        SixBirdsBH.Evaporation.basisState (terminalCatalogWord (d, true, false)) ∧
      terminalCatalogWord (d, true, true) ≠ terminalCatalogWord (d, true, false)) ∧
    (∀ p f, formationIndex (hairFlag p f) = SixBirdsBH.SoftHair.Protocol.action p (formationIndex f)) ∧
    SixBirdsBH.SoftHair.Protocol.scanKernel = SixBirdsBH.SoftHair.Protocol.chain ∧
    SixBirds.stationary SixBirdsBH.SoftHair.Protocol.μ SixBirdsBH.SoftHair.Protocol.scanKernel ∧
    (∀ z, SixBirdsBH.SoftHair.Protocol.μ z = 1 / 8) ∧
    Fintype.card SixBirdsBH.SoftHair.Protocol.Z = 8 ∧
    SixBirdsBH.SoftHair.Protocol.P3 = 1 ∧
    SixBirds.extendedEPR SixBirdsBH.SoftHair.Protocol.μ SixBirdsBH.SoftHair.Protocol.chain = 0
  t7_stabilizer_nonisometric_interior :
    (Matrix.rank interiorVX = 2 ∧ Module.finrank ℂ ↥(Matrix.mulVecLin interiorVX).ker = 2) ∧
    (interiorVX * (1 : SixBirdsQGGR.CMatrix PairBasis PairBasis) * Matrix.conjTranspose interiorVX =
      (2 : ℂ) • (1 : SixBirdsQGGR.CMatrix SixBirdsBH.Evaporation.Qubit SixBirdsBH.Evaporation.Qubit)) ∧
    (∀ d, interiorReturned d (false, false) = interiorReturned d (true, true) ∧
          interiorReturned d (false, true) = interiorReturned d (true, false)) ∧
    (∀ d, max |interiorProbe d (false, false) - 1| |interiorProbe d (false, false) - 1| = 0 ∧
          collisionRadius d 0 = 1 ∧ collisionRadius d 1 = 1 ∧
          collisionRadius d (1 / 2) = 1 / 2 ∧ ∀ c : ℝ, 1 / 2 ≤ collisionRadius d c)
  t8_later_marker_and_spt6_comparative :
    (∀ {C : Type} [Fintype C] (store : DiaryBasis × PUnit → C) (read : C → Bool),
      (∀ d : Bool, read (store (markerWord d)) = d) → 2 ≤ Fintype.card C) ∧
    (∀ d f,
      have store := fun z => decide (z.1 0 = 1)
      have read := fun c => c
      read (store (markerWord d)) = d ∧
      (clockThreeDiary (classicalState d f 4)).encode diaryMarkerDecoder diaryMarkerDecoder_isometry =
        SixBirdsBH.Evaporation.basisState (markerWord d)) ∧
    (let N : ℚ := (Fintype.card Bool : ℚ) - 1
     have hN : 0 ≤ N := by norm_num [N]
     have s := SixBirdsBH.Decoding.T8.threeSlice N hN
     s.dist 0 2 = 8 / 3 ∧
     (SixBirdsBH.Decoding.SurrogatePackaging.PathCompletion.additive s).dist 0 2 = 2 ∧
     (SixBirdsBH.Decoding.SurrogatePackaging.PathCompletion.bottleneck s).dist 0 2 = 1)
  t9_support_expiry_and_antilocalization :
    (∀ t : ℕ, 4 ≤ t → ¬∃ b a : SixBirdsBH.Evaporation.Hole order t, b.val = wB ∧ a.val = wA ∧ b ≠ a) ∧
    (∀ d : Bool, (localizationReadout d).matrix =
      Matrix.vecMulVec (fun i => localizationFrame i (SixBirdsBH.Evaporation.flagWord (diaryFlags d)))
        (star fun i => localizationFrame i (SixBirdsBH.Evaporation.flagWord (diaryFlags d)))) ∧
    (Fintype.card LocalizationCell = 4 ∧
     (∀ c, (localizationCells c).card = 2) ∧
     Module.finrank ℂ ↥(SixBirdsBH.Singularity.Localization.frameSpace localizationFrame) = 2 ∧
     SixBirdsBH.Singularity.Localization.localizationIndex
       (SixBirdsBH.Singularity.Localization.frameSpace localizationFrame) localizationCells = 1 / 4 ∧
     SixBirdsBH.Singularity.Localization.cellTraceCapacity localizationFrame localizationCells = 1 / 2 ∧
     SixBirdsBH.Singularity.Localization.symmetricCapacity localizationFrame 4 = 1 / 2 ∧
     (1 / 2 : ℝ) < 1)

/-- Proof of the unified 5-wire `(5,1,2,2)` finite closure across all six sectors. -/
theorem all_six_five_wire_unified_closure : AllSixFiveWireUnifiedClosure where
  core_classical := classical_core_closure
  core_quantum := quantum_core_closure
  early_bell_smoothness := early_bell_overlap_eq_one
  recovery_three_budgets := recovery_budgets
  resource_return := source_resource_return
  t5_physical_xi := physical_xi_profile
  t5_supported_petz := supported_petz_returns_operator
  c5_joint_tables_all_15 := c5_exact_joint_tables
  c5_g0_f37_complementary := c5_matched_G0_F37
  c5_g0_no_joint_access := c5_matched_G0_no_joint_access
  c5_quantum_shared_B_purified :=
    c5_actual_shared_B refFormation (quantumPurifiedState 4)
      c5_late_abc_all_preparations.2.2.2 c5_decoded_partner_all_preparations.2.2.2
  c5_flagged_optimum_five_eighths_purified :=
    c5_flagged_actual_optimum (lateABC refFormation (quantumPurifiedState 4))
      c5_late_abc_all_preparations.2.2.2
  c5_cech_selected_yes_purified :=
    c5_actual_cech_selected_yes refFormation (quantumPurifiedState 4)
      c5_late_abc_all_preparations.2.2.2 c5_decoded_partner_all_preparations.2.2.2
  t1_scalar_hidden_fiber :=
    ⟨t1_clock_one_radiation, t1_terminal_inverse, t1_terminal_catalog_injective,
     t1_hidden_fiber_bits.1, t1_hidden_fiber_bits.2⟩
  t2_1_actual_gibbs := ⟨t2_terminal_energy_transport, t2_actual_gibbs⟩
  t3_reversible_noncommuting_hair :=
    ⟨t3_intervention_radiation, t3_orders, t3_terminal_separates_orders,
     t3_actual_scan.1, t3_actual_scan.2.1, t3_stationary_scan.1, t3_stationary_scan.2.1,
     t3_stationary_scan.2.2, t3_actual_scan.2.2.2.1, t3_actual_scan.2.2.2.2⟩
  t7_stabilizer_nonisometric_interior :=
    ⟨t7_rank_nullity, t7_wrong_global_transport,
     fun d => ⟨(t7_orthogonal_basis_collisions d).1, (t7_orthogonal_basis_collisions d).2.1⟩,
     t7_exact_minimax_radii⟩
  t8_later_marker_and_spt6_comparative :=
    ⟨@t8_marker_store_minimum, t8_attained_later_marker, t8_actual_spt6⟩
  t9_support_expiry_and_antilocalization :=
    ⟨t9_pair_permanent_expiry, t9_actual_localization_columns,
     t9_localization_exact.1, t9_localization_exact.2.1, t9_localization_exact.2.2.1,
     t9_localization_exact.2.2.2.1, t9_localization_exact.2.2.2.2.1,
     t9_symmetric_capacity_exact.1, t9_localization_exact.2.2.2.2.2⟩

/-- Single joint master theorem combining the all-`n` impossibility + minimality theorems
with the minimal 5-wire `(5,1,2,2)` unified finite closure across all six sectors. -/
theorem all_six_finite_unification_master :
    AllSixObstructionAndMinimality ∧ AllSixFiveWireUnifiedClosure :=
  ⟨all_six_obstructions_and_minimality, all_six_five_wire_unified_closure⟩

end SixBirdsBH.AllSixFinite
