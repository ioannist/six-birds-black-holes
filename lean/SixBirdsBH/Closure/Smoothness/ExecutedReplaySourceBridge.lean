import SixBirdsBH.Closure.Smoothness.ExecutedReplayTransfer

/-!
# Addendum 3 A3.4-RRRR — Universal Reference, Warm-Reset, High-Label & Bare Source-to-`hsum` Bridge

Provides the exact finite tensor-factor and source-contraction identities connecting the
representative matrix-unit evaluations verified by `scripts/check_matched_readout_execution.py`
to the universal `DerivedBellCut.hsum` and `DerivedBareCut.hsum` obligations of
`ExecutedReplayTransfer`:
1. **Arbitrary Reference Extension (`tensorLeftIdKraus`, `ref_tensor_instrument_deliver_basisUnit`):**
   Because `"ref"` never appears in any row of the Bell or bare schedules, any clean channel acting
   as `1_R ⊗ₖ Φ_sys` commutes identically with arbitrary finite reference `R`.
2. **Warm-Register Reset Factorization (`warmResetMatrix`, `warm_reset_partialTrace_basisUnit`,
   `warm_reset_density_eq`):**
   Any injective acoustic-bank encoding `enc : W → Spent` with unit phase (verified on all 16 warm
   inputs `bits(4)` in `check_occupied_bell_word.banks()`) resets arbitrary initial warm states
   (including states entangled with `Sys` and `R`) to `|w₀⟩⟨w₀| ⊗ Tr_W(ρ)`.
3. **High-Label Symmetry & Universal Bell `hsum` Contraction (`producerPort`, `nomRel`,
   `producerChannel`, `producer_bell_hsum_from_units`, `appendIdeal_deliver_test_entry`):**
   For arbitrary finite occupation cutoffs `N_a, N_b : ℕ` (with `0, 1` low and `≥ 2` high), exact
   matrix-unit agreement on `nomRel` pairs with `appendIdeal (deliver (test R) ...)` implies the
   exact `DerivedBellCut.hsum` contraction on EVERY initial density `ρ₀` and displays the explicit
   output flag projector `|flags(c)⟩⟨flags(c)|` on `Port R = R × ((A, B) × (f_A, f_B))`.
4. **Universal Bare `hsum` Contraction (`bare_hsum_from_frame_units`,
   `bare_last_cut_joint_hsum`):**
   Connects the verified bare partial-trace matrix units to `(A.push (Ψ.apply ρ₀)).matrix` for all
   five bare cut regimes, including `WholeRadiationChart.{initial, signal, pair, diary}` and the
   late Bell-reference trace `WholeRadiationChart.last_marginal`.
-/

noncomputable section
open scoped Matrix Kronecker Matrix.Norms.L2Operator BigOperators Real ComplexOrder
namespace SixBirdsBH.Closure.Smoothness.ExecutedReplay
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Instruments
open SixBirdsBH.Access.TerminalField ThreeRealizations
open SixBirdsBH.Closure.Smoothness CompleteSuffix CalibratedCommands JointWordErrors
  NormalRecordPrices ReadoutReplacements CalibratedPulses CompletedFlaggedBell
  GroupedBellRecords WholeRadiationChart Executed LaboratoryFrame LaboratoryExchange
  OccupiedNativeInlet AcousticWord AppendedHandler FilteredPortSource
  RawBareReadouts WholeBareCalendar InstalledReadouts InstalledBellAndPrefix
  FourDReadouts OrderedBareHistory MatchedPortReadouts

set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1700000

/-! ### Section 1: Arbitrary Reference Extension (`1_R ⊗ₖ Φ_sys`) -/

/-- Lift any system Kraus family `Φ_sys : KrausFamily S₀ S₁ L` by the identity on an arbitrary
finite reference `R`. -/
def tensorLeftIdKraus (R : Type) [Fintype R] [DecidableEq R]
    {S₀ S₁ L : Type} [Fintype S₀] [DecidableEq S₀] [Fintype S₁] [DecidableEq S₁] [Fintype L]
    (Φ_sys : KrausFamily S₀ S₁ L) : KrausFamily (R × S₀) (R × S₁) L where
  op l := (1 : CMatrix R R) ⊗ₖ Φ_sys.op l
  complete := by
    have hsum : ∑ l : L, ((1 : CMatrix R R) ⊗ₖ Φ_sys.op l)ᴴ * ((1 : CMatrix R R) ⊗ₖ Φ_sys.op l) =
        (1 : CMatrix R R) ⊗ₖ (∑ l : L, (Φ_sys.op l)ᴴ * Φ_sys.op l) := by
      ext ⟨r₁, s₁⟩ ⟨r₂, s₂⟩
      simp only [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
        ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.sum_apply, Matrix.kroneckerMap_apply,
        Finset.mul_sum]
    rw [hsum, Φ_sys.complete]
    ext ⟨r₁, s₁⟩ ⟨r₂, s₂⟩
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.ext_iff]
    split_ifs <;> simp_all

/-- Basis matrix unit factors across a product index as a Kronecker product. -/
theorem basisUnit_prod_eq_kronecker {A B : Type} [DecidableEq A] [DecidableEq B]
    (a₁ a₂ : A) (b₁ b₂ : B) :
    basisUnit (a₁, b₁) (a₂, b₂) = basisUnit a₁ a₂ ⊗ₖ basisUnit b₁ b₂ := by
  ext ⟨x₁, y₁⟩ ⟨x₂, y₂⟩
  simp only [basisUnit, Matrix.kroneckerMap_apply, Prod.ext_iff]
  split_ifs <;> simp_all

/-- Pushing a product basis unit through `1_R ⊗ₖ Φ_sys` factors cleanly across `R` and `S`. -/
theorem tensorLeftIdKraus_map_basisUnit {R S₀ S₁ L : Type}
    [Fintype R] [DecidableEq R] [Fintype S₀] [DecidableEq S₀] [Fintype S₁] [DecidableEq S₁]
    [Fintype L] (Φ_sys : KrausFamily S₀ S₁ L)
    (r₁ r₂ : R) (s₁ s₂ : S₀) :
    krausMap (tensorLeftIdKraus R Φ_sys).op (basisUnit (r₁, s₁) (r₂, s₂)) =
      basisUnit r₁ r₂ ⊗ₖ krausMap Φ_sys.op (basisUnit s₁ s₂) := by
  rw [basisUnit_prod_eq_kronecker]
  unfold krausMap tensorLeftIdKraus
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  simp only [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.sum_apply,
    Matrix.kroneckerMap_apply, Finset.mul_sum]

/-- **Arbitrary Reference Extension for Instruments:**
For any `R`, `deliver (M_sys.withReference R)` on `(1_R ⊗ₖ Φ_sys)(E_{(r₁,s₁),(r₂,s₂)})` factors
identically as `E_{r₁,r₂} ⊗ₖ deliver M_sys (Φ_sys(E_{s₁,s₂}))`. -/
theorem ref_tensor_instrument_deliver_basisUnit {R S₀ S₁ O C K L : Type}
    [Fintype R] [DecidableEq R] [Fintype S₀] [DecidableEq S₀] [Fintype S₁] [DecidableEq S₁]
    [Fintype O] [DecidableEq O] [Fintype C] [Fintype K] [Fintype L]
    (Φ_sys : KrausFamily S₀ S₁ L) (M_sys : Instrument S₁ O C K)
    (r₁ r₂ : R) (s₁ s₂ : S₀) (c : C) :
    deliver (M_sys.withReference R)
        (krausMap (tensorLeftIdKraus R Φ_sys).op (basisUnit (r₁, s₁) (r₂, s₂))) c =
      basisUnit r₁ r₂ ⊗ₖ deliver M_sys (krausMap Φ_sys.op (basisUnit s₁ s₂)) c := by
  rw [tensorLeftIdKraus_map_basisUnit]
  unfold deliver Instrument.branch Instrument.withReference krausMap
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  simp only [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.sum_apply,
    Matrix.kroneckerMap_apply, Finset.mul_sum]

/-! ### Section 2: Warm-Register Reset Factorization (All 16 Old Warm States `bits(4)`) -/

/-- Reset isometry storing every old warm input `w : W` into an orthogonal spent acoustic mode
`enc w : Spent` with unit phase `ph w`, leaving the live warm register at the blank state `w₀`. -/
def warmResetMatrix {W Sys Spent : Type} [DecidableEq W] [DecidableEq Sys] [DecidableEq Spent]
    (w₀ : W) (enc : W → Spent) (ph : W → ℂ) :
    CMatrix ((W × Sys) × Spent) (W × Sys) :=
  fun ⟨⟨w', s'⟩, sp⟩ ⟨w, s⟩ =>
    if w' = w₀ ∧ s' = s ∧ sp = enc w then ph w else 0

/-- `warmResetMatrix` is an exact isometry whenever `enc` is injective and `ph w` has unit norm. -/
theorem warmResetMatrix_isEncoding {W Sys Spent : Type}
    [Fintype W] [DecidableEq W] [Fintype Sys] [DecidableEq Sys]
    [Fintype Spent] [DecidableEq Spent]
    (w₀ : W) (enc : W → Spent) (henc : Function.Injective enc)
    (ph : W → ℂ) (hph : ∀ w, star (ph w) * ph w = 1) :
    IsEncoding (warmResetMatrix (Sys := Sys) w₀ enc ph) := by
  ext ⟨w₁, s₁⟩ ⟨w₂, s₂⟩
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, warmResetMatrix,
    Matrix.one_apply, Prod.ext_iff]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single w₀]
  · rw [Finset.sum_eq_single s₁]
    · rw [Finset.sum_eq_single (enc w₁)]
      · by_cases h : w₁ = w₂ ∧ s₁ = s₂
        · rcases h with ⟨rfl, rfl⟩
          simp only [true_and, ite_true]
          exact hph w₁
        · have hne : ¬ (s₁ = s₂ ∧ enc w₁ = enc w₂) := by
            intro ⟨hs, he⟩; exact h ⟨henc he, hs⟩
          simp [hne, h]
      · intro sp _ hsp
        have hsp' : ¬ (w₀ = w₀ ∧ s₁ = s₁ ∧ sp = enc w₁) := fun ⟨_, _, h⟩ => hsp h
        rw [if_neg hsp']; simp
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    · intro s' _ hs'
      apply Finset.sum_eq_zero; intro sp _
      have hs'' : ¬ (w₀ = w₀ ∧ s' = s₁ ∧ sp = enc w₁) := fun ⟨_, h, _⟩ => hs' h
      rw [if_neg hs'']; simp
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  · intro w' _ hw'
    apply Finset.sum_eq_zero; intro s' _
    apply Finset.sum_eq_zero; intro sp _
    simp [hw']
  · intro hm; exact (hm (Finset.mem_univ _)).elim

/-- Exact partial trace over `Spent` after `warmResetMatrix` on any basis matrix unit
`E_{(w₁,s₁),(w₂,s₂)}`: off-diagonal warm inputs decohere (`w₁ ≠ w₂ ↦ 0`), and diagonal warm inputs
collapse to `|w₀⟩⟨w₀| ⊗ E_{s₁,s₂}` with phase cancellation `ph w * star (ph w) = 1`. -/
theorem warm_reset_partialTrace_basisUnit {W Sys Spent : Type}
    [Fintype W] [DecidableEq W] [Fintype Sys] [DecidableEq Sys]
    [Fintype Spent] [DecidableEq Spent]
    (w₀ : W) (enc : W → Spent) (henc : Function.Injective enc)
    (ph : W → ℂ) (hph : ∀ w, ph w * star (ph w) = 1)
    (w₁ w₂ : W) (s₁ s₂ : Sys) :
    partialTraceSpec
        (warmResetMatrix (Sys := Sys) w₀ enc ph * basisUnit (w₁, s₁) (w₂, s₂) *
          (warmResetMatrix (Sys := Sys) w₀ enc ph)ᴴ) =
      (if w₁ = w₂ then (1 : ℂ) else 0) • basisUnit (w₀, s₁) (w₀, s₂) := by
  ext ⟨x₁, y₁⟩ ⟨x₂, y₂⟩
  simp only [partialTraceSpec, Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    warmResetMatrix, basisUnit, Matrix.smul_apply, smul_eq_mul, Prod.ext_iff]
  have hterm : ∀ sp : Spent,
      (∑ z : W × Sys,
        (∑ u : W × Sys,
          (if x₁ = w₀ ∧ y₁ = u.2 ∧ sp = enc u.1 then ph u.1 else 0) *
          (if (u.1 = w₁ ∧ u.2 = s₁) ∧ z.1 = w₂ ∧ z.2 = s₂ then (1 : ℂ) else 0)) *
        star (if x₂ = w₀ ∧ y₂ = z.2 ∧ sp = enc z.1 then ph z.1 else 0)) =
      if x₁ = w₀ ∧ y₁ = s₁ ∧ x₂ = w₀ ∧ y₂ = s₂ ∧ sp = enc w₁ ∧ sp = enc w₂
      then ph w₁ * star (ph w₂) else 0 := by
    intro sp
    rw [Finset.sum_eq_single (w₂, s₂)]
    · rw [Finset.sum_eq_single (w₁, s₁)]
      · by_cases h1 : x₁ = w₀ ∧ y₁ = s₁ ∧ sp = enc w₁
        · by_cases h2 : x₂ = w₀ ∧ y₂ = s₂ ∧ sp = enc w₂
          · have hall : x₁ = w₀ ∧ y₁ = s₁ ∧ x₂ = w₀ ∧ y₂ = s₂ ∧ sp = enc w₁ ∧ sp = enc w₂ :=
              ⟨h1.1, h1.2.1, h2.1, h2.2.1, h1.2.2, h2.2.2⟩
            rw [if_pos h1, if_pos ⟨⟨rfl, rfl⟩, rfl, rfl⟩, if_pos h2, if_pos hall, mul_one]
          · have hnot : ¬ (x₁ = w₀ ∧ y₁ = s₁ ∧ x₂ = w₀ ∧ y₂ = s₂ ∧ sp = enc w₁ ∧ sp = enc w₂) :=
              fun ⟨a, b, c, d, e, f⟩ => h2 ⟨c, d, f⟩
            rw [if_neg h2, if_neg hnot]; simp
        · have hnot : ¬ (x₁ = w₀ ∧ y₁ = s₁ ∧ x₂ = w₀ ∧ y₂ = s₂ ∧ sp = enc w₁ ∧ sp = enc w₂) :=
            fun ⟨a, b, c, d, e, f⟩ => h1 ⟨a, b, e⟩
          rw [if_neg h1, if_neg hnot]; simp
      · intro u _ hu
        have : ¬ (u.1 = w₁ ∧ u.2 = s₁) := fun ⟨h1, h2⟩ => hu (Prod.ext h1 h2)
        simp [this]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    · intro z _ hz
      have hzn : ¬ (z.1 = w₂ ∧ z.2 = s₂) := fun ⟨h1, h2⟩ => hz (Prod.ext h1 h2)
      simp [hzn]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  simp_rw [hterm]
  rw [Finset.sum_eq_single (enc w₁)]
  · by_cases hw : w₁ = w₂
    · subst hw
      by_cases hxy : x₁ = w₀ ∧ y₁ = s₁ ∧ x₂ = w₀ ∧ y₂ = s₂
      · rcases hxy with ⟨rfl, rfl, rfl, rfl⟩
        simp only [true_and, ite_true, one_mul]
        exact hph w₁
      · have hnot : ¬ (x₁ = w₀ ∧ y₁ = s₁ ∧ x₂ = w₀ ∧ y₂ = s₂ ∧ enc w₁ = enc w₁ ∧ enc w₁ = enc w₁) :=
          fun ⟨a, b, c, d, _, _⟩ => hxy ⟨a, b, c, d⟩
        have hnot2 : ¬ ((x₁ = w₀ ∧ y₁ = s₁) ∧ x₂ = w₀ ∧ y₂ = s₂) :=
          fun ⟨⟨a, b⟩, c, d⟩ => hxy ⟨a, b, c, d⟩
        rw [if_neg hnot, if_neg hnot2]; simp
    · have hne : enc w₁ ≠ enc w₂ := fun he => hw (henc he)
      have hcond : ¬ (x₁ = w₀ ∧ y₁ = s₁ ∧ x₂ = w₀ ∧ y₂ = s₂ ∧ enc w₁ = enc w₁ ∧ enc w₁ = enc w₂) :=
        fun ⟨_, _, _, _, _, h⟩ => hne h
      rw [if_neg hcond, if_neg hw]
      simp
  · intro sp _ hsp
    have hsp' : ¬ (x₁ = w₀ ∧ y₁ = s₁ ∧ x₂ = w₀ ∧ y₂ = s₂ ∧ sp = enc w₁ ∧ sp = enc w₂) :=
      fun ⟨_, _, _, _, h, _⟩ => hsp h
    rw [if_neg hsp']
  · intro hm; exact (hm (Finset.mem_univ _)).elim

/-- **Warm-Register Reset Factorization on Any Initial Density:**
For ANY initial density `ρ : Density (W × Sys)` (arbitrary old warm state, even entangled with
`Sys` and arbitrary reference `R`), tracing out the orthogonal spent acoustic modes returns
`|w₀⟩⟨w₀| ⊗ Tr_W(ρ)`. -/
theorem warm_reset_density_eq {W Sys Spent : Type}
    [Fintype W] [DecidableEq W] [Fintype Sys] [DecidableEq Sys]
    [Fintype Spent] [DecidableEq Spent]
    (w₀ : W) (enc : W → Spent) (henc : Function.Injective enc)
    (ph : W → ℂ) (hph : ∀ w, ph w * star (ph w) = 1)
    (ρ : Density (W × Sys)) :
    partialTraceSpec
        (warmResetMatrix (Sys := Sys) w₀ enc ph * ρ.matrix *
          (warmResetMatrix (Sys := Sys) w₀ enc ph)ᴴ) =
      (basisState w₀).matrix ⊗ₖ partialTraceLeftMat ρ.matrix := by
  let V := warmResetMatrix (Sys := Sys) w₀ enc ph
  have hlin :
      partialTraceSpec (V * ρ.matrix * Vᴴ) =
      ∑ a : W × Sys, ∑ b : W × Sys, ρ.matrix a b •
        partialTraceSpec (V * basisUnit a b * Vᴴ) := by
    have hdecomp : ρ.matrix = ∑ a : W × Sys, ∑ b : W × Sys, ρ.matrix a b • basisUnit a b := by
      ext i j
      simp only [Matrix.sum_apply, Matrix.smul_apply, basisUnit, smul_eq_mul]
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single j]
        · simp
        · intro b _ hb; simp [Ne.symm hb]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      · intro a _ ha; simp [Ne.symm ha]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    conv_lhs => rw [hdecomp]
    ext ⟨x₁, y₁⟩ ⟨x₂, y₂⟩
    simp only [partialTraceSpec, Matrix.of_apply, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro a _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro b _
    rw [Finset.mul_sum]
  rw [hlin]
  have hterm : ∀ a b : W × Sys,
      partialTraceSpec (V * basisUnit a b * Vᴴ) =
        (if a.1 = b.1 then (1 : ℂ) else 0) • basisUnit (w₀, a.2) (w₀, b.2) := by
    rintro ⟨w₁, s₁⟩ ⟨w₂, s₂⟩
    exact warm_reset_partialTrace_basisUnit w₀ enc henc ph hph w₁ w₂ s₁ s₂
  simp_rw [hterm]
  ext ⟨x₁, y₁⟩ ⟨x₂, y₂⟩
  simp only [Matrix.sum_apply, Matrix.smul_apply, basisUnit, smul_eq_mul,
    Matrix.kroneckerMap_apply, basisState, Density.pure, Matrix.vecMulVec_apply, Pi.star_apply,
    partialTraceLeftMat, Prod.ext_iff, Fintype.sum_prod_type]
  by_cases hx : x₁ = w₀ ∧ x₂ = w₀
  · rcases hx with ⟨rfl, rfl⟩
    simp only [true_and, ite_true, star_one, one_mul]
    apply Finset.sum_congr rfl; intro w _
    rw [Finset.sum_eq_single y₁]
    · rw [Finset.sum_eq_single w]
      · rw [Finset.sum_eq_single y₂]
        · simp
        · intro s₂ _ hs₂; simp [Ne.symm hs₂]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      · intro w' _ hw'; simp [Ne.symm hw']
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    · intro s₁ _ hs₁; simp [Ne.symm hs₁]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  · have hzero : (if x₁ = w₀ then (1 : ℂ) else 0) * star (if x₂ = w₀ then (1 : ℂ) else 0) = 0 := by
      by_cases h1 : x₁ = w₀
      · have h2 : x₂ ≠ w₀ := fun h2 => hx ⟨h1, h2⟩
        simp [h1, h2]
      · simp [h1]
    rw [hzero, zero_mul]
    apply Finset.sum_eq_zero; intro w₁ _
    apply Finset.sum_eq_zero; intro s₁ _
    apply Finset.sum_eq_zero; intro w₂ _
    apply Finset.sum_eq_zero; intro s₂ _
    have hnot : ¬ ((x₁ = w₀ ∧ y₁ = s₁) ∧ x₂ = w₀ ∧ y₂ = s₂) := fun ⟨⟨h1, _⟩, h2, _⟩ => hx ⟨h1, h2⟩
    rw [if_neg hnot]
    simp

/-! ### Section 3: High-Label Symmetry & Universal Bell `hsum` Contraction -/

/-- Exact producer port assignment for site `site : Qubit` (`0` for A, `1` for B) on arbitrary
finite occupation cutoff `Fin (N + 2)`: low inputs `0, 1` pass coherently with flag `0`; all high
inputs `≥ 2` map to the occupied fallback `(site, 1)`. -/
def sitePort (site : Qubit) {N : ℕ} (n : Fin (N + 2)) : Qubit × Qubit :=
  if h : n.val < 2 then (⟨n.val, h⟩, 0) else (site, 1)

/-- Combined two-site physical producer port `(A, B) × (f_A, f_B) : Ports`. -/
def producerPort {N_a N_b : ℕ} (a : Fin (N_a + 2)) (b : Fin (N_b + 2)) : Ports :=
  (((sitePort 0 a).1, (sitePort 1 b).1), ((sitePort 0 a).2, (sitePort 1 b).2))

/-- Exact high-label decoherence relation on `Fin (N + 2)`: low-low pairs remain coherent, while
high labels `≥ 2` survive trace iff equal. -/
def nomRel {N : ℕ} (x y : Fin (N + 2)) : Prop :=
  (x.val < 2 ∧ y.val < 2) ∨ (2 ≤ x.val ∧ x = y)

instance {N : ℕ} (x y : Fin (N + 2)) : Decidable (nomRel x y) := by
  unfold nomRel; infer_instance

/-- Spent-label tag separating coherent low inputs (`none`) from each high occupation `k + 2`
(`some k`). -/
def spentLabel {N : ℕ} (n : Fin (N + 2)) : Option (Fin N) :=
  if h : n.val < 2 then none else some ⟨n.val - 2, by omega⟩

theorem spentLabel_eq_iff_nomRel {N : ℕ} (x y : Fin (N + 2)) :
    spentLabel x = spentLabel y ↔ nomRel x y := by
  unfold spentLabel nomRel
  by_cases hx : x.val < 2 <;> by_cases hy : y.val < 2
  · simp [hx, hy]
  · simp [hx, hy]
  · simp [hx, hy]; omega
  · simp only [dif_neg hx, dif_neg hy, Option.some.injEq, Fin.ext_iff]
    constructor
    · intro h
      exact Or.inr ⟨by omega, by omega⟩
    · rintro (⟨h1, _⟩ | ⟨_, hEq⟩)
      · omega
      · simp [hEq]

/-- Exact physical producer CPTP channel `Fin (N_a + 2) × Fin (N_b + 2) → Ports` (with arbitrary
reference `R` tensored on the left). -/
def producerChannel (R : Type) [Fintype R] [DecidableEq R] (N_a N_b : ℕ) :
    KrausFamily (R × (Fin (N_a + 2) × Fin (N_b + 2))) (Port R)
      (Option (Fin N_a) × Option (Fin N_b)) where
  op l := fun ⟨r', p'⟩ ⟨r, ⟨a, b⟩⟩ =>
    if r' = r ∧ p' = producerPort a b ∧ spentLabel a = l.1 ∧ spentLabel b = l.2 then 1 else 0
  complete := by
    ext ⟨r₁, ⟨a₁, b₁⟩⟩ ⟨r₂, ⟨a₂, b₂⟩⟩
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (spentLabel a₁, spentLabel b₁)]
    · rw [Finset.sum_eq_single (r₁, producerPort a₁ b₁)]
      · by_cases h : r₁ = r₂ ∧ a₁ = a₂ ∧ b₁ = b₂
        · rcases h with ⟨rfl, rfl, rfl⟩; simp
        · have hne : ¬ (r₁ = r₂ ∧ producerPort a₁ b₁ = producerPort a₂ b₂ ∧
              spentLabel a₂ = spentLabel a₁ ∧ spentLabel b₂ = spentLabel b₁) := by
            intro ⟨hr, hp, hsa, hsb⟩
            have ha : a₁ = a₂ := by
              have hna := (spentLabel_eq_iff_nomRel a₁ a₂).mp hsa.symm
              rcases hna with ⟨h1, h2⟩ | ⟨_, hEq⟩
              · have hp1 : (sitePort 0 a₁).1 = (sitePort 0 a₂).1 :=
                  congrArg (fun q : Ports => q.1.1) hp
                simp only [sitePort, dif_pos h1, dif_pos h2, Fin.ext_iff] at hp1
                exact Fin.ext hp1
              · exact hEq
            have hb : b₁ = b₂ := by
              have hnb := (spentLabel_eq_iff_nomRel b₁ b₂).mp hsb.symm
              rcases hnb with ⟨h1, h2⟩ | ⟨_, hEq⟩
              · have hp2 : (sitePort 1 b₁).1 = (sitePort 1 b₂).1 :=
                  congrArg (fun q : Ports => q.1.2) hp
                simp only [sitePort, dif_pos h1, dif_pos h2, Fin.ext_iff] at hp2
                exact Fin.ext hp2
              · exact hEq
            exact h ⟨hr, ha, hb⟩
          have hpne : (r₁, (a₁, b₁)) ≠ (r₂, (a₂, b₂)) := by
            intro heq
            exact h ⟨congrArg Prod.fst heq, congrArg (fun z => z.2.1) heq,
              congrArg (fun z => z.2.2) heq⟩
          rw [if_neg hpne]
          have h1t : (r₁, producerPort a₁ b₁).1 = r₁ ∧
              (r₁, producerPort a₁ b₁).2 = producerPort a₁ b₁ ∧
              spentLabel a₁ = (spentLabel a₁, spentLabel b₁).1 ∧
              spentLabel b₁ = (spentLabel a₁, spentLabel b₁).2 := ⟨rfl, rfl, rfl, rfl⟩
          rw [if_pos h1t, if_neg hne]
          simp
      · intro q _ hq
        have hq' : ¬ (q.1 = r₁ ∧ q.2 = producerPort a₁ b₁ ∧
            spentLabel a₁ = (spentLabel a₁, spentLabel b₁).1 ∧
            spentLabel b₁ = (spentLabel a₁, spentLabel b₁).2) :=
          fun ⟨h1, h2, _, _⟩ => hq (Prod.ext h1 h2)
        rw [if_neg hq']
        simp
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    · intro l _ hl
      apply Finset.sum_eq_zero; intro q _
      have hl' : ¬ (q.1 = r₁ ∧ q.2 = producerPort a₁ b₁ ∧
          spentLabel a₁ = l.1 ∧ spentLabel b₁ = l.2) :=
        fun ⟨_, _, h1, h2⟩ => hl (Prod.ext h1.symm h2.symm)
      rw [if_neg hl']
      simp
    · intro hm; exact (hm (Finset.mem_univ _)).elim

/-- Exact basis-unit action of `producerChannel`: coherent on `nomRel` pairs, zero otherwise. -/
theorem producerChannel_map_basisUnit {R : Type} [Fintype R] [DecidableEq R] (N_a N_b : ℕ)
    (r₁ r₂ : R) (a₁ a₂ : Fin (N_a + 2)) (b₁ b₂ : Fin (N_b + 2)) :
    krausMap (producerChannel R N_a N_b).op (basisUnit (r₁, (a₁, b₁)) (r₂, (a₂, b₂))) =
      if nomRel a₁ a₂ ∧ nomRel b₁ b₂ then
        basisUnit (r₁, producerPort a₁ b₁) (r₂, producerPort a₂ b₂)
      else 0 := by
  ext ⟨x₁, p₁⟩ ⟨x₂, p₂⟩
  unfold krausMap producerChannel
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, basisUnit]
  have hinner : ∀ l : Option (Fin N_a) × Option (Fin N_b),
      (∑ z : R × (Fin (N_a + 2) × Fin (N_b + 2)),
        (∑ u : R × (Fin (N_a + 2) × Fin (N_b + 2)),
          (if x₁ = u.1 ∧ p₁ = producerPort u.2.1 u.2.2 ∧
              spentLabel u.2.1 = l.1 ∧ spentLabel u.2.2 = l.2 then (1 : ℂ) else 0) *
          (if u = (r₁, (a₁, b₁)) ∧ z = (r₂, (a₂, b₂)) then (1 : ℂ) else 0)) *
        star (if x₂ = z.1 ∧ p₂ = producerPort z.2.1 z.2.2 ∧
              spentLabel z.2.1 = l.1 ∧ spentLabel z.2.2 = l.2 then (1 : ℂ) else 0)) =
      if x₁ = r₁ ∧ p₁ = producerPort a₁ b₁ ∧ x₂ = r₂ ∧ p₂ = producerPort a₂ b₂ ∧
          spentLabel a₁ = l.1 ∧ spentLabel b₁ = l.2 ∧
          spentLabel a₂ = l.1 ∧ spentLabel b₂ = l.2 then 1 else 0 := by
    intro l
    rw [Finset.sum_eq_single (r₂, (a₂, b₂))]
    · rw [Finset.sum_eq_single (r₁, (a₁, b₁))]
      · split_ifs <;> simp_all
      · intro u _ hu; simp [hu]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    · intro z _ hz; simp [hz]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  simp_rw [hinner]
  rw [Finset.sum_eq_single (spentLabel a₁, spentLabel b₁)]
  · by_cases hnom : nomRel a₁ a₂ ∧ nomRel b₁ b₂
    · have hsa := (spentLabel_eq_iff_nomRel a₁ a₂).mpr hnom.1
      have hsb := (spentLabel_eq_iff_nomRel b₁ b₂).mpr hnom.2
      rw [if_pos hnom]
      simp only [hsa.symm, hsb.symm, and_self, and_true, basisUnit]
      by_cases hp : x₁ = r₁ ∧ p₁ = producerPort a₁ b₁ ∧ x₂ = r₂ ∧ p₂ = producerPort a₂ b₂
      · rcases hp with ⟨rfl, rfl, rfl, rfl⟩; simp
      · have hne : ¬ ((x₁, p₁) = (r₁, producerPort a₁ b₁) ∧ (x₂, p₂) = (r₂, producerPort a₂ b₂)) := by
          rintro ⟨h1, h2⟩
          exact hp ⟨congrArg Prod.fst h1, congrArg Prod.snd h1, congrArg Prod.fst h2, congrArg Prod.snd h2⟩
        rw [if_neg hp, if_neg hne]
    · have hne : ¬ (spentLabel a₂ = spentLabel a₁ ∧ spentLabel b₂ = spentLabel b₁) := by
        intro ⟨h1, h2⟩
        exact hnom ⟨(spentLabel_eq_iff_nomRel a₁ a₂).mp h1.symm,
          (spentLabel_eq_iff_nomRel b₁ b₂).mp h2.symm⟩
      rw [if_neg hnom]
      simp only [Matrix.zero_apply]
      split_ifs with hc
      · exfalso; exact hne ⟨hc.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2⟩
      · rfl
  · intro l _ hl
    have : ¬ (x₁ = r₁ ∧ p₁ = producerPort a₁ b₁ ∧ x₂ = r₂ ∧ p₂ = producerPort a₂ b₂ ∧
        spentLabel a₁ = l.1 ∧ spentLabel b₁ = l.2 ∧ spentLabel a₂ = l.1 ∧ spentLabel b₂ = l.2) :=
      fun ⟨_, _, _, _, h1, h2, _, _⟩ => hl (Prod.ext h1.symm h2.symm)
    simp [this]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

/-- **Universal Bell `hsum` Contraction Theorem (`producer_bell_hsum_from_units`):**
If `B_unit` agrees on every producer basis matrix unit with the delivered Bell output of
`producerChannel` (as verified across all `16 × 16 = 256` representative pairs covering low-low,
low-high, equal-high, and distinct-high labels), then contracting with ANY initial density `ρ₀`
produces `appendIdeal (blocks (test R) ((producerChannel R N_a N_b).apply ρ₀))` identically! -/
theorem producer_bell_hsum_from_units {R : Type} [Fintype R] [DecidableEq R] (N_a N_b : ℕ)
    (ρ₀ : Density (R × (Fin (N_a + 2) × Fin (N_b + 2))))
    (B_unit : (R × (Fin (N_a + 2) × Fin (N_b + 2))) →
      (R × (Fin (N_a + 2) × Fin (N_b + 2))) → CQ Delivered (Port R))
    (hB : ∀ k₁ k₂ o,
      B_unit k₁ k₂ o =
        if nomRel k₁.2.1 k₂.2.1 ∧ nomRel k₁.2.2 k₂.2.2 then
          appendIdeal (deliver (test R)
            (basisUnit (k₁.1, producerPort k₁.2.1 k₁.2.2) (k₂.1, producerPort k₂.2.1 k₂.2.2))) o
        else 0) :
    ∀ o : Delivered,
      ∑ k₁, ∑ k₂, ρ₀.matrix k₁ k₂ • B_unit k₁ k₂ o =
        appendIdeal (blocks (test R) ((producerChannel R N_a N_b).apply ρ₀)) o := by
  intro ⟨c, y⟩
  simp only [hB, appendIdeal]
  by_cases hy : y = decide (c ∈ completedRecords)
  · subst hy
    simp only [ite_true]
    have hblk : blocks (test R) ((producerChannel R N_a N_b).apply ρ₀) c =
        deliver (test R) (krausMap (producerChannel R N_a N_b).op ρ₀.matrix) c := rfl
    rw [hblk, deliver_eq_sum_basisUnits (test R) (producerChannel R N_a N_b) ρ₀.matrix c]
    apply Finset.sum_congr rfl; intro k₁ _
    apply Finset.sum_congr rfl; intro k₂ _
    congr 1
    rw [producerChannel_map_basisUnit]
    split_ifs with h
    · rfl
    · simp [deliver, Instrument.branch, krausMap]
  · simp [hy]

/-- **Explicit Output Flag Projector on `Port R` (`appendIdeal_deliver_test_entry`):**
For ANY matrix `X : CMatrix (Port R) (Port R)` and ANY outcome `(c, y) : Delivered`,
`appendIdeal (deliver (test R) X) (c, y)` vanishes unless `y = decide (c ∈ completedRecords)` AND
BOTH output flag coordinates `fl₁, fl₂` equal `c.2` (the exact `|flags(c)⟩⟨flags(c)|` projector!). -/
theorem appendIdeal_deliver_test_entry {R : Type} [Fintype R] [DecidableEq R]
    (X : CMatrix (Port R) (Port R)) (c : Fine) (y : Bool)
    (r₁ r₂ : R) (cd₁ cd₂ : AB) (fl₁ fl₂ : Flags) :
    appendIdeal (deliver (test R) X) (c, y) (r₁, (cd₁, fl₁)) (r₂, (cd₂, fl₂)) =
      if y = decide (c ∈ completedRecords) ∧ fl₁ = c.2 ∧ fl₂ = c.2 then
        ∑ ab₁ : AB, ∑ ab₂ : AB,
          privateBankParityKraus c.1 cd₁ ab₁ * X (r₁, (ab₁, c.2)) (r₂, (ab₂, c.2)) *
            star (privateBankParityKraus c.1 cd₂ ab₂)
      else 0 := by
  unfold appendIdeal
  by_cases hy : y = decide (c ∈ completedRecords)
  · simp only [hy, true_and, ite_true]
    unfold deliver Instrument.branch krausMap test Instrument.withReference simple
      fineInstrument fineOp
    simp only [Fintype.sum_unique, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.kroneckerMap_apply, Matrix.one_apply, basisState, Density.pure, Matrix.vecMulVec_apply]
    by_cases hfl : fl₁ = c.2 ∧ fl₂ = c.2
    · rcases hfl with ⟨rfl, rfl⟩
      simp only [true_and, ite_true]
      dsimp only
      rw [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single r₂]
      · rw [Fintype.sum_prod_type, Finset.sum_comm]
        rw [Finset.sum_eq_single c.2]
        · have hleft : ∀ ab₂ : AB,
              (∑ x : Port R,
                (if r₁ = x.1 then (1 : ℂ) else 0) *
                  (privateBankParityKraus c.1 cd₁ x.2.1 *
                    star (if x.2.2 = c.2 then (1 : ℂ) else 0)) *
                  X x (r₂, (ab₂, c.2))) =
              ∑ ab₁ : AB, privateBankParityKraus c.1 cd₁ ab₁ * X (r₁, (ab₁, c.2)) (r₂, (ab₂, c.2)) := by
            intro ab₂
            rw [Fintype.sum_prod_type, Finset.sum_eq_single r₁]
            · rw [Fintype.sum_prod_type]
              apply Finset.sum_congr rfl; intro ab₁ _
              rw [Finset.sum_eq_single c.2]
              · simp
              · intro f₁ _ hf₁; simp [hf₁]
              · intro hm; exact (hm (Finset.mem_univ _)).elim
            · intro x _ hx; simp [Ne.symm hx]
            · intro hm; exact (hm (Finset.mem_univ _)).elim
          simp only [Pi.star_apply, ite_true, one_mul, star_one, mul_one, hleft, Finset.sum_mul]
          rw [Finset.sum_comm]
        · intro f₂ _ hf₂; simp [hf₂]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      · intro x₂ _ hx₂; simp [Ne.symm hx₂]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    · rw [if_neg hfl]
      apply Finset.sum_eq_zero; intro x₂ _
      by_cases hf1 : fl₁ = c.2
      · have hf2 : fl₂ ≠ c.2 := fun h2 => hfl ⟨hf1, h2⟩
        simp [hf2]
      · simp [hf1]
  · simp [hy]

/-! ### Section 4: Universal Bare `hsum` Contraction & `WholeRadiationChart.last_marginal` -/

/-- **Universal Bare `hsum` Contraction (`bare_hsum_from_frame_units`):**
For ANY bare cut frame `A : Frame I Marked` (`WholeRadiationChart.{initial, signal, pair, diary}`),
ANY finite source channel `Ψ : KrausFamily I₀ I L`, and ANY initial density `ρ₀ : Density I₀`, if
the verified basis-unit partial trace `T_unit a b` equals `A.V * Ψ(E_{a,b}) * A.Vᴴ`, then the
density contraction equals `(A.push (Ψ.apply ρ₀)).matrix` identically. -/
theorem bare_hsum_from_frame_units {I₀ I Marked L : Type}
    [Fintype I₀] [DecidableEq I₀] [Fintype I] [DecidableEq I]
    [Fintype Marked] [DecidableEq Marked] [Fintype L]
    (A : Frame I Marked) (Ψ : KrausFamily I₀ I L) (ρ₀ : Density I₀)
    (T_unit : I₀ → I₀ → CMatrix Marked Marked)
    (hT : ∀ a b, T_unit a b = A.V * krausMap Ψ.op (basisUnit a b) * A.Vᴴ) :
    ∑ a : I₀, ∑ b : I₀, ρ₀.matrix a b • T_unit a b = (A.push (Ψ.apply ρ₀)).matrix := by
  have hΦ : (A.push (Ψ.apply ρ₀)).matrix =
      krausMap (compKraus Ψ (frameKraus A)).op ρ₀.matrix := by
    rw [← frameKraus_apply, ← compKraus_apply]; rfl
  rw [hΦ, krausMap_eq_sum_basisUnits]
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro b _
  congr 1
  rw [compKraus_map, frameKraus_map, hT a b]

/-- **Late Bare Cut (`j = 44`) `WholeRadiationChart.diary` + `last_marginal` Contraction:**
When the final D bare cut traces out the untouched Bell reference `ref` on
`WholeRadiationChart.joint τ φ` and pushes the retained `(Flags × Qubit) × Qubit` coordinates
through `WholeRadiationChart.diary n`, the resulting contracted matrix equals
`((diary n).push ((τ.tensor φ).tensor (bellDensity Qubit).marginalRight)).matrix` identically. -/
theorem bare_last_cut_joint_hsum (n : ℕ) (τ : Density Flags) (φ : Density Qubit)
    (T_unit : (Diary × Qubit) → (Diary × Qubit) → CMatrix (Late n) (Late n))
    (hT : ∀ a b : Diary × Qubit,
      T_unit a b =
        (diary n).V * partialTraceSpec (basisUnit a b) * (diary n).Vᴴ) :
    ∑ a : Diary × Qubit, ∑ b : Diary × Qubit,
        (WholeRadiationChart.joint τ φ).matrix a b • T_unit a b =
      ((diary n).push ((τ.tensor φ).tensor (bellDensity Qubit).marginalRight)).matrix := by
  have hmarg :
      ((diary n).push ((τ.tensor φ).tensor (bellDensity Qubit).marginalRight)).matrix =
        ((diary n).push (WholeRadiationChart.joint τ φ).marginalRight).matrix := by
    rw [WholeRadiationChart.last_marginal]
  rw [hmarg]
  have hres := bare_hsum_from_frame_units (diary n)
    (partialTraceRightKraus Diary Qubit) (WholeRadiationChart.joint τ φ) T_unit (by
      intro a b
      rw [partialTraceRightKraus_map]
      exact hT a b)
  simpa [partialTraceRightKraus_apply] using hres

end SixBirdsBH.Closure.Smoothness.ExecutedReplay
