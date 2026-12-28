import SixBirdsBH.Closure.Smoothness.ExecutedReplayApplication

/-!
# Addendum 3 A3.4-RR.1 — Row-Interval Chronological Word Interpreter (`ExecutedReplayWord`)

Closes the row-interval chronological word interpretation and occurrence-binding requirements:

1. **Nonidentity Issued Operands:** Concrete `Issued p U V` constructors directly from `Issued.spin`
   with ACTUAL nonidentity ideal unitaries `V`:
   - `issued_orbitalShift`: generator `1 - siteSwapMat arm` at area `-π/2` → `siteSwapMat arm ≠ 1`,
     sending `|0⟩ ↦ |1⟩` for `arm = false` (`("I-W", -1)` at preflight row 1), explicitly rejecting
     the identity-ideal `Issued p U 1` interpretation (`orbitalShift_density_ne`).
   - `issued_taggedExchange`: generator `TaggedRadiationContact.drive (source n f) (memory n)` at
     area `-π/2` → `OccupiedContact.fire (drive ...) ≠ 1`, swapping `source ↔ memory` with
     `[calibratedRow, propCrossing]` occurrence-bound entries.
   - `issued_centralGate`: controlled single-wire gates on `centralOrbital`.
   - `issued_idle_identity`: genuine zero-area `compensated identity` (`V = 1`) reserved strictly
     for `idle` rows.
2. **Restricted Legal Zero-Charge Moves (`LegalMove`):** Permits ONLY `fairCoin` (`fairBitKraus`),
   `rememberSeal` (`remember f`), `sealCoin` (`frameKraus (equivFrame e)` followed by
   `partialTraceRightKraus` and `remember f`, matching 1-row `seal` / `r.rule == "history"`),
   `discardRight` (`partialTraceRightKraus`), and `reindex` (`equivFrame e`) — zero arbitrary
   `KrausFamily` or `cleanEq` escape hatches.
3. **Disjoint Consecutive Row-Interval Word (`WordStep p lo hi`, `Word p lo hi`):**
   Every step consumes a strictly nonempty half-open physical row interval `[lo, hi)` (`lo < hi`)
   and binds every `NormalPriceEntry` to `lo ≤ e.rowIndex < hi`, preventing double-counting (such
   as row 2672 `spin(central, I-X)` inside the 5-row `selector [lo, lo+5)`) and preventing
   normal-price occurrence reassignment. `Word.append` constructs structural word splits (`[a, b)` +
   `[b, d)` → `[a, d)`), preserving exact intermediate reached densities `ω` without composite-channel
   ambiguity.
4. **First Discriminating Checkpoint (`A3.4-RR.1`):**
   - `checkpoint_row1_orbitalShift` + `checkpoint_row1_channel_and_nonidentity`
   - `checkpoint_tagged_write_take`
   - `checkpoint_selector_interval`
-/

noncomputable section
open scoped Matrix Kronecker Matrix.Norms.L2Operator BigOperators Real
namespace SixBirdsBH.Closure.Smoothness.ExecutedReplay
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Instruments
open SixBirdsBH.Closure.Smoothness CompleteSuffix CalibratedCommands JointWordErrors
  NormalRecordPrices ReadoutReplacements CalibratedPulses CompletedFlaggedBell
  GroupedBellRecords WholeRadiationChart Executed LaboratoryFrame LaboratoryExchange
  OccupiedNativeInlet OccupiedContact TaggedRadiationContact

set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1700000

/-! ### Section 1: Concrete Nonidentity Issued Operands -/

private theorem local_prod_iso {R I : Type} [Fintype R] [DecidableEq R]
    [Fintype I] [DecidableEq I] {M : CMatrix I I} (hM : M ∈ Matrix.unitaryGroup I ℂ) :
    IsEncoding ((1 : CMatrix R R) ⊗ₖ M) :=
  local_product_isometry _ _ (by simp [IsEncoding]) (Matrix.mem_unitaryGroup_iff'.mp hM)

/-- Exact identification `SpectralContact.run A 0 (-π/2) = OccupiedContact.fire A`. -/
theorem spectralContact_run_eq_fire {J : Type} [Fintype J] [DecidableEq J] (A : CMatrix J J) :
    SpectralContact.run A 0 (-π / 2) = OccupiedContact.fire A := by
  unfold SpectralContact.run OccupiedContact.fire OccupiedContact.rate
  simp only [Complex.ofReal_zero, zero_smul, zero_add]
  congr 1
  have hcast : ((-π / 2 : ℝ) : ℂ) = -(π : ℂ) / 2 := by push_cast; ring
  rw [hcast]

/-- **Preflight & Routing Orbital Shift (`("I-W", ±1)`):**
Concrete `Issued` pulse with ACTUAL nonidentity ideal unitary `siteSwapMat arm`, derived
directly from `Issued.spin` and `siteSwapMat_from_spin`. -/
theorem issued_orbitalShift (p : Accuracy) (arm : Bool) (u : ℝ)
    (hu : |u - (-π / 2)| ≤ radius p (1 - siteSwapMat arm)
      (one_sub_hermitian (siteSwapMat_hermitian arm)) (-π / 2)) :
    Issued p (SpectralContact.run (1 - siteSwapMat arm) 0 u) (siteSwapMat arm) := by
  have h := Issued.spin (p := p) (1 - siteSwapMat arm)
    (one_sub_hermitian (siteSwapMat_hermitian arm)) (-π / 2) u hu
  rwa [siteSwapMat_from_spin arm] at h

/-- On the negative arm (`arm = false`, `("I-W", -1)`), `siteSwapMat false` maps `|0⟩ ↦ |1⟩`. -/
theorem orbitalShift_neg_ket_zero :
    siteSwapMat false *ᵥ OccupiedContact.ket (0 : Orbital) = OccupiedContact.ket (1 : Orbital) := by
  ext o
  simp only [Matrix.mulVec, dotProduct, siteSwapMat, equivFrame, basisEncoding,
    siteSwapEquiv, Equiv.coe_fn_mk, OccupiedContact.ket, Pi.single_apply]
  rw [Finset.sum_eq_single (0 : Orbital)]
  · fin_cases o <;> simp [siteSwap]
  · intro j _ hj; simp [hj]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

/-- On the positive arm (`arm = true`, `("I-W", +1)`), `siteSwapMat true` maps `|0⟩ ↦ |2⟩`. -/
theorem orbitalShift_pos_ket_zero :
    siteSwapMat true *ᵥ OccupiedContact.ket (0 : Orbital) = OccupiedContact.ket (2 : Orbital) := by
  ext o
  simp only [Matrix.mulVec, dotProduct, siteSwapMat, equivFrame, basisEncoding,
    siteSwapEquiv, Equiv.coe_fn_mk, OccupiedContact.ket, Pi.single_apply]
  rw [Finset.sum_eq_single (0 : Orbital)]
  · fin_cases o <;> simp [siteSwap]
  · intro j _ hj; simp [hj]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

/-- **Nonidentity witness (B-1R):** Neither orbital shift equals the identity matrix. -/
theorem orbitalShift_ne_one (arm : Bool) : siteSwapMat arm ≠ (1 : CMatrix Orbital Orbital) := by
  intro h
  have h00 := congrFun (congrFun h (0 : Orbital)) (0 : Orbital)
  cases arm <;> simp [siteSwapMat, equivFrame, basisEncoding, siteSwapEquiv, siteSwap] at h00

/-- **Density-level discrimination (B-1R):** Applying `issued_orbitalShift` (`("I-W", -1)`) to the
central orbital basis state `|0⟩⟨0|` produces `|1⟩⟨1| ≠ |0⟩⟨0|`, so NO identity-ideal constructor
`Issued p U 1` (which satisfies `changed d ρ = ρ` by `changed_one`) can realize row 1. -/
theorem orbitalShift_density_ne (p : Accuracy) (u : ℝ)
    (hu : |u - (-π / 2)| ≤ radius p (1 - siteSwapMat false)
      (one_sub_hermitian (siteSwapMat_hermitian false)) (-π / 2)) :
    changed (issued_orbitalShift p false u hu) ((basisState (0 : Unit)).tensor (basisState (0 : Orbital))) ≠
      (basisState (0 : Unit)).tensor (basisState (0 : Orbital)) := by
  intro heq
  have hm := congrArg (fun d : Density (Unit × Orbital) => d.matrix ((), (0 : Orbital)) ((), (0 : Orbital))) heq
  simp only [changed_eq_encode, Density.tensor, basisState, Density.pure, Matrix.kroneckerMap_apply,
    Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Matrix.vecMulVec_apply,
    siteSwapMat, equivFrame, basisEncoding, siteSwapEquiv, Equiv.coe_fn_mk,
    Fintype.sum_prod_type, Fintype.sum_unique, Fin.sum_univ_three, siteSwap] at hm
  simp at hm

/-- **Tagged Exchange (`write`/`take`):** Concrete `Issued` pulse with ACTUAL nonidentity ideal
unitary `OccupiedContact.fire (TaggedRadiationContact.drive (source n f) (memory n))`. -/
theorem issued_taggedExchange (p : Accuracy) (n : ℕ) (f : Qubit) (u : ℝ)
    (hu : |u - (-π / 2)| ≤ radius p (TaggedRadiationContact.drive (source n f) (memory n))
      (TaggedRadiationContact.selfAdj (source n f) (memory n)) (-π / 2)) :
    Issued p
      (SpectralContact.run (TaggedRadiationContact.drive (source n f) (memory n)) 0 u)
      (OccupiedContact.fire (TaggedRadiationContact.drive (source n f) (memory n))) := by
  have h := Issued.spin (p := p) (TaggedRadiationContact.drive (source n f) (memory n))
    (TaggedRadiationContact.selfAdj (source n f) (memory n)) (-π / 2) u hu
  rwa [spectralContact_run_eq_fire] at h

/-- **Nonidentity witness (B-1R):** Tagged exchange `fire (drive (source n f) (memory n))` is
strictly nonidentity (it maps the `source` frame onto `-i • memory`, which is orthogonal to `source`). -/
theorem taggedExchange_ne_one (n : ℕ) (f : Qubit) :
    OccupiedContact.fire (TaggedRadiationContact.drive (source n f) (memory n)) ≠
      (1 : CMatrix (Stock n) (Stock n)) := by
  intro h
  have hp := TaggedRadiationContact.pulse (source n f) (memory n) (TaggedRadiationContact.disjoint n f)
  rw [h, Matrix.one_mul] at hp
  have hmul : (source n f).Vᴴ * (source n f).V = (source n f).Vᴴ * (-Complex.I • (memory n).V) :=
    congrArg ((source n f).Vᴴ * ·) hp
  rw [(source n f).iso, Matrix.mul_smul, TaggedRadiationContact.disjoint n f, smul_zero] at hmul
  have h00 := congrFun (congrFun hmul (0 : Qubit)) (0 : Qubit)
  simp at h00

/-- Exact clean action of `issued_taggedExchange` in BOTH directions (`source → memory` for `write`,
`memory → source` for `take`), retaining arbitrary untouched reference/rest `R`. -/
theorem taggedExchange_swaps_source_memory {R : Type} [Fintype R] [DecidableEq R]
    (p : Accuracy) (n : ℕ) (f : Qubit) (u : ℝ)
    (hu : |u - (-π / 2)| ≤ radius p (TaggedRadiationContact.drive (source n f) (memory n))
      (TaggedRadiationContact.selfAdj (source n f) (memory n)) (-π / 2))
    (ρ : Density (R × Qubit)) :
    changed (issued_taggedExchange p n f u hu)
        (ρ.encode ((1 : CMatrix R R) ⊗ₖ (source n f).V)
          (local_product_isometry _ _ (by simp [IsEncoding]) (source n f).iso)) =
      ρ.encode ((1 : CMatrix R R) ⊗ₖ (memory n).V)
        (local_product_isometry _ _ (by simp [IsEncoding]) (memory n).iso) ∧
    changed (issued_taggedExchange p n f u hu)
        (ρ.encode ((1 : CMatrix R R) ⊗ₖ (memory n).V)
          (local_product_isometry _ _ (by simp [IsEncoding]) (memory n).iso)) =
      ρ.encode ((1 : CMatrix R R) ⊗ₖ (source n f).V)
        (local_product_isometry _ _ (by simp [IsEncoding]) (source n f).iso) := by
  have hb := TaggedRadiationContact.both (R := R) n f ρ.matrix
  constructor
  · apply density_eq_of_matrix_eq
    simpa [changed_eq_encode, Density.encode] using hb.1
  · apply density_eq_of_matrix_eq
    simpa [changed_eq_encode, Density.encode] using hb.2

/-- Controlled single-wire central gate `Issued` constructor on `centralOrbital`. -/
theorem issued_centralGate (p : Accuracy) {I : Type} [Fintype I] [DecidableEq I]
    (A : CMatrix I I) (hA : A.IsHermitian) (t u : ℝ) (hu : |u - t| ≤ radius p A hA t) :
    Issued p
      (Matrix.blockDiagonal fun o : Orbital => if o ∈ centralOrbital then SpectralContact.run A 0 u else 1)
      (Matrix.blockDiagonal fun o : Orbital => if o ∈ centralOrbital then SpectralContact.run A 0 t else 1) :=
  Issued.control centralOrbital (Issued.spin A hA t u hu)

/-- Genuine zero-area `compensated identity` (`V = 1`) reserved exclusively for `idle` rows. -/
theorem issued_idle_identity (p : Accuracy) {I : Type} [Fintype I] [DecidableEq I]
    (u : ℝ) (hu : |u - 0| ≤ radius p (0 : CMatrix I I) Matrix.isHermitian_zero 0) :
    Issued p (SpectralContact.run (0 : CMatrix I I) 0 u) (1 : CMatrix I I) := by
  have h := Issued.spin (p := p) (0 : CMatrix I I) Matrix.isHermitian_zero 0 u hu
  have h1 : SpectralContact.run (0 : CMatrix I I) 0 0 = (1 : CMatrix I I) := by
    simp [SpectralContact.run]
  rwa [h1] at h

/-- Single-wire spin-oscillator carrier paired with its 3-state orbital index. -/
abbrev AcousticOrbSpace := (Qubit × Option AcousticControls.Level) × Orbital

/-- Actual central-orbital-controlled acoustic pulse (`P_0 ⊗ run + (1 - P_0) ⊗ I`). -/
def centralAcousticActual (p : Accuracy) (v : AcousticControls.Level → ℝ)
    (ang : Fin (count p v) → ℝ) : CMatrix AcousticOrbSpace AcousticOrbSpace :=
  Matrix.blockDiagonal fun o : Orbital =>
    if o ∈ centralOrbital then includeVac (AcousticWord.run (axes p v) ang) else 1

/-- Ideal central-orbital-controlled acoustic pulse (`P_0 ⊗ aim + (1 - P_0) ⊗ I`). -/
def centralAcousticIdeal (v : AcousticControls.Level → ℝ) :
    CMatrix AcousticOrbSpace AcousticOrbSpace :=
  Matrix.blockDiagonal fun o : Orbital =>
    if o ∈ centralOrbital then includeVac (AcousticWord.aim v) else 1

/-- **Central-Orbital-Controlled Acoustic Contact (`Issued.control` + `Issued.sound`):**
Acts by `includeVac (AcousticWord.aim v)` ONLY when the addressed orbital is central (`o = 0`),
and acts strictly as the identity on both inactive orbitals (`o = 1, 2`). -/
theorem issued_centralAcoustic (p : Accuracy) (v : AcousticControls.Level → ℝ)
    (ang : Fin (count p v) → ℝ) (hang : ‖ang - angles p v‖ < width p v) :
    Issued p (centralAcousticActual p v ang) (centralAcousticIdeal v) :=
  Issued.control centralOrbital (Issued.sound v ang hang)

/-! ### Section 2: Restricted Legal Zero-Charge Moves (`LegalMove`) -/

/-- Restricted zero-charge legal moves permitted in the matched-readout schedule: ONLY
- `fairCoin`: fresh private fair coin tensor `fairBitKraus` (`op='twirl', rule='move'`),
- `rememberSeal`: classical diagonal flag recording `remember f`,
- `sealCoin`: reindex private coin to the right via `equivFrame e`, trace it out via
  `partialTraceRightKraus`, and record classical flag via `remember f` (`op='seal', rule='history'`),
- `discardRight`: tracing out a private/inert right register `partialTraceRightKraus`,
- `reindex`: ordered-factor basis equivalence `frameKraus (equivFrame e)`.
NO arbitrary `KrausFamily` or `cleanEq` escape hatch is permitted. -/
inductive LegalMove :
    {I J L : Type} → [Fintype I] → [DecidableEq I] → [Fintype J] → [DecidableEq J] →
    [Fintype L] → Type 1
  | fairCoin {I : Type} [Fintype I] [DecidableEq I] :
      LegalMove (I := I) (J := I × Qubit) (L := Qubit)
  | rememberSeal {I : Type} [Fintype I] [DecidableEq I] (f : I → Qubit) :
      LegalMove (I := I) (J := I × Qubit) (L := Qubit)
  | sealCoin {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
      (e : I ≃ A × Qubit) (f : A → Qubit) :
      LegalMove (I := I) (J := A × Qubit) (L := (Unit × Qubit) × Qubit)
  | discardRight {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] :
      LegalMove (I := A × B) (J := A) (L := B)
  | reindex {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] (e : I ≃ J) :
      LegalMove (I := I) (J := J) (L := Unit)

def LegalMove.toKraus {I J L : Type} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [Fintype L]
    (m : LegalMove (I := I) (J := J) (L := L)) : KrausFamily I J L := by
  cases m with
  | fairCoin => exact fairBitKraus _
  | rememberSeal f => exact remember f
  | sealCoin e f =>
      exact compKraus (compKraus (frameKraus (equivFrame e)) (partialTraceRightKraus _ Qubit))
        (remember f)
  | discardRight => exact partialTraceRightKraus _ _
  | reindex e => exact frameKraus (equivFrame e)

/-- Exact 1-row `seal` (`r.rule == "history"`) action: reindexing the private coin to the rightmost
slot, tracing it out via `partialTraceRightKraus`, and recording the history flag via `remember f`. -/
theorem LegalMove.sealCoin_apply_eq {I A : Type} [Fintype I] [DecidableEq I]
    [Fintype A] [DecidableEq A] (e : I ≃ A × Qubit) (f : A → Qubit) (ρ : Density I) :
    (LegalMove.sealCoin e f).toKraus.apply ρ =
      (remember f).apply ((partialTraceRightKraus A Qubit).apply ((equivFrame e).push ρ)) := by
  change (compKraus (compKraus (frameKraus (equivFrame e)) (partialTraceRightKraus A Qubit))
      (remember f)).apply ρ =
    (remember f).apply ((partialTraceRightKraus A Qubit).apply ((equivFrame e).push ρ))
  rw [compKraus_apply, compKraus_apply, frameKraus_apply]

/-! ### Section 3: Row-Interval Indexed `WordStep` & `Word` (Disjoint Partition + Occurrence Binding) -/

/-- Single audited step consuming the exact half-open physical row interval `[lo, hi)` (`lo < hi`)
of the matched-readout schedule. Every primitive step carries its ACTUAL nonidentity `Issued p U V`
(except genuine `idleContact`), every composite macro step consumes its exact disjoint consecutive
row interval (`selector`: 5 rows `[lo, lo+5)`, `receive`: 2 rows `[lo, lo+2)`, `physDetachHandoff`:
2 rows `[lo, lo+2)`, `physCZ`: 33 rows, `physCX`: 47 rows, `physTransfer`: 141 rows, `physTwirlSeal`:
35 rows), and every `NormalPriceEntry` is bound to `e.rowIndex = lo ∈ [lo, hi)`. -/
inductive WordStep (p : Accuracy) :
    ℕ → ℕ → {I J : Type} → [Fintype I] → [DecidableEq I] → [Fintype J] → [DecidableEq J] →
    Density I → Density J → ℕ → List NormalPriceEntry → Type 1
  | field {I L : Type} [Fintype I] [DecidableEq I] [Fintype L]
      (lo : ℕ) (ρ : Density I) (E : KrausFamily I I L) (e : NormalPriceEntry)
      (hprim : e.category.isPrimitive) (hrow : e.rowIndex = lo)
      (h : normal (E.apply ρ) ρ e.price) :
      WordStep p lo (lo + 1) ρ ρ 0 [e]
  | legalMove {I J L : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype L]
      (lo : ℕ) (ρ : Density I) (m : LegalMove (I := I) (J := J) (L := L)) :
      WordStep p lo (lo + 1) ρ (m.toKraus.apply ρ) 0 []
  | blank {I : Type} [Fintype I] [DecidableEq I] (lo : ℕ) (ρ : Density I) :
      WordStep p lo (lo + 1) ρ (ρ.tensor (basisState (0 : Qubit))) 1 []
  | orbitalShift {R J : Type} [Fintype R] [DecidableEq R] [Fintype J] [DecidableEq J]
      (lo : ℕ) (arm : Bool) (u : ℝ)
      (hu : |u - (-π / 2)| ≤ radius p (1 - siteSwapMat arm)
        (one_sub_hermitian (siteSwapMat_hermitian arm)) (-π / 2))
      (ρ : Density (R × Orbital)) (A : Frame (R × Orbital) J) :
      WordStep p lo (lo + 1) (A.push ρ) (A.push (changed (issued_orbitalShift p arm u hu) ρ)) 1 []
  | deployedGate {R I J : Type} [Fintype R] [DecidableEq R] [Fintype I] [DecidableEq I]
      [Fintype J] [DecidableEq J]
      (lo : ℕ) {U V : CMatrix I I} (d : Issued p U V) (hne : V ≠ 1)
      (ρ : Density (R × I)) (A : Frame (R × I) J) :
      WordStep p lo (lo + 1) (A.push ρ) (A.push (changed d ρ)) 1 []
  | taggedContact {R J L : Type} [Fintype R] [DecidableEq R]
      [Fintype J] [DecidableEq J] [Fintype L]
      (lo : ℕ) (n : ℕ) (f : Qubit) (u : ℝ)
      (hu : |u - (-π / 2)| ≤ radius p (TaggedRadiationContact.drive (source n f) (memory n))
        (TaggedRadiationContact.selfAdj (source n f) (memory n)) (-π / 2))
      (ρ : Density (R × Stock n)) (A : Frame (R × Stock n) J)
      (E : KrausFamily J J L) (e_cal e_prop : NormalPriceEntry)
      (hcal : e_cal.category = .calibratedRow) (hprop : e_prop.category = .propCrossing)
      (hrow1 : e_cal.rowIndex = lo) (hrow2 : e_prop.rowIndex = lo)
      (h : normal (E.apply (A.push ρ)) (A.push (labState (issued_taggedExchange p n f u hu) ρ))
        (e_cal.price + e_prop.price)) :
      WordStep p lo (lo + 1) (A.push ρ) (A.push (changed (issued_taggedExchange p n f u hu) ρ))
        1 [e_cal, e_prop]
  | idleContact {R I J L : Type} [Fintype R] [DecidableEq R] [Fintype I] [DecidableEq I]
      [Fintype J] [DecidableEq J] [Fintype L]
      (lo : ℕ) (u : ℝ)
      (hu : |u - 0| ≤ radius p (0 : CMatrix I I) Matrix.isHermitian_zero 0)
      (ρ : Density (R × I)) (A : Frame (R × I) J)
      (E : KrausFamily J J L) (e : NormalPriceEntry)
      (hcat : e.category = .otherField) (hrow : e.rowIndex = lo)
      (h : normal (E.apply (A.push ρ)) (A.push (labState (issued_idle_identity p u hu) ρ)) e.price) :
      WordStep p lo (lo + 1) (A.push ρ) (A.push (changed (issued_idle_identity p u hu) ρ)) 1 [e]
  | acousticReset {R J L : Type} [Fintype R] [DecidableEq R]
      [Fintype J] [DecidableEq J] [Fintype L]
      (lo : ℕ) (v : AcousticControls.Level → ℝ) (ang : Fin (count p v) → ℝ)
      (hang : ‖ang - angles p v‖ < width p v)
      (ρ : Density (R × AcousticOrbSpace))
      (A : Frame (R × AcousticOrbSpace) J)
      (E : KrausFamily J J L)
      (e : NormalPriceEntry) (he : e.category = .heldContact) (hrow : e.rowIndex = lo)
      (hfield : normal (E.apply (A.push ρ)) (A.push (labState (issued_centralAcoustic p v ang hang) ρ)) e.price) :
      WordStep p lo (lo + 1) (A.push ρ) (A.push (changed (issued_centralAcoustic p v ang hang) ρ)) 1 [e]
  | selector {l : Lab} {R J L : Type}
      [Fintype R] [DecidableEq R] [Fintype J] [DecidableEq J] [Fintype L]
      (lo : ℕ) (ρ : Density (R × SelectorCarrier l)) (D : Frame (R × SelectorCarrier l) J)
      (E : KrausFamily J J L) (v₀ v₁ : SelectorCarrier l → ℤ)
      (hv₀ : ∀ x, x.2 ∈ centralOrbital → v₀ x = 0) (hv₁ : ∀ x, x.2 ∈ centralOrbital → v₁ x = 0)
      (s₀ s₁ u_X : ℝ) (d₀ : Issued p (SpectralContact.run (energyRow v₀) 0 (signed l.χ s₀)) 1)
      (d₁ : Issued p (SpectralContact.run (energyRow v₁) 0 (signed l.χ s₁)) 1)
      (hu_X : |u_X - (-π / 2)| ≤ radius p (1 - PeriodMatchedSelector.X)
        (one_sub_hermitian PhysicalProcessor.hermitians.2.1) (-π / 2))
      (hs₀ : |s₀ - selectTime p l| ≤ selectWidth p l)
      (hs₁ : |s₁ - selectTime p l| ≤ selectWidth p l)
      (e₀ e₁ : NormalPriceEntry)
      (he₀ : e₀.category = .selector0) (he₁ : e₁.category = .selector1)
      (hrow₀ : e₀.rowIndex = lo) (hrow₁ : e₁.rowIndex = lo)
      (hfield : normal (E.apply (D.push ρ)) (D.push (ρ.encode ((1 : CMatrix R R) ⊗ₖ
          (selectorStepSimultaneous p l v₁ 1 s₁ * selectorStepSimultaneous p l v₀ 0 s₀))
          (local_prod_iso (selectorStepSimultaneous_mul_unitary p l v₀ v₁ hv₀ hv₁ s₀ s₁))))
        (e₀.price + e₁.price)) :
      WordStep p lo (lo + 5) (D.push ρ)
        (D.push (changed (Issued.control centralOrbital (Issued.choose l s₀ s₁ hs₀ hs₁)) ρ))
        4 [e₀, e₁]
  | receive {l : Lab} {Sector R J L : Type}
      [Fintype Sector] [DecidableEq Sector] [Fintype R] [DecidableEq R]
      [Fintype J] [DecidableEq J] [Fintype L]
      (lo : ℕ) (active : Finset Sector)
      (ρ : Density (R × ReceiveCarrier Sector)) (D : Frame (R × ReceiveCarrier Sector) J)
      (E : KrausFamily J J L)
      (v_rec : ReceiveCarrier Sector → ℤ) (hv_rec : ∀ x, x.2 ∈ active → v_rec x = 0) (w : ℝ)
      (d_free : Issued p (SpectralContact.run (energyRow v_rec) 0 (signed l.χ w)) 1)
      (hw : |w - LaboratoryExchange.length l.χ| ≤ swapWidth p l)
      (e : NormalPriceEntry) (he : e.category = .receive) (hrow : e.rowIndex = lo)
      (hfield : normal (E.apply (D.push ρ))
        (D.push (ρ.encode ((1 : CMatrix R R) ⊗ₖ receiveStepSimultaneous l active v_rec w)
          (local_prod_iso (by
            rw [receive_simultaneous_factorization l active v_rec hv_rec w]
            exact Submonoid.mul_mem _ (CalibratedCommands.bound p d_free).actual
              (CalibratedCommands.bound p
                (Issued.control active (Issued.receive l w hw))).actual)))) e.price) :
      WordStep p lo (lo + 2) (D.push ρ) (D.push (changed (Issued.control active (Issued.receive l w hw)) ρ))
        2 [e]
  | physCZ {R J : Type} [Fintype R] [DecidableEq R] [Fintype J] [DecidableEq J]
      (lo : ℕ) (ρ : Density (R × TwoWireOrb)) (A : Frame (R × TwoWireOrb) J) (tour : PhysCZTourPulses p) :
      WordStep p lo (lo + 33) (A.push ρ)
        (A.push (ρ.encode
          ((1 : CMatrix R R) ⊗ₖ (OccupiedGateInputs.CZ ⊗ₖ (1 : CMatrix (Orbital × Orbital) (Orbital × Orbital))))
          (local_product_isometry _ _ (by simp [IsEncoding])
            (local_product_isometry _ _ (Matrix.mem_unitaryGroup_iff'.mp cz_unitary) (by simp [IsEncoding])))))
        fullCZCharge []
  | physCX {R J : Type} [Fintype R] [DecidableEq R] [Fintype J] [DecidableEq J]
      (lo : ℕ) (ρ : Density (R × TwoWireOrb)) (A : Frame (R × TwoWireOrb) J) (pulses : PhysCXPulses p) :
      WordStep p lo (lo + 47) (A.push ρ)
        (A.push (ρ.encode
          ((1 : CMatrix R R) ⊗ₖ (cxMatrix ⊗ₖ (1 : CMatrix (Orbital × Orbital) (Orbital × Orbital))))
          (local_product_isometry _ _ (by simp [IsEncoding])
            (local_product_isometry _ _ (Matrix.mem_unitaryGroup_iff'.mp cxMatrix_unitary) (by simp [IsEncoding])))))
        fullCXCharge []
  | physTransfer {R J : Type} [Fintype R] [DecidableEq R] [Fintype J] [DecidableEq J]
      (lo : ℕ) (ρ : Density (R × TwoWireOrb)) (A : Frame (R × TwoWireOrb) J) (pulses : PhysTransferPulses p) :
      WordStep p lo (lo + 141) (A.push ρ)
        (A.push (ρ.encode
          ((1 : CMatrix R R) ⊗ₖ (qubitSwapMat ⊗ₖ (1 : CMatrix (Orbital × Orbital) (Orbital × Orbital))))
          (local_product_isometry _ _ (by simp [IsEncoding])
            (local_product_isometry _ _ (Matrix.mem_unitaryGroup_iff'.mp qubitSwapMat_unitary) (by simp [IsEncoding])))))
        transferCharge []
  | physTwirlSeal {Rest : Type} [Fintype Rest] [DecidableEq Rest]
      (lo : ℕ) (ρ : Density ((Rest × (Orbital × Orbital)) × Qubit)) (tour : PhysCZTourPulses p) :
      WordStep p lo (lo + 35) ρ
        ((remember (Prod.snd : (Rest × (Orbital × Orbital)) × Qubit → Qubit)).apply
          ((remember (Prod.snd : (Rest × (Orbital × Orbital)) × Qubit → Qubit)).apply ρ).marginalRight)
        33 []
  | physDetachHandoff {R J L : Type} [Fintype R] [DecidableEq R]
      [Fintype J] [DecidableEq J] [Fintype L]
      (lo : ℕ) (n : ℕ) (f r_rem : Qubit) {u₁ u₄ : ℝ}
      (hu₁ : |u₁ - (-π / 2)| ≤ radius p (A₁ n f r_rem) (OccupiedContact.hermitian (depart f) (arrive r_rem)) (-π / 2))
      (hu₄ : |u₄ - (-π / 2)| ≤ radius p A₄ (OccupiedContact.hermitian occupied delivered) (-π / 2))
      (ρ₁ : Density (R × Tagged n)) (A_han : Frame ((R × (Raw n × Bool)) × (Charge × Charge)) J)
      (E : KrausFamily J J L)
      (e : NormalPriceEntry) (he : e.category = .matchedHeld) (hrow : e.rowIndex = lo)
      (hfield : normal (E.apply ((frameComp (admitLiftFrame R n) A_han).push ρ₁))
        ((frameComp (admitLiftFrame R n) A_han).push
          (labState (issued_detach_A1 p n f r_rem hu₁) ρ₁)) e.price) :
      WordStep p lo (lo + 2) ((frameComp (admitLiftFrame R n) A_han).push ρ₁)
        (A_han.push (changed (issued_handoff_A4 p hu₄)
          ((admitLiftFrame R n).push (changed (issued_detach_A1 p n f r_rem hu₁) ρ₁)))) 2 [e]

/-- Every `WordStep` consumes a strictly positive row interval `lo < hi`. -/
theorem WordStep.span_lt {p : Accuracy} {lo hi : ℕ} {I J : Type} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] {ρ_in : Density I} {τ_out : Density J}
    {c : ℕ} {entries : List NormalPriceEntry}
    (st : WordStep p lo hi ρ_in τ_out c entries) : lo < hi := by
  induction st <;> omega

/-- Every `NormalPriceEntry` emitted by a `WordStep` is bound strictly inside its own row interval
`[lo, hi)` (preventing occurrence reassignment across steps). -/
theorem WordStep.entries_in_span {p : Accuracy} {lo hi : ℕ} {I J : Type} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] {ρ_in : Density I} {τ_out : Density J}
    {c : ℕ} {entries : List NormalPriceEntry}
    (st : WordStep p lo hi ρ_in τ_out c entries) :
    ∀ e ∈ entries, lo ≤ e.rowIndex ∧ e.rowIndex < hi := by
  induction st with
  | field lo _ _ e _ hrow _ => intro x hx; simp only [List.mem_singleton] at hx; subst hx; omega
  | legalMove _ _ _ => intro x hx; cases hx
  | blank _ _ => intro x hx; cases hx
  | orbitalShift _ _ _ _ _ _ => intro x hx; cases hx
  | deployedGate _ _ _ _ _ => intro x hx; cases hx
  | taggedContact lo _ _ _ _ _ _ _ e1 e2 _ _ hr1 hr2 _ =>
      intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> omega
  | idleContact lo _ _ _ _ _ e _ hrow _ =>
      intro x hx; simp only [List.mem_singleton] at hx; subst hx; omega
  | acousticReset lo _ _ _ _ _ _ e _ hrow _ =>
      intro x hx; simp only [List.mem_singleton] at hx; subst hx; omega
  | selector lo _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ e0 e1 _ _ hr0 hr1 _ =>
      intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> omega
  | receive lo _ _ _ _ _ _ _ _ _ e _ hrow _ =>
      intro x hx; simp only [List.mem_singleton] at hx; subst hx; omega
  | physCZ _ _ _ _ => intro x hx; cases hx
  | physCX _ _ _ _ => intro x hx; cases hx
  | physTransfer _ _ _ _ => intro x hx; cases hx
  | physTwirlSeal _ _ _ => intro x hx; cases hx
  | physDetachHandoff lo _ _ _ _ _ _ _ _ e _ hrow _ =>
      intro x hx; simp only [List.mem_singleton] at hx; subst hx; omega

/-- Interpret a single `WordStep` into its exact continuation-preserving `PricedBlock`. -/
def WordStep.toBlock {p : Accuracy} {lo hi : ℕ} {I J : Type} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] {ρ_in : Density I} {τ_out : Density J}
    {c : ℕ} {entries : List NormalPriceEntry}
    (st : WordStep p lo hi ρ_in τ_out c entries) : PricedBlock p ρ_in τ_out c entries := by
  induction st with
  | field _ ρ E e _ _ h => exact PricedBlock.ofSingle e (Block.ofField p ρ E h)
  | legalMove _ ρ m => exact PricedBlock.ofZero (Block.ofMove p ρ m.toKraus)
  | blank _ ρ => exact PricedBlock.ofZero (thermalBlankBlock p ρ)
  | orbitalShift _ arm u hu ρ A =>
      exact PricedBlock.ofZero (Block.ofDeployed ρ A (issued_orbitalShift p arm u hu))
  | deployedGate _ d _ ρ A => exact PricedBlock.ofZero (Block.ofDeployed ρ A d)
  | taggedContact _ n f u hu ρ A E e_cal e_prop _ _ _ _ h =>
      exact (Block.ofContact ρ A (issued_taggedExchange p n f u hu) (A.push ρ) E h).castCost
        rfl (by simp [pricedSum])
  | idleContact _ u hu ρ A E e _ _ h =>
      exact PricedBlock.ofSingle e (Block.ofContact ρ A (issued_idle_identity p u hu) (A.push ρ) E h)
  | acousticReset _ v ang hang ρ A E e _ _ hfield =>
      exact PricedBlock.ofSingle e (Block.ofContact ρ A (issued_centralAcoustic p v ang hang) (A.push ρ) E hfield)
  | selector _ ρ D E v₀ v₁ hv₀ hv₁ s₀ s₁ u_X d₀ d₁ hu_X hs₀ hs₁ e₀ e₁ _ _ _ _ hfield =>
      exact (selectorBlock_deployed ρ D (D.push ρ) E v₀ v₁ hv₀ hv₁ s₀ s₁ u_X d₀ d₁ hu_X hs₀ hs₁ hfield).castCost
        rfl (by simp [pricedSum])
  | receive _ active ρ D E v_rec hv_rec w d_free hw e _ _ hfield =>
      exact PricedBlock.ofSingle e (receiveBlock active ρ D (D.push ρ) E v_rec hv_rec w d_free hw hfield)
  | physCZ _ ρ A tour => exact PricedBlock.ofZero (physFullCZBlock ρ A tour)
  | physCX _ ρ A pulses => exact PricedBlock.ofZero (physFullCXBlock ρ A pulses)
  | physTransfer _ ρ A pulses => exact PricedBlock.ofZero (physTransferBlock ρ A pulses)
  | physTwirlSeal _ ρ tour => exact PricedBlock.ofZero (physTwirlSealBlock p ρ tour)
  | physDetachHandoff _ n f r_rem hu₁ hu₄ ρ₁ A_han E e _ _ hfield =>
      exact PricedBlock.ofSingle e
        (physDetachHandoffBlock n f r_rem hu₁ hu₄ ρ₁ A_han ((frameComp (admitLiftFrame _ n) A_han).push ρ₁) E hfield)

/-- Bundled deterministic clean CPTP channel `I → J` together with its proved action
`fam.apply ρ_in = τ_out`, determined canonically by each `WordStep` / `Word` constructor. -/
structure CleanStep {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (ρ_in : Density I) (τ_out : Density J) where
  L : Type
  [fL : Fintype L]
  fam : KrausFamily I J L
  apply_eq : fam.apply ρ_in = τ_out

attribute [instance] CleanStep.fL

def CleanStep.id {I : Type} [Fintype I] [DecidableEq I] (ρ : Density I) : CleanStep ρ ρ where
  L := Unit
  fam := idKraus I
  apply_eq := density_eq_of_matrix_eq (idKraus_map ρ.matrix)

def CleanStep.comp {I J K : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype K] [DecidableEq K] {ρ : Density I} {σ : Density J} {τ : Density K}
    (c₁ : CleanStep ρ σ) (c₂ : CleanStep σ τ) : CleanStep ρ τ where
  L := c₁.L × c₂.L
  fam := compKraus c₁.fam c₂.fam
  apply_eq := by rw [compKraus_apply, c₁.apply_eq, c₂.apply_eq]

/-- Canonical padded-frame CPTP Kraus realization of an encoding `V` on `A.push ρ`:
`K₀ = A.V * V * A.Vᴴ` acts as `V` on the image of `A`, while `K₁ = 1 - A.V * A.Vᴴ` acts as the
identity on the orthogonal complement. -/
def paddedEncodingKraus {X J : Type} [Fintype X] [DecidableEq X] [Fintype J] [DecidableEq J]
    (A : Frame X J) (V : CMatrix X X) (hV : IsEncoding V) : KrausFamily J J (Fin 2) where
  op k := match k with
    | ⟨0, _⟩ => A.V * V * A.Vᴴ
    | ⟨1, _⟩ => 1 - A.V * A.Vᴴ
  complete := by
    have hP : A.V * A.Vᴴ * (A.V * A.Vᴴ) = A.V * A.Vᴴ := by
      calc A.V * A.Vᴴ * (A.V * A.Vᴴ)
          = A.V * (A.Vᴴ * A.V) * A.Vᴴ := by simp only [Matrix.mul_assoc]
        _ = A.V * A.Vᴴ := by rw [A.iso, Matrix.mul_one]
    have hP_herm : (A.V * A.Vᴴ)ᴴ = A.V * A.Vᴴ := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    have h0 : (A.V * V * A.Vᴴ)ᴴ * (A.V * V * A.Vᴴ) = A.V * A.Vᴴ := by
      calc (A.V * V * A.Vᴴ)ᴴ * (A.V * V * A.Vᴴ)
          = A.V * Vᴴ * (A.Vᴴ * A.V) * V * A.Vᴴ := by
            simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
        _ = A.V * (Vᴴ * V) * A.Vᴴ := by rw [A.iso, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = A.V * A.Vᴴ := by rw [hV, Matrix.mul_one]
    have h1 : (1 - A.V * A.Vᴴ)ᴴ * (1 - A.V * A.Vᴴ) = 1 - A.V * A.Vᴴ := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hP_herm]
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, hP]
      abel
    simp only [Fin.sum_univ_two, h0, h1, add_sub_cancel]

theorem paddedEncodingKraus_apply {X J : Type} [Fintype X] [DecidableEq X]
    [Fintype J] [DecidableEq J]
    (A : Frame X J) (V : CMatrix X X) (hV : IsEncoding V) (ρ : Density X) :
    (paddedEncodingKraus A V hV).apply (A.push ρ) = A.push (ρ.encode V hV) := by
  apply density_eq_of_matrix_eq
  change krausMap (paddedEncodingKraus A V hV).op (A.V * ρ.matrix * A.Vᴴ) =
    A.V * (V * ρ.matrix * Vᴴ) * A.Vᴴ
  unfold krausMap
  simp only [Fin.sum_univ_two, paddedEncodingKraus]
  have h0 : (A.V * V * A.Vᴴ) * (A.V * ρ.matrix * A.Vᴴ) * (A.V * V * A.Vᴴ)ᴴ =
      A.V * (V * ρ.matrix * Vᴴ) * A.Vᴴ := by
    calc (A.V * V * A.Vᴴ) * (A.V * ρ.matrix * A.Vᴴ) * (A.V * V * A.Vᴴ)ᴴ
        = A.V * V * (A.Vᴴ * A.V) * ρ.matrix * (A.Vᴴ * A.V) * Vᴴ * A.Vᴴ := by
          simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = A.V * (V * ρ.matrix * Vᴴ) * A.Vᴴ := by
          rw [A.iso, Matrix.mul_one, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have h1 : (1 - A.V * A.Vᴴ) * (A.V * ρ.matrix * A.Vᴴ) * (1 - A.V * A.Vᴴ)ᴴ = 0 := by
    have hz : (1 - A.V * A.Vᴴ) * A.V = 0 := by
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, A.iso, Matrix.mul_one, sub_self]
    calc (1 - A.V * A.Vᴴ) * (A.V * ρ.matrix * A.Vᴴ) * (1 - A.V * A.Vᴴ)ᴴ
        = ((1 - A.V * A.Vᴴ) * A.V) * ρ.matrix * A.Vᴴ * (1 - A.V * A.Vᴴ)ᴴ := by
          simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hz, Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul]
  rw [h0, h1, add_zero]

private def paddedCleanStep {X J : Type} [Fintype X] [DecidableEq X] [Fintype J] [DecidableEq J]
    (A : Frame X J) (V : CMatrix X X) (hV : IsEncoding V) (ρ : Density X) :
    CleanStep (A.push ρ) (A.push (ρ.encode V hV)) :=
  ⟨Fin 2, paddedEncodingKraus A V hV, paddedEncodingKraus_apply A V hV ρ⟩

private def changedCleanStep {p : Accuracy} {R I J : Type}
    [Fintype R] [DecidableEq R] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (A : Frame (R × I) J) {U V : CMatrix I I} (d : Issued p U V) (ρ : Density (R × I)) :
    CleanStep (A.push ρ) (A.push (changed d ρ)) :=
  paddedCleanStep A ((1 : CMatrix R R) ⊗ₖ V)
    (local_product_isometry _ _ (by simp [IsEncoding])
      (Matrix.mem_unitaryGroup_iff'.mp (CalibratedCommands.bound p d).ideal)) ρ

private theorem newBit0_push_eq_tensor {I : Type} [Fintype I] [DecidableEq I] (ρ : Density I) :
    (newBit I (0 : Qubit)).push ρ = ρ.tensor (basisState (0 : Qubit)) := by
  apply density_eq_of_matrix_eq
  ext ⟨i₁, q₁⟩ ⟨i₂, q₂⟩
  change ((newBit I (0 : Qubit)).V * ρ.matrix * (newBit I (0 : Qubit)).Vᴴ) (i₁, q₁) (i₂, q₂) =
    ρ.matrix i₁ i₂ * (basisState (0 : Qubit)).matrix q₁ q₂
  have hb : ((newBit I (0 : Qubit)).V * ρ.matrix * (newBit I (0 : Qubit)).Vᴴ) (i₁, q₁) (i₂, q₂) =
      if q₁ = 0 ∧ q₂ = 0 then ρ.matrix i₁ i₂ else 0 := by
    by_cases h1 : q₁ = 0 <;> by_cases h2 : q₂ = 0 <;>
      simp [newBit, Matrix.mul_apply, Matrix.conjTranspose_apply, basisEncoding, h1, h2]
  rw [hb]
  fin_cases q₁ <;> fin_cases q₂ <;> simp [basisState, Density.pure, Matrix.vecMulVec_apply]

/-- **Deterministic Clean Channel of a `WordStep` (`WordStep.cleanStep`):**
Uniquely determined by the step constructor and its ideal operands, bundled with its proved
action `fam.apply ρ_in = τ_out` (ZERO free channel fields). -/
def WordStep.cleanStep {p : Accuracy} {lo hi : ℕ} {I J : Type} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] {ρ_in : Density I} {τ_out : Density J}
    {c : ℕ} {entries : List NormalPriceEntry}
    (st : WordStep p lo hi ρ_in τ_out c entries) : CleanStep ρ_in τ_out := by
  induction st with
  | field _ ρ _ _ _ _ _ => exact CleanStep.id ρ
  | legalMove _ ρ m => exact ⟨_, m.toKraus, rfl⟩
  | blank _ ρ =>
      exact ⟨Unit, frameKraus (newBit _ (0 : Qubit)),
        by simpa [frameKraus_apply] using newBit0_push_eq_tensor ρ⟩
  | orbitalShift _ arm u hu ρ A =>
      exact changedCleanStep A (issued_orbitalShift p arm u hu) ρ
  | deployedGate _ d _ ρ A =>
      exact changedCleanStep A d ρ
  | taggedContact _ n f u hu ρ A _ _ _ _ _ _ _ _ =>
      exact changedCleanStep A (issued_taggedExchange p n f u hu) ρ
  | idleContact _ u hu ρ A _ _ _ _ _ =>
      exact changedCleanStep A (issued_idle_identity p u hu) ρ
  | acousticReset _ v ang hang ρ A _ _ _ _ _ =>
      exact changedCleanStep A (issued_centralAcoustic p v ang hang) ρ
  | selector _ ρ D _ _ _ _ _ s₀ s₁ _ _ _ _ hs₀ hs₁ _ _ _ _ _ _ _ =>
      exact changedCleanStep D (Issued.control centralOrbital (Issued.choose _ s₀ s₁ hs₀ hs₁)) ρ
  | receive _ active ρ D _ _ _ w _ hw _ _ _ _ =>
      exact changedCleanStep D (Issued.control active (Issued.receive _ w hw)) ρ
  | physCZ _ ρ A _ =>
      exact paddedCleanStep A
        ((1 : CMatrix _ _) ⊗ₖ (OccupiedGateInputs.CZ ⊗ₖ (1 : CMatrix (Orbital × Orbital) (Orbital × Orbital))))
        (local_product_isometry _ _ (by simp [IsEncoding])
          (local_product_isometry _ _ (Matrix.mem_unitaryGroup_iff'.mp cz_unitary) (by simp [IsEncoding]))) ρ
  | physCX _ ρ A _ =>
      exact paddedCleanStep A
        ((1 : CMatrix _ _) ⊗ₖ (cxMatrix ⊗ₖ (1 : CMatrix (Orbital × Orbital) (Orbital × Orbital))))
        (local_product_isometry _ _ (by simp [IsEncoding])
          (local_product_isometry _ _ (Matrix.mem_unitaryGroup_iff'.mp cxMatrix_unitary) (by simp [IsEncoding]))) ρ
  | physTransfer _ ρ A _ =>
      exact paddedCleanStep A
        ((1 : CMatrix _ _) ⊗ₖ (qubitSwapMat ⊗ₖ (1 : CMatrix (Orbital × Orbital) (Orbital × Orbital))))
        (local_product_isometry _ _ (by simp [IsEncoding])
          (local_product_isometry _ _ (Matrix.mem_unitaryGroup_iff'.mp qubitSwapMat_unitary) (by simp [IsEncoding]))) ρ
  | physTwirlSeal _ ρ _ =>
      exact ⟨_, compKraus (compKraus (remember Prod.snd) (partialTraceRightKraus _ Qubit)) (remember Prod.snd),
        by rw [compKraus_apply, compKraus_apply, partialTraceRightKraus_apply]⟩
  | physDetachHandoff _ n f r_rem hu₁ hu₄ ρ₁ A_han _ _ _ _ _ =>
      have s1 := changedCleanStep (frameComp (admitLiftFrame _ n) A_han)
        (issued_detach_A1 p n f r_rem hu₁) ρ₁
      have hpush : (frameComp (admitLiftFrame _ n) A_han).push
          (changed (issued_detach_A1 p n f r_rem hu₁) ρ₁) =
          A_han.push ((admitLiftFrame _ n).push (changed (issued_detach_A1 p n f r_rem hu₁) ρ₁)) :=
        frameComp_push (admitLiftFrame _ n) A_han _
      have s2 := changedCleanStep A_han (issued_handoff_A4 p hu₄)
        ((admitLiftFrame _ n).push (changed (issued_detach_A1 p n f r_rem hu₁) ρ₁))
      exact ⟨s1.L × s2.L, compKraus s1.fam s2.fam,
        by rw [compKraus_apply, s1.apply_eq, hpush, s2.apply_eq]⟩

/-- **Chronological Partitioned Word (`Word p lo hi ρ_in ρ_out c entries`):**
A disjoint consecutive sequence of `WordStep`s partitioning physical rows `[lo, hi)` with zero
gaps, zero overlaps, exact forward clean density `ρ_out`, exact finite charge `c`, and
occurrence-bound normal price entries `entries`. -/
inductive Word (p : Accuracy) :
    ℕ → ℕ → {I J : Type} → [Fintype I] → [DecidableEq I] → [Fintype J] → [DecidableEq J] →
    Density I → Density J → ℕ → List NormalPriceEntry → Type 1
  | nil {I : Type} [Fintype I] [DecidableEq I] (pos : ℕ) (ρ : Density I) :
      Word p pos pos ρ ρ 0 []
  | cons {lo mid hi : ℕ} {I J K : Type} [Fintype I] [DecidableEq I]
      [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]
      {ρ₁ : Density I} {ρ₂ : Density J} {ρ₃ : Density K}
      {c₁ c₂ : ℕ} {e₁ e₂ : List NormalPriceEntry}
      (head : WordStep p lo mid ρ₁ ρ₂ c₁ e₁)
      (tail : Word p mid hi ρ₂ ρ₃ c₂ e₂) :
      Word p lo hi ρ₁ ρ₃ (c₁ + c₂) (e₁ ++ e₂)

theorem Word.span_le {p : Accuracy} {lo hi : ℕ} {I J : Type} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] {ρ : Density I} {τ : Density J}
    {c : ℕ} {entries : List NormalPriceEntry}
    (w : Word p lo hi ρ τ c entries) : lo ≤ hi := by
  induction w with
  | nil _ _ => exact le_rfl
  | cons head _ ih => exact (head.span_lt.le).trans ih

/-- Every `NormalPriceEntry` in a `Word p lo hi` is bound strictly inside `[lo, hi)`. -/
theorem Word.entries_in_span {p : Accuracy} {lo hi : ℕ} {I J : Type} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] {ρ : Density I} {τ : Density J}
    {c : ℕ} {entries : List NormalPriceEntry}
    (w : Word p lo hi ρ τ c entries) :
    ∀ e ∈ entries, lo ≤ e.rowIndex ∧ e.rowIndex < hi := by
  induction w with
  | nil _ _ => intro x hx; cases hx
  | cons head tail ih =>
      intro x hx
      rw [List.mem_append] at hx
      rcases hx with h1 | h2
      · obtain ⟨a, b⟩ := head.entries_in_span x h1
        exact ⟨a, lt_of_lt_of_le b tail.span_le⟩
      · obtain ⟨a, b⟩ := ih x h2
        exact ⟨le_trans head.span_lt.le a, b⟩

/-- Cost-cast for a chronological `Word` (preserves row interval, densities, and channel). -/
def Word.castCost {p : Accuracy} {lo hi : ℕ} {I J : Type} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] {ρ : Density I} {τ : Density J}
    {c c' : ℕ} {e e' : List NormalPriceEntry} (hc : c = c') (he : e = e')
    (w : Word p lo hi ρ τ c e) : Word p lo hi ρ τ c' e' :=
  hc ▸ he ▸ w

/-- **Structural word concatenation (`Word.append`):**
Joins `[a, b)` and `[b, d)` into `[a, d)` through the EXACT shared intermediate reached density `σ`.
Used to enforce structural splitting (`cutPre.append cutRem = prefixWord`) rather than composite
channel equality. -/
def Word.append {p : Accuracy} {a b d : ℕ} {I J K : Type} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]
    {ρ : Density I} {σ : Density J} {τ : Density K}
    {c₁ c₂ : ℕ} {e₁ e₂ : List NormalPriceEntry}
    (w₁ : Word p a b ρ σ c₁ e₁) (w₂ : Word p b d σ τ c₂ e₂) :
    Word p a d ρ τ (c₁ + c₂) (e₁ ++ e₂) := by
  induction w₁ with
  | nil _ _ =>
      exact w₂.castCost (Nat.zero_add _).symm (List.nil_append _).symm
  | cons head tail ih =>
      exact (Word.cons head (ih w₂)).castCost (Nat.add_assoc _ _ _).symm (List.append_assoc _ _ _).symm

/-- Fold a chronological `Word` into its continuation-preserving `PricedBlock`. -/
def Word.fold {p : Accuracy} {lo hi : ℕ} {I J : Type} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] {ρ : Density I} {τ : Density J}
    {c : ℕ} {entries : List NormalPriceEntry}
    (w : Word p lo hi ρ τ c entries) : PricedBlock p ρ τ c entries := by
  induction w with
  | nil _ ρ => exact PricedBlock.ofZero (Block.id p ρ)
  | cons head _ ih => exact PricedBlock.comp head.toBlock ih

/-- **Deterministic Clean Channel of a `Word` (`Word.cleanStep`):**
Chronological composition of each `WordStep.cleanStep`, bundled with its proved exact
propagation `fam.apply ρ = τ` (ZERO free channel parameters, ZERO `hclean` hypothesis). -/
def Word.cleanStep {p : Accuracy} {lo hi : ℕ} {I J : Type} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] {ρ : Density I} {τ : Density J}
    {c : ℕ} {entries : List NormalPriceEntry}
    (w : Word p lo hi ρ τ c entries) : CleanStep ρ τ := by
  induction w with
  | nil _ ρ => exact CleanStep.id ρ
  | cons head _ ih => exact CleanStep.comp head.cleanStep ih

theorem Word.cleanStep_castCost_map {p : Accuracy} {lo hi : ℕ} {I J : Type}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {ρ : Density I} {τ : Density J} {c c' : ℕ} {e e' : List NormalPriceEntry}
    (hc : c = c') (he : e = e') (w : Word p lo hi ρ τ c e) (X : CMatrix I I) :
    krausMap (w.castCost hc he).cleanStep.fam.op X = krausMap w.cleanStep.fam.op X := by
  subst hc; subst he; rfl

theorem Word.cleanStep_append_map {p : Accuracy} {a b d : ℕ} {I J K : Type}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]
    {ρ : Density I} {σ : Density J} {τ : Density K}
    {c₁ c₂ : ℕ} {e₁ e₂ : List NormalPriceEntry}
    (w₁ : Word p a b ρ σ c₁ e₁) (w₂ : Word p b d σ τ c₂ e₂) (X : CMatrix I I) :
    krausMap (w₁.append w₂).cleanStep.fam.op X =
      krausMap w₂.cleanStep.fam.op (krausMap w₁.cleanStep.fam.op X) := by
  induction w₁ with
  | nil _ _ =>
      rw [Word.append, Word.cleanStep_castCost_map]
      simp only [Word.cleanStep, CleanStep.id, idKraus_map]
  | cons head tail ih =>
      rw [Word.append, Word.cleanStep_castCost_map]
      change krausMap (compKraus head.cleanStep.fam (tail.append w₂).cleanStep.fam).op X =
        krausMap w₂.cleanStep.fam.op
          (krausMap (compKraus head.cleanStep.fam tail.cleanStep.fam).op X)
      simp only [compKraus_map]
      exact ih w₂ (krausMap head.cleanStep.fam.op X)

private theorem block_castCost_map {p : Accuracy} {I J : Type} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] {ρ : Density I} {τ : Density J} {c c' : ℕ} {d d' : ℝ}
    (hc : c = c') (hd : d = d') (b : Block p ρ τ c d) (X : CMatrix I I) :
    krausMap (b.castCost hc hd).channel.op X = krausMap b.channel.op X := by
  subst hc; subst hd; rfl

theorem Word.fold_castCost_map {p : Accuracy} {lo hi : ℕ} {I J : Type}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {ρ : Density I} {τ : Density J} {c c' : ℕ} {e e' : List NormalPriceEntry}
    (hc : c = c') (he : e = e') (w : Word p lo hi ρ τ c e) (X : CMatrix I I) :
    krausMap (w.castCost hc he).fold.channel.op X = krausMap w.fold.channel.op X := by
  subst hc; subst he; rfl

/-- Exact channel-action soundness of `Word.append`: folding `w₁.append w₂` delivers the exact
composed channel of `w₁.fold` followed by `w₂.fold` on EVERY matrix `X : CMatrix I I`. -/
theorem Word.fold_append_map {p : Accuracy} {a b d : ℕ} {I J K : Type}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]
    {ρ : Density I} {σ : Density J} {τ : Density K}
    {c₁ c₂ : ℕ} {e₁ e₂ : List NormalPriceEntry}
    (w₁ : Word p a b ρ σ c₁ e₁) (w₂ : Word p b d σ τ c₂ e₂) (X : CMatrix I I) :
    krausMap (w₁.append w₂).fold.channel.op X =
      krausMap w₂.fold.channel.op (krausMap w₁.fold.channel.op X) := by
  induction w₁ with
  | nil _ _ =>
      rw [Word.append, Word.fold_castCost_map]
      simp [Word.fold, PricedBlock.ofZero, Block.id, idKraus_map]
  | cons head tail ih =>
      rw [Word.append, Word.fold_castCost_map]
      change krausMap (PricedBlock.comp head.toBlock (tail.append w₂).fold).channel.op X =
        krausMap w₂.fold.channel.op (krausMap (PricedBlock.comp head.toBlock tail.fold).channel.op X)
      simp only [PricedBlock.comp, block_castCost_map, Block.comp, compKraus_map]
      exact ih w₂ (krausMap head.toBlock.channel.op X)

theorem Word.fold_append_deliver {p : Accuracy} {a b d : ℕ} {I J K O C Km : Type}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]
    [Fintype O] [DecidableEq O] [Fintype C] [Fintype Km]
    {ρ : Density I} {σ : Density J} {τ : Density K}
    {c₁ c₂ : ℕ} {e₁ e₂ : List NormalPriceEntry}
    (w₁ : Word p a b ρ σ c₁ e₁) (w₂ : Word p b d σ τ c₂ e₂)
    (M : Instrument K O C Km) (X : CMatrix I I) :
    deliver M (krausMap (w₁.append w₂).fold.channel.op X) =
      deliver M (krausMap w₂.fold.channel.op (krausMap w₁.fold.channel.op X)) := by
  rw [Word.fold_append_map]

/-- Structural normal-price occurrence disjointness across `w₁.append w₂`: every entry in `w₁`
has `rowIndex < b` while every entry in `w₂` has `b ≤ rowIndex`. -/
theorem Word.entries_disjoint_append {p : Accuracy} {a b d : ℕ} {I J K : Type}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]
    {ρ : Density I} {σ : Density J} {τ : Density K}
    {c₁ c₂ : ℕ} {e₁ e₂ : List NormalPriceEntry}
    (w₁ : Word p a b ρ σ c₁ e₁) (w₂ : Word p b d σ τ c₂ e₂)
    {x y : NormalPriceEntry} (hx : x ∈ e₁) (hy : y ∈ e₂) :
    x.rowIndex < y.rowIndex :=
  lt_of_lt_of_le (w₁.entries_in_span x hx).2 (w₂.entries_in_span y hy).1

/-! ### Section 4: First Discriminating Checkpoint (`A3.4-RR.1`) -/

/-- **First Discriminating Checkpoint 1 (Preflight Row 1 `("I-W", -1)`):**
Interprets row 1 (`[1, 2)`) as `WordStep.orbitalShift 1 false`, returning exact nonidentity clean
action `siteSwapMat false` (`|0⟩ ↦ |1⟩`), actual `execute` channel, charge `1`, and `[]` normal
entries, while explicitly rejecting identity-ideal interpretation (`orbitalShift_ne_one`). -/
def checkpoint_row1_orbitalShift {R J : Type} [Fintype R] [DecidableEq R]
    [Fintype J] [DecidableEq J] (p : Accuracy) (u : ℝ)
    (hu : |u - (-π / 2)| ≤ radius p (1 - siteSwapMat false)
      (one_sub_hermitian (siteSwapMat_hermitian false)) (-π / 2))
    (ρ : Density (R × Orbital)) (A : Frame (R × Orbital) J) :
    Word p 1 2 (A.push ρ) (A.push (changed (issued_orbitalShift p false u hu) ρ)) 1 [] :=
  Word.cons (WordStep.orbitalShift 1 false u hu ρ A) (Word.nil 2 _)

theorem checkpoint_row1_channel_and_nonidentity {R J : Type} [Fintype R] [DecidableEq R]
    [Fintype J] [DecidableEq J] (p : Accuracy) (u : ℝ)
    (hu : |u - (-π / 2)| ≤ radius p (1 - siteSwapMat false)
      (one_sub_hermitian (siteSwapMat_hermitian false)) (-π / 2))
    (ρ : Density (R × Orbital)) (A : Frame (R × Orbital) J) (X : CMatrix J J) :
    krausMap (checkpoint_row1_orbitalShift p u hu ρ A).fold.channel.op X =
      krausMap (frameKraus (execute A (issued_orbitalShift p false u hu))).op X ∧
    siteSwapMat false ≠ 1 := by
  refine ⟨?_, orbitalShift_ne_one false⟩
  change krausMap (PricedBlock.comp (WordStep.orbitalShift 1 false u hu ρ A).toBlock
    (Word.nil 2 _).fold).channel.op X = _
  simp only [PricedBlock.comp, block_castCost_map, WordStep.toBlock, Word.fold,
    PricedBlock.ofZero, Block.comp, Block.id, Block.ofDeployed, Block.ofGate,
    compKraus_map, idKraus_map]

/-- **First Discriminating Checkpoint 2 (Tagged `write`/`take` Pair):**
Interprets a tagged `write` at `[lo, lo+1)` followed by a tagged `take` at `[lo+1, lo+2)` as a
2-row word `[lo, lo+2)` of charge `2`, with nonidentity ideal unitary `fire (drive (source n f) (memory n))`
and occurrence-bound `[calibratedRow, propCrossing]` entries at `lo` and `lo+1`. -/
def checkpoint_tagged_write_take {R J L₁ L₂ : Type}
    [Fintype R] [DecidableEq R] [Fintype J] [DecidableEq J] [Fintype L₁] [Fintype L₂]
    (p : Accuracy) (lo n : ℕ) (f : Qubit) (u₁ u₂ : ℝ)
    (hu₁ : |u₁ - (-π / 2)| ≤ radius p (TaggedRadiationContact.drive (source n f) (memory n))
      (TaggedRadiationContact.selfAdj (source n f) (memory n)) (-π / 2))
    (hu₂ : |u₂ - (-π / 2)| ≤ radius p (TaggedRadiationContact.drive (source n f) (memory n))
      (TaggedRadiationContact.selfAdj (source n f) (memory n)) (-π / 2))
    (ρ₁ : Density (R × Stock n)) (A₁ : Frame (R × Stock n) J)
    (E₁ : KrausFamily J J L₁)
    (e1_cal e1_prop : NormalPriceEntry)
    (hc1 : e1_cal.category = .calibratedRow) (hp1 : e1_prop.category = .propCrossing)
    (hr1a : e1_cal.rowIndex = lo) (hr1b : e1_prop.rowIndex = lo)
    (hf1 : normal (E₁.apply (A₁.push ρ₁)) (A₁.push (labState (issued_taggedExchange p n f u₁ hu₁) ρ₁))
      (e1_cal.price + e1_prop.price))
    (E₂ : KrausFamily J J L₂)
    (e2_cal e2_prop : NormalPriceEntry)
    (hc2 : e2_cal.category = .calibratedRow) (hp2 : e2_prop.category = .propCrossing)
    (hr2a : e2_cal.rowIndex = lo + 1) (hr2b : e2_prop.rowIndex = lo + 1)
    (hf2 : normal (E₂.apply (A₁.push (changed (issued_taggedExchange p n f u₁ hu₁) ρ₁)))
      (A₁.push (labState (issued_taggedExchange p n f u₂ hu₂)
        (changed (issued_taggedExchange p n f u₁ hu₁) ρ₁)))
      (e2_cal.price + e2_prop.price)) :
    Word p lo (lo + 2) (A₁.push ρ₁)
      (A₁.push (changed (issued_taggedExchange p n f u₂ hu₂)
        (changed (issued_taggedExchange p n f u₁ hu₁) ρ₁)))
      2 [e1_cal, e1_prop, e2_cal, e2_prop] := by
  have w1 : Word p lo (lo + 1) (A₁.push ρ₁)
      (A₁.push (changed (issued_taggedExchange p n f u₁ hu₁) ρ₁))
      1 [e1_cal, e1_prop] :=
    Word.cons (WordStep.taggedContact lo n f u₁ hu₁ ρ₁ A₁ E₁ e1_cal e1_prop hc1 hp1 hr1a hr1b hf1)
      (Word.nil (lo + 1) _)
  have w2 : Word p (lo + 1) (lo + 2)
      (A₁.push (changed (issued_taggedExchange p n f u₁ hu₁) ρ₁))
      (A₁.push (changed (issued_taggedExchange p n f u₂ hu₂)
        (changed (issued_taggedExchange p n f u₁ hu₁) ρ₁)))
      1 [e2_cal, e2_prop] :=
    Word.cons (WordStep.taggedContact (lo + 1) n f u₂ hu₂
      (changed (issued_taggedExchange p n f u₁ hu₁) ρ₁) A₁ E₂ e2_cal e2_prop hc2 hp2 hr2a hr2b hf2)
      (Word.nil (lo + 2) _)
  simpa using w1.append w2

/-- **First Discriminating Checkpoint 3 (Complete 5-Row Selector Interval `labs → free → free → spin → choose`):**
Consumes the entire 5-row interval `[lo, lo+5)` (e.g. `[2669, 2674)`) as ONE `WordStep.selector`,
returning the exact `Issued.control centralOrbital (Issued.choose ...)` clean action, actual
`selectorBlock_deployed` channel, charge `4`, and `[selector0, selector1]` bound at `lo`. -/
def checkpoint_selector_interval {l : Lab} {R J L : Type}
    [Fintype R] [DecidableEq R] [Fintype J] [DecidableEq J] [Fintype L]
    (p : Accuracy) (lo : ℕ)
    (ρ : Density (R × SelectorCarrier l)) (D : Frame (R × SelectorCarrier l) J)
    (E : KrausFamily J J L) (v₀ v₁ : SelectorCarrier l → ℤ)
    (hv₀ : ∀ x, x.2 ∈ centralOrbital → v₀ x = 0) (hv₁ : ∀ x, x.2 ∈ centralOrbital → v₁ x = 0)
    (s₀ s₁ u_X : ℝ) (d₀ : Issued p (SpectralContact.run (energyRow v₀) 0 (signed l.χ s₀)) 1)
    (d₁ : Issued p (SpectralContact.run (energyRow v₁) 0 (signed l.χ s₁)) 1)
    (hu_X : |u_X - (-π / 2)| ≤ radius p (1 - PeriodMatchedSelector.X)
      (one_sub_hermitian PhysicalProcessor.hermitians.2.1) (-π / 2))
    (hs₀ : |s₀ - selectTime p l| ≤ selectWidth p l)
    (hs₁ : |s₁ - selectTime p l| ≤ selectWidth p l)
    (e₀ e₁ : NormalPriceEntry)
    (he₀ : e₀.category = .selector0) (he₁ : e₁.category = .selector1)
    (hrow₀ : e₀.rowIndex = lo) (hrow₁ : e₁.rowIndex = lo)
    (hfield : normal (E.apply (D.push ρ)) (D.push (ρ.encode ((1 : CMatrix R R) ⊗ₖ
        (selectorStepSimultaneous p l v₁ 1 s₁ * selectorStepSimultaneous p l v₀ 0 s₀))
        (local_prod_iso (selectorStepSimultaneous_mul_unitary p l v₀ v₁ hv₀ hv₁ s₀ s₁))))
      (e₀.price + e₁.price)) :
    Word p lo (lo + 5) (D.push ρ)
      (D.push (changed (Issued.control centralOrbital (Issued.choose l s₀ s₁ hs₀ hs₁)) ρ))
      4 [e₀, e₁] :=
  Word.cons
    (WordStep.selector lo ρ D E v₀ v₁ hv₀ hv₁ s₀ s₁ u_X d₀ d₁ hu_X hs₀ hs₁ e₀ e₁ he₀ he₁ hrow₀ hrow₁ hfield)
    (Word.nil (lo + 5) _)

end SixBirdsBH.Closure.Smoothness.ExecutedReplay
