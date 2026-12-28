import SixBirdsBH.Closure.Smoothness.ExecutedReplayWord

/-!
# Addendum 3 A3.4-RRR.1 — Central-Orbital-Controlled Acoustic Tour (`ExecutedReplayAcoustic`)

First discriminating checkpoint closing **B-1RR**:
1. **Central-Orbital-Controlled Acoustic Contact:** Reuses `Issued.control centralOrbital
   (Issued.sound v ang hang)` (`issued_centralAcoustic`) so each acoustic contact acts ONLY on
   the central orbital `o = 0` (`P_0 ⊗ includeVac (aim v) + (1 - P_0) ⊗ I`).
2. **Exact 7-Row Chronological JC / Sign Tour (`acousticTourWord`):** Associates all 7 physical
   rows (`shift(-1) → sound(central) → shift(-1) → sound(central) → shift(+1) → sound(central) →
   shift(+1)`) with `WordStep.orbitalShift` (`lo, lo+2, lo+4, lo+6`) and `WordStep.acousticReset`
   (`lo+1, lo+3, lo+5`), proving charge `7`, exact 3 `.heldContact` price occurrences at
   `[lo+1, lo+3, lo+5]`, arbitrary untouched reference `R`, and the exact uniform ideal product
   `includeVac (AcousticWord.aim v) ⊗ₖ 1_Orb`.
3. **Vacuum & Doublet Phase Proofs:** For `v = CarrierEcho.visit k`, proves the 7-row tour
   preserves the vacuum identically, acts once by `-i • X` on every orbital of doublet `k`, and
   fixes every other doublet `i ≠ k` (and analogously for `CarrierEcho.reverseAbove k`).
4. **Discriminating Witnesses Against Uncontrolled Substitution:**
   - `centralAcoustic_vs_uncontrolled_inactive_orbital`: after row 0 (`("I-W", -1)`), row 1 leaves
     orbital `1` invariant while uncontrolled `includeVac (aim (visit k)) ⊗ₖ 1` flips it to `-i |0⟩`.
   - `acousticTour_vs_uncontrolled_cube_coherence`: on `(|vac⟩ + |1, some k⟩)/√2`, the 7-row
     controlled tour produces off-diagonal coherence `-i/2`, whereas repeating the uncontrolled
     contact three times produces `(-i X)^3 = (+i) X` (off-diagonal coherence `+i/2 ≠ -i/2`).
-/

noncomputable section
open scoped Matrix Kronecker Matrix.Norms.L2Operator BigOperators Real
namespace SixBirdsBH.Closure.Smoothness.ExecutedReplay
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Instruments
open SixBirdsBH.Closure.Smoothness CompleteSuffix CalibratedCommands JointWordErrors
  NormalRecordPrices ReadoutReplacements CalibratedPulses WholeRadiationChart
  Executed LaboratoryFrame OccupiedContact AcousticControls AcousticWord CarrierEcho

set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1700000

/-! ### Section 1: Unitarity, Conjugation, and Exact 7-Row Tour Product -/

/-- Orbital shift operator acting on the `Orbital` factor of `AcousticOrbSpace`. -/
def acousticOrbShift (arm : Bool) : CMatrix AcousticOrbSpace AcousticOrbSpace :=
  (1 : CMatrix (Qubit × Option Level) (Qubit × Option Level)) ⊗ₖ siteSwapMat arm

/-- Acoustic contact acting strictly on one designated orbital `o : Orbital`. -/
def acousticOrbBlock (o : Orbital) (v : Level → ℝ) :
    CMatrix AcousticOrbSpace AcousticOrbSpace :=
  Matrix.blockDiagonal fun o' : Orbital =>
    if o' = o then includeVac (AcousticWord.aim v) else 1

theorem centralAcousticIdeal_eq_block0 (v : Level → ℝ) :
    centralAcousticIdeal v = acousticOrbBlock (0 : Orbital) v := by
  ext ⟨q₁, o₁⟩ ⟨q₂, o₂⟩
  simp [centralAcousticIdeal, acousticOrbBlock, centralOrbital]

theorem includeVac_aim_unitary (v : Level → ℝ) :
    includeVac (AcousticWord.aim v) ∈ Matrix.unitaryGroup (Qubit × Option Level) ℂ := by
  have ha : AcousticWord.aim v ∈ unitary Bank := by
    simpa [AcousticWord.aim] using TangentControls.pure (AcousticWord.profile v).skew 1
  rw [Matrix.mem_unitaryGroup_iff']
  apply blockDiagonal_isEncoding
  intro j
  cases j with
  | none => simp [IsEncoding]
  | some i =>
      have hi : (AcousticWord.aim v i)ᴴ * AcousticWord.aim v i = 1 :=
        congrFun (Unitary.mem_iff.mp ha).1 i
      exact hi

theorem includeVac_aim_isEncoding (v : Level → ℝ) :
    IsEncoding (includeVac (AcousticWord.aim v)) :=
  Matrix.mem_unitaryGroup_iff'.mp (includeVac_aim_unitary v)

theorem acousticTourUniform_isEncoding (v : Level → ℝ) :
    IsEncoding (includeVac (AcousticWord.aim v) ⊗ₖ (1 : CMatrix Orbital Orbital)) :=
  local_product_isometry _ _ (includeVac_aim_isEncoding v) (by simp [IsEncoding])

theorem acousticOrbShift_isEncoding (arm : Bool) : IsEncoding (acousticOrbShift arm) :=
  local_product_isometry _ _ (by simp [IsEncoding]) (equivFrame (siteSwapEquiv arm)).iso

theorem acousticOrbShift_sq (arm : Bool) :
    acousticOrbShift arm * acousticOrbShift arm = 1 := by
  unfold acousticOrbShift
  rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, siteSwapMat_sq, Matrix.one_kronecker_one]

/-- Exact orbital conjugation: conjugating the central-controlled acoustic contact by
`acousticOrbShift arm` moves the active contact from orbital `0` to `siteSwap arm 0`. -/
theorem acousticOrbShift_conj_central (arm : Bool) (v : Level → ℝ) :
    acousticOrbShift arm * centralAcousticIdeal v * acousticOrbShift arm =
      acousticOrbBlock (siteSwap arm 0) v := by
  ext ⟨a, o₁⟩ ⟨b, o₂⟩
  simp only [Matrix.mul_apply, acousticOrbShift, centralAcousticIdeal, acousticOrbBlock,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.blockDiagonal_apply,
    siteSwapMat, equivFrame, basisEncoding, siteSwapEquiv, Equiv.coe_fn_mk, centralOrbital,
    Finset.mem_singleton]
  rw [Finset.sum_eq_single (b, siteSwap arm o₂)]
  · rw [Finset.sum_eq_single (a, siteSwap arm o₁)]
    · have hsw : ∀ x, siteSwap arm x = 0 ↔ x = siteSwap arm 0 := fun x =>
        ⟨fun h => by rw [← h, siteSwap_invol], fun h => by rw [h, siteSwap_invol]⟩
      have heq : siteSwap arm o₁ = siteSwap arm o₂ ↔ o₁ = o₂ :=
        ⟨fun h => by simpa [siteSwap_invol] using congrArg (siteSwap arm) h,
         fun h => congrArg (siteSwap arm) h⟩
      simp [siteSwap_invol, hsw, heq]
    · intro x _ hx
      rcases x with ⟨ax, ox⟩
      by_cases ha : a = ax <;> by_cases ho : o₁ = siteSwap arm ox
      · exfalso; exact hx (by rw [← ha, ho, siteSwap_invol])
      · simp [ho]
      · simp [ha]
      · simp [ha]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  · intro x _ hx
    rcases x with ⟨bx, ox⟩
    by_cases hb : bx = b <;> by_cases ho : ox = siteSwap arm o₂
    · exfalso; exact hx (by rw [hb, ho])
    · simp [ho]
    · simp [hb]
    · simp [hb]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

/-- **Exact 7-Row Chronological Product Identity (`acousticTour_product_eq_uniform`):**
Multiplying the 7 chronological operations
`shift(-1), sound(0), shift(-1), sound(0), shift(+1), sound(0), shift(+1)`
applies `includeVac (AcousticWord.aim v)` **exactly once on every orbital** `o ∈ {0, 1, 2}`. -/
theorem acousticTour_product_eq_uniform (v : Level → ℝ) :
    (acousticOrbShift true * centralAcousticIdeal v * acousticOrbShift true) *
      centralAcousticIdeal v *
      (acousticOrbShift false * centralAcousticIdeal v * acousticOrbShift false) =
      includeVac (AcousticWord.aim v) ⊗ₖ (1 : CMatrix Orbital Orbital) := by
  rw [acousticOrbShift_conj_central true v, acousticOrbShift_conj_central false v,
    centralAcousticIdeal_eq_block0 v]
  unfold acousticOrbBlock
  rw [← Matrix.blockDiagonal_mul, ← Matrix.blockDiagonal_mul]
  ext ⟨a, o₁⟩ ⟨b, o₂⟩
  simp only [Matrix.blockDiagonal_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
  have h1 : siteSwap false 0 = (1 : Orbital) := rfl
  have h2 : siteSwap true 0 = (2 : Orbital) := rfl
  rw [h1, h2]
  fin_cases o₁ <;> fin_cases o₂ <;> simp

/-! ### Section 2: Action on Vacuum, Selected Doublet, and Other Doublets -/

/-- Helper: action of `includeVac (aim v) ⊗ₖ 1` on any basis vector `ket ((q, j), o)`. -/
theorem acousticTour_uniform_mulVec (v : Level → ℝ) (q : Qubit) (j : Option Level) (o : Orbital) :
    (includeVac (AcousticWord.aim v) ⊗ₖ (1 : CMatrix Orbital Orbital)) *ᵥ
      OccupiedContact.ket ((q, j), o) =
      fun x => if x.2 = o ∧ x.1.2 = j then
        (match j with | none => (1 : Spin) | some i => AcousticWord.aim v i) x.1.1 q else 0 := by
  ext ⟨⟨q', j'⟩, o'⟩
  simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Matrix.one_apply,
    includeVac, Matrix.blockDiagonal_apply, OccupiedContact.ket, Pi.single_apply]
  rw [Finset.sum_eq_single ((q, j), o)]
  · by_cases ho : o' = o
    · subst ho
      by_cases hj : j' = j
      · subst hj; simp; rfl
      · simp [hj]
    · simp [ho]
  · intro x _ hx; simp [hx]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

/-- For any `v : Level → ℝ`, the 7-row acoustic tour preserves the vacuum identically on every orbital. -/
theorem acousticTour_preserves_vacuum (v : Level → ℝ) (q : Qubit) (o : Orbital) :
    (includeVac (AcousticWord.aim v) ⊗ₖ (1 : CMatrix Orbital Orbital)) *ᵥ
      OccupiedContact.ket ((q, (none : Option Level)), o) =
      OccupiedContact.ket ((q, (none : Option Level)), o) := by
  rw [acousticTour_uniform_mulVec]
  ext ⟨⟨q', j'⟩, o'⟩
  by_cases h : ((q', j'), o') = ((q, none), o)
  · cases h; simp [OccupiedContact.ket]
  · simp only [OccupiedContact.ket, Pi.single_apply, if_neg h]
    split_ifs with hcond
    · rcases hcond with ⟨rfl, rfl⟩
      have hq : q' ≠ q := fun hq => h (by simp [hq])
      simp [hq]
    · rfl

/-- For `v = CarrierEcho.visit k`, the 7-row JC tour flips the selected doublet `k` with exact
phase `-i` ONCE on every orbital `o : Orbital`. -/
theorem acousticTour_visit_selected_doublet (k : Level) (q : Qubit) (o : Orbital) :
    (includeVac (AcousticWord.aim (CarrierEcho.visit k)) ⊗ₖ (1 : CMatrix Orbital Orbital)) *ᵥ
      OccupiedContact.ket ((q, some k), o) =
      (-Complex.I) • OccupiedContact.ket ((1 - q, some k), o) := by
  rw [acousticTour_uniform_mulVec]
  ext ⟨⟨q', j'⟩, o'⟩
  simp only [Pi.smul_apply, OccupiedContact.ket, Pi.single_apply, smul_eq_mul]
  by_cases ho : o' = o
  · subst ho
    by_cases hj : j' = some k
    · subst hj
      rw [if_pos ⟨rfl, rfl⟩, CarrierEcho.edge k k, if_pos rfl]
      fin_cases q <;> fin_cases q' <;> simp [PeriodMatchedSelector.X]
    · simp [hj]
  · simp [ho]

/-- For `v = CarrierEcho.visit k`, the 7-row JC tour fixes every non-selected doublet `i ≠ k`
on every orbital. -/
theorem acousticTour_visit_other_doublet (k i : Level) (hi : i ≠ k) (q : Qubit) (o : Orbital) :
    (includeVac (AcousticWord.aim (CarrierEcho.visit k)) ⊗ₖ (1 : CMatrix Orbital Orbital)) *ᵥ
      OccupiedContact.ket ((q, some i), o) =
      OccupiedContact.ket ((q, some i), o) := by
  rw [acousticTour_uniform_mulVec]
  ext ⟨⟨q', j'⟩, o'⟩
  simp only [OccupiedContact.ket, Pi.single_apply]
  by_cases ho : o' = o
  · subst ho
    by_cases hj : j' = some i
    · subst hj
      rw [if_pos ⟨rfl, rfl⟩, CarrierEcho.edge k i, if_neg hi]
      fin_cases q <;> fin_cases q' <;> simp
    · simp [hj]
  · simp [ho]

/-- For `v = CarrierEcho.reverseAbove k`, the 7-row sign tour multiplies doublet `i` by
`CarrierEcho.sgn k (i.val + 1)` on every orbital while preserving the vacuum. -/
theorem acousticTour_sign_doublet (k i : Level) (q : Qubit) (o : Orbital) :
    (includeVac (AcousticWord.aim (CarrierEcho.reverseAbove k)) ⊗ₖ (1 : CMatrix Orbital Orbital)) *ᵥ
      OccupiedContact.ket ((q, some i), o) =
      CarrierEcho.sgn k (i.val + 1) • OccupiedContact.ket ((q, some i), o) := by
  rw [acousticTour_uniform_mulVec]
  ext ⟨⟨q', j'⟩, o'⟩
  simp only [Pi.smul_apply, OccupiedContact.ket, Pi.single_apply, smul_eq_mul]
  by_cases ho : o' = o
  · subst ho
    by_cases hj : j' = some i
    · subst hj
      rw [if_pos ⟨rfl, rfl⟩, CarrierEcho.sign k i]
      fin_cases q <;> fin_cases q' <;> simp
    · simp [hj]
  · simp [ho]

/-! ### Section 3: Discriminating Witnesses Against Uncontrolled Substitution (B-1RR) -/

/-- **Inactive-Orbital Discriminating Witness:**
Starting on central orbital `0` in doublet `k` state `|1, some k⟩`, row 0 (`("I-W", -1)`) moves it
to inactive orbital `1`. Row 1 (`centralAcousticIdeal (visit k)`) leaves it strictly UNCHANGED,
whereas uncontrolled `includeVac (aim (visit k)) ⊗ₖ 1` flips it to `-i • |0, some k, orb = 1⟩ ≠ |1, some k, orb = 1⟩`. -/
theorem centralAcoustic_vs_uncontrolled_inactive_orbital (k : Level) :
    let ψ_shifted := acousticOrbShift false *ᵥ OccupiedContact.ket (((1 : Qubit), some k), (0 : Orbital))
    ψ_shifted = OccupiedContact.ket (((1 : Qubit), some k), (1 : Orbital)) ∧
    centralAcousticIdeal (CarrierEcho.visit k) *ᵥ ψ_shifted =
      OccupiedContact.ket (((1 : Qubit), some k), (1 : Orbital)) ∧
    (includeVac (AcousticWord.aim (CarrierEcho.visit k)) ⊗ₖ (1 : CMatrix Orbital Orbital)) *ᵥ ψ_shifted =
      (-Complex.I) • OccupiedContact.ket (((0 : Qubit), some k), (1 : Orbital)) ∧
    centralAcousticIdeal (CarrierEcho.visit k) *ᵥ ψ_shifted ≠
      (includeVac (AcousticWord.aim (CarrierEcho.visit k)) ⊗ₖ (1 : CMatrix Orbital Orbital)) *ᵥ ψ_shifted := by
  have hshift : acousticOrbShift false *ᵥ OccupiedContact.ket (((1 : Qubit), some k), (0 : Orbital)) =
      OccupiedContact.ket (((1 : Qubit), some k), (1 : Orbital)) := by
    ext ⟨⟨q', j'⟩, o'⟩
    simp only [Matrix.mulVec, dotProduct, acousticOrbShift, Matrix.kroneckerMap_apply,
      Matrix.one_apply, siteSwapMat, equivFrame, basisEncoding, siteSwapEquiv, Equiv.coe_fn_mk,
      OccupiedContact.ket, Pi.single_apply]
    rw [Finset.sum_eq_single (((1 : Qubit), some k), (0 : Orbital))]
    · fin_cases o' <;> simp [siteSwap]
    · intro x _ hx; simp [hx]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  have hctrl : centralAcousticIdeal (CarrierEcho.visit k) *ᵥ
      OccupiedContact.ket (((1 : Qubit), some k), (1 : Orbital)) =
      OccupiedContact.ket (((1 : Qubit), some k), (1 : Orbital)) := by
    ext ⟨⟨q', j'⟩, o'⟩
    simp only [Matrix.mulVec, dotProduct, centralAcousticIdeal, Matrix.blockDiagonal_apply,
      centralOrbital, Finset.mem_singleton, OccupiedContact.ket, Pi.single_apply]
    rw [Finset.sum_eq_single (((1 : Qubit), some k), (1 : Orbital))]
    · fin_cases o' <;> simp [Matrix.one_apply]
    · intro x _ hx; simp [hx]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  have hunctrl : (includeVac (AcousticWord.aim (CarrierEcho.visit k)) ⊗ₖ (1 : CMatrix Orbital Orbital)) *ᵥ
      OccupiedContact.ket (((1 : Qubit), some k), (1 : Orbital)) =
      (-Complex.I) • OccupiedContact.ket (((0 : Qubit), some k), (1 : Orbital)) := by
    simpa using acousticTour_visit_selected_doublet k (1 : Qubit) (1 : Orbital)
  refine ⟨hshift, by rw [hshift]; exact hctrl, by rw [hshift]; exact hunctrl, ?_⟩
  rw [hshift, hctrl, hunctrl]
  intro heq
  have h1 := congrFun heq (((1 : Qubit), some k), (1 : Orbital))
  simp [OccupiedContact.ket] at h1

/-- **Vacuum/Doublet Coherence Discriminating Witness:**
On the coherent superposition `ψ_coh = (|0, vac, 0⟩ + |1, some k, 0⟩) / √2`, the genuine 7-row
central-controlled tour produces off-diagonal vacuum/doublet coherence `-i / 2`, whereas applying
the uncontrolled contact three times across the 3 visits produces `(-i X)^3 = (+i) X`, giving
off-diagonal coherence `+i / 2 ≠ -i / 2`. -/
theorem acousticTour_vs_uncontrolled_cube_coherence (k : Level) :
    let U_tour := (acousticOrbShift true * centralAcousticIdeal (CarrierEcho.visit k) * acousticOrbShift true) *
        centralAcousticIdeal (CarrierEcho.visit k) *
        (acousticOrbShift false * centralAcousticIdeal (CarrierEcho.visit k) * acousticOrbShift false)
    let U_unctrl := includeVac (AcousticWord.aim (CarrierEcho.visit k)) ⊗ₖ (1 : CMatrix Orbital Orbital)
    let ψ_vac := OccupiedContact.ket (((0 : Qubit), (none : Option Level)), (0 : Orbital))
    let ψ_exc := OccupiedContact.ket (((1 : Qubit), some k), (0 : Orbital))
    let ψ_coh : AcousticOrbSpace → ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ) • (ψ_vac + ψ_exc)
    (Matrix.vecMulVec (U_tour *ᵥ ψ_coh) (star (U_tour *ᵥ ψ_coh)))
        (((0 : Qubit), some k), (0 : Orbital)) (((0 : Qubit), (none : Option Level)), (0 : Orbital)) =
      -Complex.I / 2 ∧
    (Matrix.vecMulVec ((U_unctrl * U_unctrl * U_unctrl) *ᵥ ψ_coh)
        (star ((U_unctrl * U_unctrl * U_unctrl) *ᵥ ψ_coh)))
        (((0 : Qubit), some k), (0 : Orbital)) (((0 : Qubit), (none : Option Level)), (0 : Orbital)) =
      Complex.I / 2 ∧
    Matrix.vecMulVec (U_tour *ᵥ ψ_coh) (star (U_tour *ᵥ ψ_coh)) ≠
      Matrix.vecMulVec ((U_unctrl * U_unctrl * U_unctrl) *ᵥ ψ_coh)
        (star ((U_unctrl * U_unctrl * U_unctrl) *ᵥ ψ_coh)) := by
  intro U_tour U_unctrl ψ_vac ψ_exc ψ_coh
  let ψ_out := OccupiedContact.ket (((0 : Qubit), some k), (0 : Orbital))
  have hU : U_tour = U_unctrl := acousticTour_product_eq_uniform (CarrierEcho.visit k)
  have hvac : U_unctrl *ᵥ ψ_vac = ψ_vac :=
    acousticTour_preserves_vacuum (CarrierEcho.visit k) 0 0
  have hexc1 : U_unctrl *ᵥ ψ_exc = (-Complex.I) • ψ_out := by
    simpa [ψ_exc, ψ_out] using acousticTour_visit_selected_doublet k 1 0
  have hexc0 : U_unctrl *ᵥ ψ_out = (-Complex.I) • ψ_exc := by
    simpa [ψ_exc, ψ_out] using acousticTour_visit_selected_doublet k 0 0
  have htour_vec : U_tour *ᵥ ψ_coh = ((1 / Real.sqrt 2 : ℝ) : ℂ) • (ψ_vac + (-Complex.I) • ψ_out) := by
    rw [hU, Matrix.mulVec_smul, Matrix.mulVec_add, hvac, hexc1]
  have hcube_vec : (U_unctrl * U_unctrl * U_unctrl) *ᵥ ψ_coh =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) • (ψ_vac + Complex.I • ψ_out) := by
    rw [Matrix.mulVec_smul, Matrix.mulVec_add]
    have h1 : (U_unctrl * U_unctrl * U_unctrl) *ᵥ ψ_vac = ψ_vac := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hvac, hvac, hvac]
    have h2 : (U_unctrl * U_unctrl * U_unctrl) *ᵥ ψ_exc = Complex.I • ψ_out := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hexc1,
        Matrix.mulVec_smul, hexc0, Matrix.mulVec_smul, Matrix.mulVec_smul, hexc1, smul_smul, smul_smul]
      congr 1
      calc (-Complex.I) * (-Complex.I) * (-Complex.I)
          = -(Complex.I * Complex.I) * Complex.I := by ring
        _ = Complex.I := by simp [Complex.I_mul_I]
    rw [h1, h2]
  have hsq : (((1 / Real.sqrt 2 : ℝ) : ℂ)) * (((1 / Real.sqrt 2 : ℝ) : ℂ)) = (1 / 2 : ℂ) := by
    rw [← Complex.ofReal_mul, one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]
    push_cast; rfl
  have hne1 : (((0 : Qubit), some k), (0 : Orbital)) ≠ (((0 : Qubit), (none : Option Level)), (0 : Orbital)) := by
    simp
  have hne2 : (((0 : Qubit), (none : Option Level)), (0 : Orbital)) ≠ (((0 : Qubit), some k), (0 : Orbital)) := by
    simp
  have hcoh1 : (Matrix.vecMulVec (U_tour *ᵥ ψ_coh) (star (U_tour *ᵥ ψ_coh)))
      (((0 : Qubit), some k), (0 : Orbital)) (((0 : Qubit), (none : Option Level)), (0 : Orbital)) =
      -Complex.I / 2 := by
    rw [htour_vec]
    simp only [Matrix.vecMulVec_apply, Pi.star_apply, Pi.smul_apply, Pi.add_apply,
      ψ_vac, ψ_out, OccupiedContact.ket, Pi.single_apply, smul_eq_mul,
      hne1, hne2, ↓reduceIte, zero_add, add_zero, mul_one, mul_zero,
      Complex.star_def, Complex.conj_ofReal]
    calc (((1 / Real.sqrt 2 : ℝ) : ℂ) * -Complex.I) * ((1 / Real.sqrt 2 : ℝ) : ℂ)
        = ((((1 / Real.sqrt 2 : ℝ) : ℂ)) * (((1 / Real.sqrt 2 : ℝ) : ℂ))) * (-Complex.I) := by ring
      _ = -Complex.I / 2 := by rw [hsq]; ring
  have hcoh2 : (Matrix.vecMulVec ((U_unctrl * U_unctrl * U_unctrl) *ᵥ ψ_coh)
      (star ((U_unctrl * U_unctrl * U_unctrl) *ᵥ ψ_coh)))
      (((0 : Qubit), some k), (0 : Orbital)) (((0 : Qubit), (none : Option Level)), (0 : Orbital)) =
      Complex.I / 2 := by
    rw [hcube_vec]
    simp only [Matrix.vecMulVec_apply, Pi.star_apply, Pi.smul_apply, Pi.add_apply,
      ψ_vac, ψ_out, OccupiedContact.ket, Pi.single_apply, smul_eq_mul,
      hne1, hne2, ↓reduceIte, zero_add, add_zero, mul_one, mul_zero,
      Complex.star_def, Complex.conj_ofReal]
    calc (((1 / Real.sqrt 2 : ℝ) : ℂ) * Complex.I) * ((1 / Real.sqrt 2 : ℝ) : ℂ)
        = ((((1 / Real.sqrt 2 : ℝ) : ℂ)) * (((1 / Real.sqrt 2 : ℝ) : ℂ))) * Complex.I := by ring
      _ = Complex.I / 2 := by rw [hsq]; ring
  refine ⟨hcoh1, hcoh2, ?_⟩
  intro heq
  have hpt := congrFun (congrFun heq (((0 : Qubit), some k), (0 : Orbital)))
    (((0 : Qubit), (none : Option Level)), (0 : Orbital))
  rw [hcoh1, hcoh2] at hpt
  have hI : Complex.I = 0 := by linear_combination -hpt
  exact Complex.I_ne_zero hI

/-! ### Section 4: Complete 7-Row Chronological `Word p lo (lo + 7)` Acoustic Tour -/

private def acAssoc (R : Type) : (R × (Qubit × Option Level)) × Orbital ≃ R × AcousticOrbSpace :=
  Equiv.prodAssoc R (Qubit × Option Level) Orbital

private theorem acAssoc_push_orbitalShift {R J : Type} [Fintype R] [DecidableEq R]
    [Fintype J] [DecidableEq J] (p : Accuracy) (arm : Bool) (u : ℝ)
    (hu : |u - (-π / 2)| ≤ radius p (1 - siteSwapMat arm)
      (one_sub_hermitian (siteSwapMat_hermitian arm)) (-π / 2))
    (ρ : Density (R × AcousticOrbSpace)) (A : Frame (R × AcousticOrbSpace) J) :
    let B : Frame ((R × (Qubit × Option Level)) × Orbital) J := frameComp (equivFrame (acAssoc R)) A
    let ρ' : Density ((R × (Qubit × Option Level)) × Orbital) := (equivFrame (acAssoc R).symm).push ρ
    B.push ρ' = A.push ρ ∧
    B.push (changed (issued_orbitalShift p arm u hu) ρ') =
      A.push (ρ.encode ((1 : CMatrix R R) ⊗ₖ acousticOrbShift arm)
        (local_product_isometry _ _ (by simp [IsEncoding]) (acousticOrbShift_isEncoding arm))) := by
  intro B ρ'
  have hV : (equivFrame (acAssoc R).symm).V = (equivFrame (acAssoc R)).Vᴴ := by
    ext a b; simp only [equivFrame, basisEncoding, Matrix.conjTranspose_apply]
    by_cases h : a = (acAssoc R).symm b
    · subst h; simp
    · have h2 : b ≠ (acAssoc R) a := fun hb => h (by simp [hb]); simp [h, h2]
  have h1 : (equivFrame (acAssoc R)).V * (equivFrame (acAssoc R).symm).V = 1 := by
    ext x y
    simp only [equivFrame, basisEncoding, Matrix.mul_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single ((acAssoc R).symm y)]
    · simp
    · intro k _ hk; simp [hk]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  have h2 : (equivFrame (acAssoc R).symm).Vᴴ * (equivFrame (acAssoc R)).Vᴴ = 1 := by
    rw [← Matrix.conjTranspose_mul, h1, Matrix.conjTranspose_one]
  constructor
  · apply density_eq_of_matrix_eq
    change (A.V * (equivFrame (acAssoc R)).V) *
        ((equivFrame (acAssoc R).symm).V * ρ.matrix * (equivFrame (acAssoc R).symm).Vᴴ) *
        (A.V * (equivFrame (acAssoc R)).V)ᴴ = A.V * ρ.matrix * A.Vᴴ
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (equivFrame (acAssoc R)).V (equivFrame (acAssoc R).symm).V, h1, Matrix.one_mul,
      ← Matrix.mul_assoc (equivFrame (acAssoc R).symm).Vᴴ (equivFrame (acAssoc R)).Vᴴ, h2, Matrix.one_mul]
  · apply density_eq_of_matrix_eq
    have hconj : (equivFrame (acAssoc R)).V *
        ((1 : CMatrix (R × (Qubit × Option Level)) (R × (Qubit × Option Level))) ⊗ₖ siteSwapMat arm) *
        (equivFrame (acAssoc R).symm).V = (1 : CMatrix R R) ⊗ₖ acousticOrbShift arm := by
      ext ⟨r₁, ⟨q₁, o₁⟩⟩ ⟨r₂, ⟨q₂, o₂⟩⟩
      simp only [Matrix.mul_apply, equivFrame, basisEncoding, acousticOrbShift,
        Matrix.kroneckerMap_apply, Matrix.one_apply, acAssoc, Equiv.prodAssoc_apply,
        Equiv.prodAssoc_symm_apply]
      rw [Finset.sum_eq_single ((r₂, q₂), o₂)]
      · rw [Finset.sum_eq_single ((r₁, q₁), o₁)]
        · by_cases hr : r₁ = r₂ <;> by_cases hq : q₁ = q₂ <;> simp [hr, hq, Prod.ext_iff]
        · intro x _ hx
          rcases x with ⟨⟨rx, qx⟩, ox⟩
          by_cases h1 : r₁ = rx <;> by_cases h2 : q₁ = qx <;> by_cases h3 : o₁ = ox
          · exfalso; exact hx (by simp [h1, h2, h3])
          · simp [h1, h2, h3]
          · simp [h1, h2]
          · simp [h1, h2]
          · simp [h1]
          · simp [h1]
          · simp [h1]
          · simp [h1]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      · intro x _ hx; simp [hx]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    have hconjH : (equivFrame (acAssoc R).symm).Vᴴ *
        ((1 : CMatrix (R × (Qubit × Option Level)) (R × (Qubit × Option Level))) ⊗ₖ siteSwapMat arm)ᴴ *
        (equivFrame (acAssoc R)).Vᴴ = ((1 : CMatrix R R) ⊗ₖ acousticOrbShift arm)ᴴ := by
      rw [← hconj]; simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    change (A.V * (equivFrame (acAssoc R)).V) *
        (((1 : CMatrix (R × (Qubit × Option Level)) (R × (Qubit × Option Level))) ⊗ₖ siteSwapMat arm) *
          ((equivFrame (acAssoc R).symm).V * ρ.matrix * (equivFrame (acAssoc R).symm).Vᴴ) *
          ((1 : CMatrix (R × (Qubit × Option Level)) (R × (Qubit × Option Level))) ⊗ₖ siteSwapMat arm)ᴴ) *
        (A.V * (equivFrame (acAssoc R)).V)ᴴ =
      A.V * (((1 : CMatrix R R) ⊗ₖ acousticOrbShift arm) * ρ.matrix *
        ((1 : CMatrix R R) ⊗ₖ acousticOrbShift arm)ᴴ) * A.Vᴴ
    calc (A.V * (equivFrame (acAssoc R)).V) *
          (((1 : CMatrix (R × (Qubit × Option Level)) (R × (Qubit × Option Level))) ⊗ₖ siteSwapMat arm) *
            ((equivFrame (acAssoc R).symm).V * ρ.matrix * (equivFrame (acAssoc R).symm).Vᴴ) *
            ((1 : CMatrix (R × (Qubit × Option Level)) (R × (Qubit × Option Level))) ⊗ₖ siteSwapMat arm)ᴴ) *
          (A.V * (equivFrame (acAssoc R)).V)ᴴ
        = A.V * (((equivFrame (acAssoc R)).V *
            ((1 : CMatrix (R × (Qubit × Option Level)) (R × (Qubit × Option Level))) ⊗ₖ siteSwapMat arm) *
            (equivFrame (acAssoc R).symm).V) * ρ.matrix *
            ((equivFrame (acAssoc R).symm).Vᴴ *
            ((1 : CMatrix (R × (Qubit × Option Level)) (R × (Qubit × Option Level))) ⊗ₖ siteSwapMat arm)ᴴ *
            (equivFrame (acAssoc R)).Vᴴ)) * A.Vᴴ := by
          simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = A.V * (((1 : CMatrix R R) ⊗ₖ acousticOrbShift arm) * ρ.matrix *
            ((1 : CMatrix R R) ⊗ₖ acousticOrbShift arm)ᴴ) * A.Vᴴ := by
          rw [hconj, hconjH]

private theorem density_encode_congr_ac {I : Type} [Fintype I] [DecidableEq I] (ρ : Density I)
    {U V : CMatrix I I} (hU : IsEncoding U) (hV : IsEncoding V) (h : U = V) :
    ρ.encode U hU = ρ.encode V hV := by subst h; rfl

/-- Complete 7-pulse bundle for ONE physical acoustic tour (`lo .. lo+6`):
4 orbital shifts (`lo, lo+2, lo+4, lo+6`), 3 central-controlled acoustic contacts (`lo+1, lo+3, lo+5`),
and 3 `.heldContact` normal-price occurrences bound strictly to `lo+1, lo+3, lo+5`. -/
structure AcousticTourPulses (p : Accuracy) (lo : ℕ) (v : Level → ℝ)
    {R J : Type} [Fintype R] [DecidableEq R] [Fintype J] [DecidableEq J]
    (ρ : Density (R × AcousticOrbSpace)) (A : Frame (R × AcousticOrbSpace) J) where
  u₀ : ℝ
  hu₀ : |u₀ - (-π / 2)| ≤ radius p (1 - siteSwapMat false) (one_sub_hermitian (siteSwapMat_hermitian false)) (-π / 2)
  ang₁ : Fin (count p v) → ℝ
  hang₁ : ‖ang₁ - angles p v‖ < width p v
  L₁ : Type
  [fL₁ : Fintype L₁]
  E₁ : KrausFamily J J L₁
  e₁ : NormalPriceEntry
  he₁ : e₁.category = .heldContact
  hrow₁ : e₁.rowIndex = lo + 1
  u₂ : ℝ
  hu₂ : |u₂ - (-π / 2)| ≤ radius p (1 - siteSwapMat false) (one_sub_hermitian (siteSwapMat_hermitian false)) (-π / 2)
  ang₃ : Fin (count p v) → ℝ
  hang₃ : ‖ang₃ - angles p v‖ < width p v
  L₃ : Type
  [fL₃ : Fintype L₃]
  E₃ : KrausFamily J J L₃
  e₃ : NormalPriceEntry
  he₃ : e₃.category = .heldContact
  hrow₃ : e₃.rowIndex = lo + 3
  u₄ : ℝ
  hu₄ : |u₄ - (-π / 2)| ≤ radius p (1 - siteSwapMat true) (one_sub_hermitian (siteSwapMat_hermitian true)) (-π / 2)
  ang₅ : Fin (count p v) → ℝ
  hang₅ : ‖ang₅ - angles p v‖ < width p v
  L₅ : Type
  [fL₅ : Fintype L₅]
  E₅ : KrausFamily J J L₅
  e₅ : NormalPriceEntry
  he₅ : e₅.category = .heldContact
  hrow₅ : e₅.rowIndex = lo + 5
  u₆ : ℝ
  hu₆ : |u₆ - (-π / 2)| ≤ radius p (1 - siteSwapMat true) (one_sub_hermitian (siteSwapMat_hermitian true)) (-π / 2)
  hfield₁ : normal (E₁.apply (A.push (ρ.encode ((1 : CMatrix R R) ⊗ₖ acousticOrbShift false)
      (local_product_isometry _ _ (by simp [IsEncoding]) (acousticOrbShift_isEncoding false)))))
    (A.push (labState (issued_centralAcoustic p v ang₁ hang₁)
      (ρ.encode ((1 : CMatrix R R) ⊗ₖ acousticOrbShift false)
        (local_product_isometry _ _ (by simp [IsEncoding]) (acousticOrbShift_isEncoding false))))) e₁.price
  hfield₃ : normal (E₃.apply (A.push ((changed (issued_centralAcoustic p v ang₁ hang₁)
      (ρ.encode ((1 : CMatrix R R) ⊗ₖ acousticOrbShift false)
        (local_product_isometry _ _ (by simp [IsEncoding]) (acousticOrbShift_isEncoding false)))).encode
      ((1 : CMatrix R R) ⊗ₖ acousticOrbShift false)
      (local_product_isometry _ _ (by simp [IsEncoding]) (acousticOrbShift_isEncoding false)))))
    (A.push (labState (issued_centralAcoustic p v ang₃ hang₃)
      ((changed (issued_centralAcoustic p v ang₁ hang₁)
        (ρ.encode ((1 : CMatrix R R) ⊗ₖ acousticOrbShift false)
          (local_product_isometry _ _ (by simp [IsEncoding]) (acousticOrbShift_isEncoding false)))).encode
        ((1 : CMatrix R R) ⊗ₖ acousticOrbShift false)
        (local_product_isometry _ _ (by simp [IsEncoding]) (acousticOrbShift_isEncoding false))))) e₃.price
  hfield₅ : normal (E₅.apply (A.push ((changed (issued_centralAcoustic p v ang₃ hang₃)
      ((changed (issued_centralAcoustic p v ang₁ hang₁)
        (ρ.encode ((1 : CMatrix R R) ⊗ₖ acousticOrbShift false)
          (local_product_isometry _ _ (by simp [IsEncoding]) (acousticOrbShift_isEncoding false)))).encode
        ((1 : CMatrix R R) ⊗ₖ acousticOrbShift false)
        (local_product_isometry _ _ (by simp [IsEncoding]) (acousticOrbShift_isEncoding false)))).encode
      ((1 : CMatrix R R) ⊗ₖ acousticOrbShift true)
      (local_product_isometry _ _ (by simp [IsEncoding]) (acousticOrbShift_isEncoding true)))))
    (A.push (labState (issued_centralAcoustic p v ang₅ hang₅)
      ((changed (issued_centralAcoustic p v ang₃ hang₃)
        ((changed (issued_centralAcoustic p v ang₁ hang₁)
          (ρ.encode ((1 : CMatrix R R) ⊗ₖ acousticOrbShift false)
            (local_product_isometry _ _ (by simp [IsEncoding]) (acousticOrbShift_isEncoding false)))).encode
          ((1 : CMatrix R R) ⊗ₖ acousticOrbShift false)
          (local_product_isometry _ _ (by simp [IsEncoding]) (acousticOrbShift_isEncoding false)))).encode
        ((1 : CMatrix R R) ⊗ₖ acousticOrbShift true)
        (local_product_isometry _ _ (by simp [IsEncoding]) (acousticOrbShift_isEncoding true))))) e₅.price

attribute [instance] AcousticTourPulses.fL₁ AcousticTourPulses.fL₃ AcousticTourPulses.fL₅

/-- **FIRST DISCRIMINATING CHECKPOINT (`A3.4-RRR.1` — `acousticTourWord`):**
Builds the complete 7-row physical acoustic tour `[lo, lo+7)` directly from 4 `WordStep.orbitalShift`
steps (`lo, lo+2, lo+4, lo+6`) and 3 central-controlled `WordStep.acousticReset` steps
(`lo+1, lo+3, lo+5`), with exact charge **`7`**, exact 3 `.heldContact` occurrences
`[e₁, e₃, e₅]`, arbitrary untouched reference `R`, and exact uniform clean output
`includeVac (AcousticWord.aim v) ⊗ₖ 1_Orb`. -/
def acousticTourWord {p : Accuracy} {lo : ℕ} {v : Level → ℝ}
    {R J : Type} [Fintype R] [DecidableEq R] [Fintype J] [DecidableEq J]
    (ρ : Density (R × AcousticOrbSpace)) (A : Frame (R × AcousticOrbSpace) J)
    (tour : AcousticTourPulses p lo v ρ A) :
    Word p lo (lo + 7) (A.push ρ)
      (A.push (ρ.encode ((1 : CMatrix R R) ⊗ₖ (includeVac (AcousticWord.aim v) ⊗ₖ (1 : CMatrix Orbital Orbital)))
        (local_product_isometry _ _ (by simp [IsEncoding]) (acousticTourUniform_isEncoding v))))
      7 [tour.e₁, tour.e₃, tour.e₅] := by
  let B : Frame ((R × (Qubit × Option Level)) × Orbital) J := frameComp (equivFrame (acAssoc R)) A
  let hShF : IsEncoding ((1 : CMatrix R R) ⊗ₖ acousticOrbShift false) :=
    local_product_isometry _ _ (by simp [IsEncoding]) (acousticOrbShift_isEncoding false)
  let hShT : IsEncoding ((1 : CMatrix R R) ⊗ₖ acousticOrbShift true) :=
    local_product_isometry _ _ (by simp [IsEncoding]) (acousticOrbShift_isEncoding true)
  let ρ₁ := ρ.encode ((1 : CMatrix R R) ⊗ₖ acousticOrbShift false) hShF
  let ρ₂ := changed (issued_centralAcoustic p v tour.ang₁ tour.hang₁) ρ₁
  let ρ₃ := ρ₂.encode ((1 : CMatrix R R) ⊗ₖ acousticOrbShift false) hShF
  let ρ₄ := changed (issued_centralAcoustic p v tour.ang₃ tour.hang₃) ρ₃
  let ρ₅ := ρ₄.encode ((1 : CMatrix R R) ⊗ₖ acousticOrbShift true) hShT
  let ρ₆ := changed (issued_centralAcoustic p v tour.ang₅ tour.hang₅) ρ₅
  let ρ₇ := ρ₆.encode ((1 : CMatrix R R) ⊗ₖ acousticOrbShift true) hShT
  have h0 := acAssoc_push_orbitalShift p false tour.u₀ tour.hu₀ ρ A
  have h2 := acAssoc_push_orbitalShift p false tour.u₂ tour.hu₂ ρ₂ A
  have h4 := acAssoc_push_orbitalShift p true tour.u₄ tour.hu₄ ρ₄ A
  have h6 := acAssoc_push_orbitalShift p true tour.u₆ tour.hu₆ ρ₆ A
  let s0 : WordStep p lo (lo + 1) (A.push ρ) (A.push ρ₁) 1 [] := by
    rw [← h0.1, ← h0.2]
    exact WordStep.orbitalShift lo false tour.u₀ tour.hu₀ ((equivFrame (acAssoc R).symm).push ρ) B
  let s1 : WordStep p (lo + 1) (lo + 2) (A.push ρ₁) (A.push ρ₂) 1 [tour.e₁] :=
    WordStep.acousticReset (lo + 1) v tour.ang₁ tour.hang₁ ρ₁ A tour.E₁
      tour.e₁ tour.he₁ tour.hrow₁ tour.hfield₁
  let s2 : WordStep p (lo + 2) (lo + 3) (A.push ρ₂) (A.push ρ₃) 1 [] := by
    rw [← h2.1, ← h2.2]
    exact WordStep.orbitalShift (lo + 2) false tour.u₂ tour.hu₂ ((equivFrame (acAssoc R).symm).push ρ₂) B
  let s3 : WordStep p (lo + 3) (lo + 4) (A.push ρ₃) (A.push ρ₄) 1 [tour.e₃] :=
    WordStep.acousticReset (lo + 3) v tour.ang₃ tour.hang₃ ρ₃ A tour.E₃
      tour.e₃ tour.he₃ tour.hrow₃ tour.hfield₃
  let s4 : WordStep p (lo + 4) (lo + 5) (A.push ρ₄) (A.push ρ₅) 1 [] := by
    rw [← h4.1, ← h4.2]
    exact WordStep.orbitalShift (lo + 4) true tour.u₄ tour.hu₄ ((equivFrame (acAssoc R).symm).push ρ₄) B
  let s5 : WordStep p (lo + 5) (lo + 6) (A.push ρ₅) (A.push ρ₆) 1 [tour.e₅] :=
    WordStep.acousticReset (lo + 5) v tour.ang₅ tour.hang₅ ρ₅ A tour.E₅
      tour.e₅ tour.he₅ tour.hrow₅ tour.hfield₅
  let s6 : WordStep p (lo + 6) (lo + 7) (A.push ρ₆) (A.push ρ₇) 1 [] := by
    rw [← h6.1, ← h6.2]
    exact WordStep.orbitalShift (lo + 6) true tour.u₆ tour.hu₆ ((equivFrame (acAssoc R).symm).push ρ₆) B
  have hclean : A.push ρ₇ =
      A.push (ρ.encode ((1 : CMatrix R R) ⊗ₖ (includeVac (AcousticWord.aim v) ⊗ₖ (1 : CMatrix Orbital Orbital)))
        (local_product_isometry _ _ (by simp [IsEncoding]) (acousticTourUniform_isEncoding v))) := by
    apply congrArg A.push
    simp only [ρ₇, ρ₆, ρ₅, ρ₄, ρ₃, ρ₂, ρ₁, changed]
    repeat rw [density_encode_mul]
    apply density_encode_congr_ac
    simp only [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_assoc]
    congr 1
    simpa [Matrix.mul_assoc] using acousticTour_product_eq_uniform v
  have w : Word p lo (lo + 7) (A.push ρ) (A.push ρ₇) 7 [tour.e₁, tour.e₃, tour.e₅] :=
    (Word.cons s0 (Word.cons s1 (Word.cons s2 (Word.cons s3
      (Word.cons s4 (Word.cons s5 (Word.cons s6 (Word.nil (lo + 7) (A.push ρ₇))))))))).castCost
      (by omega) (by simp)
  exact hclean ▸ w

end SixBirdsBH.Closure.Smoothness.ExecutedReplay
