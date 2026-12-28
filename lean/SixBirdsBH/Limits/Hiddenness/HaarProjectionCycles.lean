import SixBirdsBH.Limits.Hiddenness.HaarPermutationSpan
import SixBirdsBH.Limits.Hiddenness.HaarOrbitInputs

/-!
# Projector-Cycle Traces, Gram Identities, and Actual `frameHaar` Equations (A3.3b Module 1)

Establishes, for arbitrary finite `I` and `σ, π : Equiv.Perm (Fin 4)`:
1. Explicit conjugacy-class classification `Perm4Class` (`id`, `trans2`, `dbl2`, `cyc3`, `cyc4`)
   with cycle count `cycleCount4 σ` counting **all** cycles including fixed points (`4, 3, 2, 2, 1`),
   conjugation and inversion invariance, and constructive conjugacy `∃ τ, σ = τ * classRep c * τ⁻¹`.
2. Universal matrix trace identity on the 5 representatives, yielding:
   - `trace_copyPerm_mul_tensorPower_idempotent`: for any idempotent `P * P = P` with `Tr P = r`,
     `Matrix.trace (copyPermMatrix σ * tensorPower 4 P) = r ^ cycleCount4 σ`;
   - `trace_copyPerm`: `Matrix.trace (copyPermMatrix σ) = (Fintype.card I : ℂ) ^ cycleCount4 σ`;
   - `trace_copyPerm_conjTranspose_mul`: Gram matrix
     `Matrix.trace ((copyPermMatrix σ)ᴴ * copyPermMatrix π) = (Fintype.card I : ℂ) ^ cycleCount4 (σ⁻¹ * π)`.
3. **Actual `frameHaar` equations** on `M = HS.toMatrix (haarAverage (W := W) 4 (densityPower4s 1 ρ))`
   for any `HaarOrbitInputs.Orbit ρ r` (`0 < r`):
   `(r : ℂ) ^ 4 * Matrix.trace ((copyPermMatrix σ)ᴴ * M) = (r : ℂ) ^ cycleCount4 σ`,
   transported via the continuous `ℝ`-linear functional `v ↦ Tr(P_σᴴ * HS.toMatrix v)` and
   `kCopyAction_unitary_integrable` + `isProbabilityMeasure_frameHaar`.
4. **First Discriminating Checkpoint:** explicit evaluation on literal
   `haarAverage 4 (densityPower4s 1 ρ)` for the four-cycle (`r`) and double-transposition (`r^2`).
-/

noncomputable section

namespace SixBirdsBH.Limits.Hiddenness.HaarVariance

open Matrix SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Replica.Scrambling
open SixBirdsBH.Limits.Hiddenness.NativeGapMomentReturn
open SixBirdsBH.Limits.Hiddenness.HaarCommutant
open SixBirdsBH.Limits.Hiddenness.HaarOrbitInputs
open MeasureTheory
open scoped Matrix BigOperators

local instance haarVarMatrixMeasurable {I : Type*} [Fintype I] [DecidableEq I] :
    MeasurableSpace (Matrix I I ℂ) := borel _
local instance haarVarMatrixBorel {I : Type*} [Fintype I] [DecidableEq I] :
    BorelSpace (Matrix I I ℂ) := ⟨rfl⟩
local instance haarVarUnitaryCompact {I : Type*} [Fintype I] [DecidableEq I] :
    CompactSpace (Matrix.unitaryGroup I ℂ) := matrixUnitary_compact
local instance haarVarFrameHaarProb {I : Type*} [Fintype I] [DecidableEq I] :
    IsProbabilityMeasure (frameHaar (I := I)) := isProbabilityMeasure_frameHaar

/-! ### Section 1: `S_4` Conjugacy Classes, Cycle Counts (Including Fixed Points), and Representatives -/

/-- The five conjugacy classes of `S_4` in the order `(1^4), (2,1,1), (2,2), (3,1), (4)`. -/
inductive Perm4Class : Type
  | id
  | trans2
  | dbl2
  | cyc3
  | cyc4
  deriving DecidableEq, Repr

/-- Number of fixed points of `σ : Equiv.Perm (Fin 4)`. -/
def fixedCount4 (σ : Equiv.Perm (Fin 4)) : ℕ :=
  (Finset.univ.filter fun a : Fin 4 => σ a = a).card

/-- Number of elements of `Fin 4` belonging to a `2`-cycle of `σ`. -/
def twoCycleElems4 (σ : Equiv.Perm (Fin 4)) : ℕ :=
  (Finset.univ.filter fun a : Fin 4 => σ a ≠ a ∧ σ (σ a) = a).card

/-- Conjugacy class of `σ : Equiv.Perm (Fin 4)` determined by fixed-point and `2`-cycle counts. -/
def perm4Class (σ : Equiv.Perm (Fin 4)) : Perm4Class :=
  match fixedCount4 σ, twoCycleElems4 σ with
  | 4, _ => .id
  | 2, _ => .trans2
  | 1, _ => .cyc3
  | 0, 4 => .dbl2
  | _, _ => .cyc4

/-- Number of cycles of each conjugacy class of `S_4`, including fixed points. -/
def classCycles : Perm4Class → ℕ
  | .id => 4
  | .trans2 => 3
  | .dbl2 => 2
  | .cyc3 => 2
  | .cyc4 => 1

/-- Total cycle count of `σ : Equiv.Perm (Fin 4)`, including fixed points. -/
def cycleCount4 (σ : Equiv.Perm (Fin 4)) : ℕ :=
  classCycles (perm4Class σ)

/-- Canonical representatives of the five conjugacy classes of `S_4`:
`id`, `(0 1)`, `(0 1)(2 3)`, `(0 1 2)` (`0↦1↦2↦0`), and `(0 1 2 3)` (`0↦1↦2↦3↦0`). -/
def classRep : Perm4Class → Equiv.Perm (Fin 4)
  | .id => 1
  | .trans2 => Equiv.swap 0 1
  | .dbl2 => Equiv.swap 0 1 * Equiv.swap 2 3
  | .cyc3 => Equiv.swap 0 1 * Equiv.swap 1 2
  | .cyc4 => Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3

theorem fixedCount4_conj (σ τ : Equiv.Perm (Fin 4)) :
    fixedCount4 (τ * σ * τ⁻¹) = fixedCount4 σ := by
  unfold fixedCount4
  refine Finset.card_bij (fun a _ => τ⁻¹ a) ?_ ?_ ?_
  · intro a ha
    have hfix : (τ * σ * τ⁻¹) a = a := (Finset.mem_filter.mp ha).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    apply τ.injective
    simpa [Equiv.Perm.mul_apply, Equiv.Perm.inv_def] using hfix
  · intro a₁ _ a₂ _ h; exact τ⁻¹.injective h
  · intro b hb
    have hfix : σ b = b := (Finset.mem_filter.mp hb).2
    refine ⟨τ b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp [Equiv.Perm.inv_def]⟩
    simp [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, hfix]

theorem twoCycleElems4_conj (σ τ : Equiv.Perm (Fin 4)) :
    twoCycleElems4 (τ * σ * τ⁻¹) = twoCycleElems4 σ := by
  unfold twoCycleElems4
  refine Finset.card_bij (fun a _ => τ⁻¹ a) ?_ ?_ ?_
  · intro a ha
    obtain ⟨hne, hsq⟩ := (Finset.mem_filter.mp ha).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
    · intro heq; apply hne
      simpa [Equiv.Perm.mul_apply, Equiv.Perm.inv_def] using congrArg τ heq
    · apply τ.injective
      simpa [Equiv.Perm.mul_apply, Equiv.Perm.inv_def] using hsq
  · intro a₁ _ a₂ _ h; exact τ⁻¹.injective h
  · intro b hb
    obtain ⟨hne, hsq⟩ := (Finset.mem_filter.mp hb).2
    refine ⟨τ b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, by simp [Equiv.Perm.inv_def]⟩
    · intro heq; apply hne
      apply τ.injective
      simpa [Equiv.Perm.mul_apply, Equiv.Perm.inv_def] using heq
    · simp [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, hsq]

theorem perm4Class_conj (σ τ : Equiv.Perm (Fin 4)) :
    perm4Class (τ * σ * τ⁻¹) = perm4Class σ := by
  unfold perm4Class
  rw [fixedCount4_conj, twoCycleElems4_conj]

theorem cycleCount4_conj (σ τ : Equiv.Perm (Fin 4)) :
    cycleCount4 (τ * σ * τ⁻¹) = cycleCount4 σ := by
  unfold cycleCount4
  rw [perm4Class_conj]

theorem fixedCount4_inv (σ : Equiv.Perm (Fin 4)) :
    fixedCount4 σ⁻¹ = fixedCount4 σ := by
  unfold fixedCount4
  congr 1; ext a
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.Perm.inv_def]
  constructor
  · intro h; simpa using (congrArg σ h).symm
  · intro h; simpa using (congrArg σ.symm h).symm

theorem twoCycleElems4_inv (σ : Equiv.Perm (Fin 4)) :
    twoCycleElems4 σ⁻¹ = twoCycleElems4 σ := by
  unfold twoCycleElems4
  congr 1; ext a
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.Perm.inv_def]
  constructor
  · rintro ⟨hne, hsq⟩
    refine ⟨fun h => hne (by simpa using (congrArg σ.symm h).symm), ?_⟩
    have h1 := congrArg (fun x => σ (σ x)) hsq
    simpa using h1.symm
  · rintro ⟨hne, hsq⟩
    refine ⟨fun h => hne (by simpa using (congrArg σ h).symm), ?_⟩
    have h1 := congrArg (fun x => σ.symm (σ.symm x)) hsq
    simpa using h1.symm

theorem perm4Class_inv (σ : Equiv.Perm (Fin 4)) :
    perm4Class σ⁻¹ = perm4Class σ := by
  unfold perm4Class
  rw [fixedCount4_inv, twoCycleElems4_inv]

theorem cycleCount4_inv (σ : Equiv.Perm (Fin 4)) :
    cycleCount4 σ⁻¹ = cycleCount4 σ := by
  unfold cycleCount4
  rw [perm4Class_inv]

theorem perm4Class_classRep (c : Perm4Class) : perm4Class (classRep c) = c := by
  cases c <;> decide

private theorem classRep_id_apply (a : Fin 4) : classRep .id a = a := rfl
private theorem classRep_trans2_0 : classRep .trans2 0 = 1 := by decide
private theorem classRep_trans2_1 : classRep .trans2 1 = 0 := by decide
private theorem classRep_trans2_2 : classRep .trans2 2 = 2 := by decide
private theorem classRep_trans2_3 : classRep .trans2 3 = 3 := by decide
private theorem classRep_dbl2_0 : classRep .dbl2 0 = 1 := by decide
private theorem classRep_dbl2_1 : classRep .dbl2 1 = 0 := by decide
private theorem classRep_dbl2_2 : classRep .dbl2 2 = 3 := by decide
private theorem classRep_dbl2_3 : classRep .dbl2 3 = 2 := by decide
private theorem classRep_cyc3_0 : classRep .cyc3 0 = 1 := by decide
private theorem classRep_cyc3_1 : classRep .cyc3 1 = 2 := by decide
private theorem classRep_cyc3_2 : classRep .cyc3 2 = 0 := by decide
private theorem classRep_cyc3_3 : classRep .cyc3 3 = 3 := by decide
private theorem classRep_cyc4_0 : classRep .cyc4 0 = 1 := by decide
private theorem classRep_cyc4_1 : classRep .cyc4 1 = 2 := by decide
private theorem classRep_cyc4_2 : classRep .cyc4 2 = 3 := by decide
private theorem classRep_cyc4_3 : classRep .cyc4 3 = 0 := by decide

private def permOfFour (a b c d : Fin 4)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) : Equiv.Perm (Fin 4) :=
  Equiv.ofBijective ![a, b, c, d] (Finite.injective_iff_bijective.mp fun i j hij => by
    fin_cases i <;> fin_cases j <;> simp_all)

private theorem perm_eq_conj_of_table (σ τ rep : Equiv.Perm (Fin 4))
    (h0 : σ (τ 0) = τ (rep 0)) (h1 : σ (τ 1) = τ (rep 1))
    (h2 : σ (τ 2) = τ (rep 2)) (h3 : σ (τ 3) = τ (rep 3)) :
    σ = τ * rep * τ⁻¹ := by
  refine Equiv.ext fun x => ?_
  obtain ⟨i, rfl⟩ := τ.surjective x
  simp only [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

/-- Constructive conjugacy classification of `S_4`: every `σ : Equiv.Perm (Fin 4)` is conjugate
to `classRep (perm4Class σ)`. -/
theorem exists_conj_classRep (σ : Equiv.Perm (Fin 4)) :
    ∃ τ : Equiv.Perm (Fin 4), σ = τ * classRep (perm4Class σ) * τ⁻¹ := by
  suffices h : ∃ c : Perm4Class, ∃ τ : Equiv.Perm (Fin 4), σ = τ * classRep c * τ⁻¹ by
    obtain ⟨c, τ, hσ⟩ := h
    have hc : perm4Class σ = c := by rw [hσ, perm4Class_conj, perm4Class_classRep]
    exact ⟨τ, hc ▸ hσ⟩
  by_cases hid : ∀ a : Fin 4, σ a = a
  · refine ⟨.id, 1, ?_⟩
    ext a; simp [classRep, hid a]
  · push_neg at hid
    obtain ⟨a, ha⟩ := hid
    set b : Fin 4 := σ a
    have hab : a ≠ b := ha.symm
    have hrem_card : (Finset.univ.filter fun x : Fin 4 => x ≠ a ∧ x ≠ b).card = 2 := by
      have h1 : (Finset.univ.filter fun x : Fin 4 => x ≠ a ∧ x ≠ b) =
          Finset.univ \ ({a, b} : Finset (Fin 4)) := by
        ext x; simp
      rw [h1, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
        Finset.card_pair hab]
    obtain ⟨c, d, hcd, hrem_eq⟩ := Finset.card_eq_two.mp hrem_card
    have hc_mem : c ∈ Finset.univ.filter (fun x : Fin 4 => x ≠ a ∧ x ≠ b) := by
      rw [hrem_eq]; simp
    have hd_mem : d ∈ Finset.univ.filter (fun x : Fin 4 => x ≠ a ∧ x ≠ b) := by
      rw [hrem_eq]; simp
    obtain ⟨hca, hcb⟩ := (Finset.mem_filter.mp hc_mem).2
    obtain ⟨hda, hdb⟩ := (Finset.mem_filter.mp hd_mem).2
    have hmem_cd : ∀ x : Fin 4, x ≠ a → x ≠ b → x = c ∨ x = d := fun x hxa hxb => by
      have hx : x ∈ ({c, d} : Finset (Fin 4)) := by
        rw [← hrem_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxa, hxb⟩
      simpa using hx
    by_cases hba : σ b = a
    · have hσc_ab : σ c ≠ a ∧ σ c ≠ b :=
        ⟨fun h => hcb (σ.injective (h.trans hba.symm)),
         fun h => hca (σ.injective h)⟩
      have hσd_ab : σ d ≠ a ∧ σ d ≠ b :=
        ⟨fun h => hdb (σ.injective (h.trans hba.symm)),
         fun h => hda (σ.injective h)⟩
      let τ := permOfFour a b c d hab hca.symm hda.symm hcb.symm hdb.symm hcd
      have hτ0 : τ 0 = a := rfl; have hτ1 : τ 1 = b := rfl
      have hτ2 : τ 2 = c := rfl; have hτ3 : τ 3 = d := rfl
      rcases hmem_cd (σ c) hσc_ab.1 hσc_ab.2 with hcc | hcd'
      · have hdd : σ d = d := by
          rcases hmem_cd (σ d) hσd_ab.1 hσd_ab.2 with hdc | hdd
          · exact absurd (σ.injective (hdc.trans hcc.symm)) hcd.symm
          · exact hdd
        refine ⟨.trans2, τ, perm_eq_conj_of_table σ τ (classRep .trans2)
          (by rw [classRep_trans2_0, hτ0, hτ1])
          (by rw [classRep_trans2_1, hτ1, hτ0, hba])
          (by rw [classRep_trans2_2, hτ2, hcc])
          (by rw [classRep_trans2_3, hτ3, hdd])⟩
      · have hdc : σ d = c := by
          rcases hmem_cd (σ d) hσd_ab.1 hσd_ab.2 with hdc | hdd
          · exact hdc
          · exact absurd (σ.injective (hdd.trans hcd'.symm)) hcd.symm
        refine ⟨.dbl2, τ, perm_eq_conj_of_table σ τ (classRep .dbl2)
          (by rw [classRep_dbl2_0, hτ0, hτ1])
          (by rw [classRep_dbl2_1, hτ1, hτ0, hba])
          (by rw [classRep_dbl2_2, hτ2, hτ3, hcd'])
          (by rw [classRep_dbl2_3, hτ3, hτ2, hdc])⟩
    · have hσb_ne_b : σ b ≠ b := fun h => hab.symm (σ.injective h)
      rcases hmem_cd (σ b) hba hσb_ne_b with hbc' | hbd'
      · let τ := permOfFour a b c d hab hca.symm hda.symm hcb.symm hdb.symm hcd
        have hτ0 : τ 0 = a := rfl; have hτ1 : τ 1 = b := rfl
        have hτ2 : τ 2 = c := rfl; have hτ3 : τ 3 = d := rfl
        have hσc_ne_b : σ c ≠ b := fun h => hca (σ.injective h)
        have hσc_ne_c : σ c ≠ c := fun h => hcb (σ.injective (h.trans hbc'.symm))
        by_cases hca' : σ c = a
        · have hdd : σ d = d := by
            have hd1 : σ d ≠ a := fun h => hcd.symm (σ.injective (h.trans hca'.symm))
            have hd2 : σ d ≠ b := fun h => hda (σ.injective h)
            rcases hmem_cd (σ d) hd1 hd2 with hdc | hdd
            · exact absurd (σ.injective (hdc.trans hbc'.symm)) hdb
            · exact hdd
          refine ⟨.cyc3, τ, perm_eq_conj_of_table σ τ (classRep .cyc3)
            (by rw [classRep_cyc3_0, hτ0, hτ1])
            (by rw [classRep_cyc3_1, hτ1, hτ2, hbc'])
            (by rw [classRep_cyc3_2, hτ2, hτ0, hca'])
            (by rw [classRep_cyc3_3, hτ3, hdd])⟩
        · have hcd' : σ c = d := by
            rcases hmem_cd (σ c) hca' hσc_ne_b with hcc | hcd'
            · exact absurd hcc hσc_ne_c
            · exact hcd'
          have hda' : σ d = a := by
            by_contra hda_ne
            have hd2 : σ d ≠ b := fun h => hda (σ.injective h)
            rcases hmem_cd (σ d) hda_ne hd2 with hdc | hdd
            · exact hdb (σ.injective (hdc.trans hbc'.symm))
            · exact hcd.symm (σ.injective (hdd.trans hcd'.symm))
          refine ⟨.cyc4, τ, perm_eq_conj_of_table σ τ (classRep .cyc4)
            (by rw [classRep_cyc4_0, hτ0, hτ1])
            (by rw [classRep_cyc4_1, hτ1, hτ2, hbc'])
            (by rw [classRep_cyc4_2, hτ2, hτ3, hcd'])
            (by rw [classRep_cyc4_3, hτ3, hτ0, hda'])⟩
      · let τ := permOfFour a b d c hab hda.symm hca.symm hdb.symm hcb.symm hcd.symm
        have hτ0 : τ 0 = a := rfl; have hτ1 : τ 1 = b := rfl
        have hτ2 : τ 2 = d := rfl; have hτ3 : τ 3 = c := rfl
        have hσd_ne_b : σ d ≠ b := fun h => hda (σ.injective h)
        have hσd_ne_d : σ d ≠ d := fun h => hdb (σ.injective (h.trans hbd'.symm))
        by_cases hda' : σ d = a
        · have hcc : σ c = c := by
            have hc1 : σ c ≠ a := fun h => hcd (σ.injective (h.trans hda'.symm))
            have hc2 : σ c ≠ b := fun h => hca (σ.injective h)
            rcases hmem_cd (σ c) hc1 hc2 with hcc | hcd'
            · exact hcc
            · exact absurd (σ.injective (hcd'.trans hbd'.symm)) hcb
          refine ⟨.cyc3, τ, perm_eq_conj_of_table σ τ (classRep .cyc3)
            (by rw [classRep_cyc3_0, hτ0, hτ1])
            (by rw [classRep_cyc3_1, hτ1, hτ2, hbd'])
            (by rw [classRep_cyc3_2, hτ2, hτ0, hda'])
            (by rw [classRep_cyc3_3, hτ3, hcc])⟩
        · have hdc' : σ d = c := by
            rcases hmem_cd (σ d) hda' hσd_ne_b with hdc' | hdd
            · exact hdc'
            · exact absurd hdd hσd_ne_d
          have hca' : σ c = a := by
            by_contra hca_ne
            have hc2 : σ c ≠ b := fun h => hca (σ.injective h)
            rcases hmem_cd (σ c) hca_ne hc2 with hcc | hcd'
            · exact hcd (σ.injective (hcc.trans hdc'.symm))
            · exact hcb (σ.injective (hcd'.trans hbd'.symm))
          refine ⟨.cyc4, τ, perm_eq_conj_of_table σ τ (classRep .cyc4)
            (by rw [classRep_cyc4_0, hτ0, hτ1])
            (by rw [classRep_cyc4_1, hτ1, hτ2, hbd'])
            (by rw [classRep_cyc4_2, hτ2, hτ3, hdc'])
            (by rw [classRep_cyc4_3, hτ3, hτ0, hca'])⟩

/-! ### Section 2: Universal Copy-Permutation Tensor-Power Traces & Gram Identities -/

section MatrixTraces

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Copy-permutation matrices commute with `tensorPower k M` for EVERY matrix `M`
(no unitarity hypothesis required). -/
theorem copyPermMatrix_comm_tensorPower_any {k : ℕ} (σ : Equiv.Perm (Fin k))
    (M : CMatrix I I) :
    tensorPower k M * copyPermMatrix σ = copyPermMatrix σ * tensorPower k M := by
  ext i j
  simp only [Matrix.mul_apply, copyPermMatrix]
  have hlhs : (∑ r : Fin k → I, tensorPower k M i r * (if r = j ∘ σ.symm then 1 else 0)) =
      tensorPower k M i (j ∘ σ.symm) := by
    simp [Finset.sum_ite_eq']
  have hcond : ∀ r : Fin k → I, (i = r ∘ σ.symm) ↔ r = i ∘ σ := fun r => by
    constructor
    · intro h; ext a; have := congrFun h (σ a); simpa using this.symm
    · intro h; ext a; rw [h]; simp
  have hrhs : (∑ r : Fin k → I, (if i = r ∘ σ.symm then (1 : ℂ) else 0) * tensorPower k M r j) =
      tensorPower k M (i ∘ σ) j := by
    simp_rw [hcond]
    simp [Finset.sum_ite_eq']
  rw [hlhs, hrhs]
  unfold tensorPower
  simpa [Function.comp_apply] using
    (Equiv.prod_comp σ (fun a : Fin k => M (i a) (j (σ.symm a)))).symm

/-- Conjugation invariance of `Tr(P_σ * M^{\otimes k})`. -/
theorem trace_copyPerm_mul_tensorPower_conj {k : ℕ} (σ τ : Equiv.Perm (Fin k))
    (M : CMatrix I I) :
    Matrix.trace (copyPermMatrix (τ * σ * τ⁻¹) * tensorPower k M) =
      Matrix.trace (copyPermMatrix σ * tensorPower k M) := by
  calc Matrix.trace (copyPermMatrix (τ * σ * τ⁻¹) * tensorPower k M)
      = Matrix.trace (copyPermMatrix τ * (copyPermMatrix σ * copyPermMatrix τ⁻¹ * tensorPower k M)) := by
          rw [← copyPermMatrix_mul, ← copyPermMatrix_mul, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
    _ = Matrix.trace ((copyPermMatrix σ * copyPermMatrix τ⁻¹ * tensorPower k M) * copyPermMatrix τ) :=
          Matrix.trace_mul_comm _ _
    _ = Matrix.trace (copyPermMatrix σ * ((copyPermMatrix τ⁻¹ * copyPermMatrix τ) * tensorPower k M)) := by
          rw [Matrix.mul_assoc (copyPermMatrix σ), Matrix.mul_assoc (copyPermMatrix τ⁻¹),
            ← copyPermMatrix_comm_tensorPower_any τ M, ← Matrix.mul_assoc (copyPermMatrix τ⁻¹),
            ← Matrix.mul_assoc (copyPermMatrix σ)]
          simp only [Matrix.mul_assoc]
    _ = Matrix.trace (copyPermMatrix σ * tensorPower k M) := by
          rw [copyPermMatrix_mul, inv_mul_cancel, copyPermMatrix_one, Matrix.one_mul]

/-- Direct entry expansion of `Tr(P_σ * M^{\otimes k})`. -/
theorem trace_copyPerm_mul_tensorPower_eq {k : ℕ} (σ : Equiv.Perm (Fin k))
    (M : CMatrix I I) :
    Matrix.trace (copyPermMatrix σ * tensorPower k M) =
      ∑ i : Fin k → I, ∏ a : Fin k, M (i (σ a)) (i a) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, copyPermMatrix]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hcond : ∀ r : Fin k → I, (i = r ∘ σ.symm) ↔ r = i ∘ σ := fun r => by
    constructor
    · intro h; ext a; have := congrFun h (σ a); simpa using this.symm
    · intro h; ext a; rw [h]; simp
  simp_rw [hcond]
  simp [Finset.sum_ite_eq', tensorPower]

private def finFourEquiv (α : Type*) : (Fin 4 → α) ≃ α × α × α × α where
  toFun f := (f 0, f 1, f 2, f 3)
  invFun p := ![p.1, p.2.1, p.2.2.1, p.2.2.2]
  left_inv f := funext fun i => by fin_cases i <;> rfl
  right_inv p := by rcases p with ⟨a, b, c, d⟩; rfl

private theorem vec4_0 {α : Type*} (a b c d : α) : ![a, b, c, d] (0 : Fin 4) = a := rfl
private theorem vec4_1 {α : Type*} (a b c d : α) : ![a, b, c, d] (1 : Fin 4) = b := rfl
private theorem vec4_2 {α : Type*} (a b c d : α) : ![a, b, c, d] (2 : Fin 4) = c := rfl
private theorem vec4_3 {α : Type*} (a b c d : α) : ![a, b, c, d] (3 : Fin 4) = d := rfl

/-- Exact trace of `P_{classRep c} * M^{\otimes 4}` for each of the five `S_4` representatives. -/
theorem trace_copyPerm_classRep_mul_tensorPower (c : Perm4Class) (M : CMatrix I I) :
    Matrix.trace (copyPermMatrix (classRep c) * tensorPower 4 M) =
      match c with
      | .id => (Matrix.trace M) ^ 4
      | .trans2 => Matrix.trace (M * M) * (Matrix.trace M) ^ 2
      | .dbl2 => (Matrix.trace (M * M)) ^ 2
      | .cyc3 => Matrix.trace (M * M * M) * Matrix.trace M
      | .cyc4 => Matrix.trace (M * M * M * M) := by
  rw [trace_copyPerm_mul_tensorPower_eq]
  rw [Fintype.sum_equiv (finFourEquiv I) _ (fun p => ∏ a : Fin 4,
      M (![p.1, p.2.1, p.2.2.1, p.2.2.2] (classRep c a))
        (![p.1, p.2.1, p.2.2.1, p.2.2.2] a)) (fun f => by
      refine Finset.prod_congr rfl fun a _ => ?_
      have hback : ![f 0, f 1, f 2, f 3] = f := (finFourEquiv I).left_inv f
      change M (f (classRep c a)) (f a) =
        M (![f 0, f 1, f 2, f 3] (classRep c a)) (![f 0, f 1, f 2, f 3] a)
      rw [hback])]
  simp only [Fin.prod_univ_four, Fintype.sum_prod_type]
  cases c
  · -- id
    simp only [classRep_id_apply, vec4_0, vec4_1, vec4_2, vec4_3, Matrix.trace, Matrix.diag_apply]
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul,
      ← Finset.mul_sum, ← Finset.sum_mul]; ring
  · -- trans2 = (0 1)
    simp only [classRep_trans2_0, classRep_trans2_1, classRep_trans2_2, classRep_trans2_3,
      vec4_0, vec4_1, vec4_2, vec4_3, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    have hswap : (∑ x : I, ∑ y : I, M y x * M x y) = ∑ x : I, ∑ y : I, M x y * M y x := by
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => mul_comm _ _
    rw [hswap]; ring
  · -- dbl2 = (0 1)(2 3)
    simp only [classRep_dbl2_0, classRep_dbl2_1, classRep_dbl2_2, classRep_dbl2_3,
      vec4_0, vec4_1, vec4_2, vec4_3, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    have hmul : ∀ x y z w : I, M y x * M x y * M w z * M z w = (M x y * M y x) * (M z w * M w z) :=
      fun _ _ _ _ => by ring
    simp_rw [hmul, ← Finset.mul_sum, ← Finset.sum_mul]; ring
  · -- cyc3 = (0 1 2)
    simp only [classRep_cyc3_0, classRep_cyc3_1, classRep_cyc3_2, classRep_cyc3_3,
      vec4_0, vec4_1, vec4_2, vec4_3, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    congr 1
    calc (∑ x : I, ∑ y : I, ∑ z : I, M y x * M z y * M x z)
        = ∑ x : I, ∑ z : I, ∑ y : I, (M x z * M z y) * M y x := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun y _ => by ring
      _ = ∑ x : I, ∑ y : I, (∑ z : I, M x z * M z y) * M y x := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun y _ => by rw [Finset.sum_mul]
  · -- cyc4 = (0 1 2 3)
    simp only [classRep_cyc4_0, classRep_cyc4_1, classRep_cyc4_2, classRep_cyc4_3,
      vec4_0, vec4_1, vec4_2, vec4_3, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    calc (∑ x : I, ∑ y : I, ∑ z : I, ∑ w : I, M y x * M z y * M w z * M x w)
        = ∑ x : I, ∑ y : I, ∑ z : I, ∑ w : I, (M x w * M w z * M z y) * M y x := by
            refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
              Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun w _ => by ring
      _ = ∑ x : I, ∑ y : I, (∑ z : I, (∑ w : I, M x w * M w z) * M z y) * M y x := by
            refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
            simp_rw [Finset.sum_mul]

/-- **Projector-Cycle Trace Theorem (arbitrary rank `r`):**
For any idempotent `P * P = P` with `Matrix.trace P = r`,
`Matrix.trace (copyPermMatrix σ * tensorPower 4 P) = r ^ cycleCount4 σ`. -/
theorem trace_copyPerm_mul_tensorPower_idempotent (σ : Equiv.Perm (Fin 4))
    {P : CMatrix I I} (hP2 : P * P = P) {r : ℂ} (hTr : Matrix.trace P = r) :
    Matrix.trace (copyPermMatrix σ * tensorPower 4 P) = r ^ cycleCount4 σ := by
  obtain ⟨τ, hσ⟩ := exists_conj_classRep σ
  conv_lhs => rw [hσ]
  rw [trace_copyPerm_mul_tensorPower_conj, trace_copyPerm_classRep_mul_tensorPower]
  unfold cycleCount4
  cases perm4Class σ <;> simp [classCycles, hP2, hTr] <;> ring

/-- Exact trace of a single copy-permutation matrix: `Tr(P_σ) = |I|^{cycleCount4 σ}`. -/
theorem trace_copyPerm (σ : Equiv.Perm (Fin 4)) :
    Matrix.trace (copyPermMatrix (I := I) σ) = (Fintype.card I : ℂ) ^ cycleCount4 σ := by
  have h1 : Matrix.trace (copyPermMatrix (I := I) σ * tensorPower 4 (1 : CMatrix I I)) =
      (Fintype.card I : ℂ) ^ cycleCount4 σ :=
    trace_copyPerm_mul_tensorPower_idempotent σ (Matrix.one_mul 1) (by simp [Matrix.trace_one])
  rwa [tensorPower_one, Matrix.mul_one] at h1

/-- Exact Gram inner product on `S_4`: `Tr(P_σᴴ * P_π) = |I|^{cycleCount4 (σ⁻¹ * π)}`. -/
theorem trace_copyPerm_conjTranspose_mul (σ π : Equiv.Perm (Fin 4)) :
    Matrix.trace ((copyPermMatrix (I := I) σ)ᴴ * copyPermMatrix π) =
      (Fintype.card I : ℂ) ^ cycleCount4 (σ⁻¹ * π) := by
  rw [copyPermMatrix_conjTranspose, copyPermMatrix_mul, trace_copyPerm]

/-- Scaled projection-orbit trace: for `Orbit ρ r` (`0 < r`),
`(r : ℂ) ^ 4 * Matrix.trace (copyPermMatrix σ * tensorPower 4 ρ.matrix) = (r : ℂ) ^ cycleCount4 σ`. -/
theorem trace_copyPerm_mul_tensorPower_orbit {I : Type} [Fintype I] [DecidableEq I]
    {ρ : Density I} {r : ℕ} (hr : 0 < r) (horb : Orbit ρ r) (σ : Equiv.Perm (Fin 4)) :
    (r : ℂ) ^ 4 * Matrix.trace (copyPermMatrix σ * tensorPower 4 ρ.matrix) =
      (r : ℂ) ^ cycleCount4 σ := by
  obtain ⟨P, _, hP2, hTr, hρ⟩ := horb
  have htp : tensorPower 4 ρ.matrix = ((r : ℂ)⁻¹) ^ 4 • tensorPower 4 P := by
    rw [hρ]; ext i j
    simp only [tensorPower, Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  rw [htp, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
    trace_copyPerm_mul_tensorPower_idempotent σ hP2 hTr]
  rw [← mul_assoc, inv_pow, mul_inv_cancel₀ (pow_ne_zero 4 hr0), one_mul]

end MatrixTraces

/-! ### Section 3: Actual `frameHaar` Equations and First Discriminating Checkpoint -/

section ActualHaarEquations

variable {W : Type} [Fintype W] [DecidableEq W]

/-- Hermitian real part `(A + Aᴴ) / 2` in `KMomentSpace W k`. -/
def hermRe {k : ℕ} (A : CMatrix (Fin k → Basis W) (Fin k → Basis W)) : KMomentSpace W k :=
  SixBirdsBH.Limits.NativeMomentRepresentation.ofMatrix (((2 : ℂ)⁻¹) • (A + Aᴴ)) (by
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose]
    simp [add_comm])

/-- Hermitian imaginary part `(A - Aᴴ) / (2 i)` in `KMomentSpace W k`. -/
def hermIm {k : ℕ} (A : CMatrix (Fin k → Basis W) (Fin k → Basis W)) : KMomentSpace W k :=
  SixBirdsBH.Limits.NativeMomentRepresentation.ofMatrix (((2 * Complex.I)⁻¹ : ℂ) • (A - Aᴴ)) (by
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_conjTranspose]
    have hstar : star ((2 * Complex.I)⁻¹ : ℂ) = -((2 * Complex.I)⁻¹ : ℂ) := by simp
    rw [hstar, neg_smul, ← smul_neg, neg_sub])

theorem herm_decomp {k : ℕ} (A : CMatrix (Fin k → Basis W) (Fin k → Basis W)) :
    HS.toMatrix (hermRe (W := W) A) + Complex.I • HS.toMatrix (hermIm (W := W) A) = A := by
  ext i j
  simp only [hermRe, hermIm, SixBirdsBH.Limits.NativeMomentRepresentation.toMatrix_ofMatrix,
    Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  have hI : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  field_simp [hI]
  ring

/-- Continuous `ℝ`-linear functional `v ↦ Tr(A * HS.toMatrix v)` built directly from `innerSL ℝ`
via `A = hermRe A + i • hermIm A`, avoiding `FiniteDimensional` synthesis overhead. -/
def traceLeftCLM {k : ℕ} (A : CMatrix (Fin k → Basis W) (Fin k → Basis W)) :
    KMomentSpace W k →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (innerSL ℝ (hermRe (W := W) A)) +
    Complex.I • (Complex.ofRealCLM.comp (innerSL ℝ (hermIm (W := W) A)))

theorem traceLeftCLM_apply {k : ℕ} (A : CMatrix (Fin k → Basis W) (Fin k → Basis W))
    (v : KMomentSpace W k) :
    traceLeftCLM (W := W) A v = Matrix.trace (A * HS.toMatrix v) := by
  have hreal (u : KMomentSpace W k) :
      ((inner ℝ u v : ℝ) : ℂ) = Matrix.trace (HS.toMatrix u * HS.toMatrix v) := by
    have hconj : star (Matrix.trace (HS.toMatrix u * HS.toMatrix v)) =
        Matrix.trace (HS.toMatrix u * HS.toMatrix v) := by
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
        HS.toMatrix_hermitian, HS.toMatrix_hermitian, Matrix.trace_mul_comm]
    have him : (Matrix.trace (HS.toMatrix u * HS.toMatrix v)).im = 0 := by
      have h := congrArg Complex.im hconj
      simp only [Complex.star_def, Complex.conj_im] at h
      linarith
    rw [HS.inner_eq_trace]
    exact Complex.ext rfl (by simp [him])
  simp only [traceLeftCLM, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, innerSL_apply_apply, smul_eq_mul]
  rw [hreal, hreal]
  conv_rhs => rw [← herm_decomp (W := W) A]
  rw [Matrix.add_mul, Matrix.trace_add, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]

/-- Commuting `v ↦ Tr(A * HS.toMatrix v)` with the actual `frameHaar` integral on
`KMomentSpace W k` (factored cleanly on abstract `A, v` to keep kernel `whnf` minimal). -/
theorem trace_mul_haarAverage {k : ℕ}
    (A : CMatrix (Fin k → Basis W) (Fin k → Basis W)) (v : KMomentSpace W k) :
    Matrix.trace (A * HS.toMatrix (haarAverage (W := W) k v)) =
      ∫ U : Matrix.unitaryGroup (Basis W) ℂ,
        Matrix.trace (A * HS.toMatrix (kCopyAction k U.val
          (Matrix.mem_unitaryGroup_iff'.mp U.property) v)) ∂frameHaar := by
  have hint := kCopyAction_unitary_integrable (W := W) k v
  rw [← traceLeftCLM_apply (W := W) A, haarAverage,
    ← (traceLeftCLM (W := W) A).integral_comp_comm hint]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  exact traceLeftCLM_apply (W := W) A _

private theorem trace_copyPerm_conj_tensorPower {I : Type*} [Fintype I] [DecidableEq I]
    (σ : Equiv.Perm (Fin 4)) (U : CMatrix I I) (hU : IsEncoding U) (M : CMatrix I I) :
    Matrix.trace ((copyPermMatrix σ)ᴴ * (tensorPower 4 U * tensorPower 4 M * tensorPower 4 Uᴴ)) =
      Matrix.trace (copyPermMatrix σ⁻¹ * tensorPower 4 M) := by
  rw [copyPermMatrix_conjTranspose]
  have htpU : tensorPower 4 Uᴴ * tensorPower 4 U = 1 := by
    rw [← tensorPower_mul, hU, tensorPower_one]
  calc Matrix.trace (copyPermMatrix σ⁻¹ * (tensorPower 4 U * tensorPower 4 M * tensorPower 4 Uᴴ))
      = Matrix.trace (tensorPower 4 Uᴴ * (copyPermMatrix σ⁻¹ * (tensorPower 4 U * tensorPower 4 M))) := by
          rw [← Matrix.mul_assoc (copyPermMatrix σ⁻¹), Matrix.trace_mul_comm]
    _ = Matrix.trace (tensorPower 4 Uᴴ * (tensorPower 4 U * (copyPermMatrix σ⁻¹ * tensorPower 4 M))) := by
          rw [← Matrix.mul_assoc (copyPermMatrix σ⁻¹),
            ← copyPermMatrix_comm_tensorPower_any σ⁻¹ U, Matrix.mul_assoc (tensorPower 4 U)]
    _ = Matrix.trace (copyPermMatrix σ⁻¹ * tensorPower 4 M) := by
          rw [← Matrix.mul_assoc (tensorPower 4 Uᴴ), htpU, Matrix.one_mul]

/-- **Actual `frameHaar` Trace Equation (arbitrary `Orbit ρ r`):**
For `M = HS.toMatrix (haarAverage (W := W) 4 (densityPower4s 1 ρ))`,
`(r : ℂ) ^ 4 * Tr(P_σᴴ * M) = (r : ℂ) ^ cycleCount4 σ` for every `σ : Equiv.Perm (Fin 4)`. -/
theorem haarAverage_trace_copyPerm_densityPower4s {ρ : Density (Basis W)} {r : ℕ}
    (hr : 0 < r) (horb : Orbit ρ r) (σ : Equiv.Perm (Fin 4)) :
    (r : ℂ) ^ 4 * Matrix.trace ((copyPermMatrix (I := Basis W) σ)ᴴ *
      HS.toMatrix (haarAverage (W := W) 4 (densityPower4s 1 ρ))) =
      (r : ℂ) ^ cycleCount4 σ := by
  let v4 : KMomentSpace W 4 := densityPower4s 1 ρ
  change (r : ℂ) ^ 4 * Matrix.trace ((copyPermMatrix (I := Basis W) σ)ᴴ *
      HS.toMatrix (haarAverage (W := W) 4 v4)) = _
  rw [trace_mul_haarAverage (W := W) (copyPermMatrix (I := Basis W) σ)ᴴ v4]
  have hpt : ∀ U : Matrix.unitaryGroup (Basis W) ℂ,
      Matrix.trace ((copyPermMatrix (I := Basis W) σ)ᴴ *
        HS.toMatrix (kCopyAction 4 U.val (Matrix.mem_unitaryGroup_iff'.mp U.property) v4)) =
        Matrix.trace (copyPermMatrix σ⁻¹ * tensorPower 4 ρ.matrix) := by
    intro U
    rw [toMatrix_kCopyAction, show HS.toMatrix v4 = tensorPower 4 ρ.matrix from
      toMatrix_densityPower4s_one ρ]
    exact trace_copyPerm_conj_tensorPower σ U.val (Matrix.mem_unitaryGroup_iff'.mp U.property)
      ρ.matrix
  have hint_const : (∫ U : Matrix.unitaryGroup (Basis W) ℂ,
      Matrix.trace ((copyPermMatrix (I := Basis W) σ)ᴴ *
        HS.toMatrix (kCopyAction 4 U.val (Matrix.mem_unitaryGroup_iff'.mp U.property) v4))
          ∂frameHaar) =
      Matrix.trace (copyPermMatrix σ⁻¹ * tensorPower 4 ρ.matrix) := by
    rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hpt),
      MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul]
  rw [hint_const, trace_copyPerm_mul_tensorPower_orbit hr horb σ⁻¹, cycleCount4_inv]

/-- **First Discriminating Checkpoint (4-cycle):** on literal `haarAverage 4 (densityPower4s 1 ρ)`,
`r^4 * Tr(P_{(0 1 2 3)}ᴴ * M) = r`. -/
theorem checkpoint_haarAverage_cyc4 {ρ : Density (Basis W)} {r : ℕ}
    (hr : 0 < r) (horb : Orbit ρ r) :
    (r : ℂ) ^ 4 * Matrix.trace ((copyPermMatrix (I := Basis W) (classRep .cyc4))ᴴ *
      HS.toMatrix (haarAverage (W := W) 4 (densityPower4s 1 ρ))) = (r : ℂ) := by
  have h := haarAverage_trace_copyPerm_densityPower4s hr horb (classRep .cyc4)
  have hc : cycleCount4 (classRep .cyc4) = 1 := by
    unfold cycleCount4; rw [perm4Class_classRep]; rfl
  simpa [hc] using h

/-- **First Discriminating Checkpoint (double transposition):** on literal
`haarAverage 4 (densityPower4s 1 ρ)`, `r^4 * Tr(P_{(0 1)(2 3)}ᴴ * M) = r^2`. -/
theorem checkpoint_haarAverage_dbl2 {ρ : Density (Basis W)} {r : ℕ}
    (hr : 0 < r) (horb : Orbit ρ r) :
    (r : ℂ) ^ 4 * Matrix.trace ((copyPermMatrix (I := Basis W) (classRep .dbl2))ᴴ *
      HS.toMatrix (haarAverage (W := W) 4 (densityPower4s 1 ρ))) = (r : ℂ) ^ 2 := by
  have h := haarAverage_trace_copyPerm_densityPower4s hr horb (classRep .dbl2)
  have hc : cycleCount4 (classRep .dbl2) = 2 := by
    unfold cycleCount4; rw [perm4Class_classRep]; rfl
  simpa [hc] using h

end ActualHaarEquations

end SixBirdsBH.Limits.Hiddenness.HaarVariance
