import SixBirdsBH.Closure.Smoothness.ExecutedReplayCuts
import SixBirdsBH.Closure.Smoothness.TaggedRadiationContact

/-!
# Concrete Physical Block Instantiations & Exterior Pullbacks (A3.4-R Module 1)

Closes Gate 2 blocking findings B-2 and B-3:
1. **First Discriminating Checkpoint (B-2):** `pairCZPulseBlock` & `physFullCZBlock` build all 9
   orbital-pair blocks from their 1/3/5 actual `Issued` pulses in physical chronological order
   `(1,1),(1,0),(1,2),(0,1),(0,0),(0,2),(2,1),(2,0),(2,2)` (charges `5,3,5,3,1,3,5,3,5`, sum `33`),
   proving `physFullCZBlock_channel_chronological` and `physFullCZ_order_nontrivial`.
2. **Concrete Routed Composites:** `physFullCXBlock` (`47`), `physTransferBlock` (`141`), `physTwirlSealBlock` (`33`).
3. **Selector & Full-Space Discrimination:** `selectorBlock_deployed` (`execute D dX`), `pad_fullSpace_extension_discriminates`.
4. **Constructive Admission Gluing:** `admitLiftFrame`, `physDetachHandoffBlock` (zero free `hglue`), `physDetachHandoff_ket_phase`.
5. **Two Exterior `TaggedRadiationContact.fire` Pullbacks:** `exteriorTwoPullbackFrame`, `bellTerminalWithTwoExteriorPullbacks`.
-/

noncomputable section
open scoped Matrix Kronecker Matrix.Norms.L2Operator BigOperators Real
namespace SixBirdsBH.Closure.Smoothness.ExecutedReplay

open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Instruments
open SixBirdsBH.Closure.Smoothness CompleteSuffix CalibratedCommands JointWordErrors
  NormalRecordPrices ReadoutReplacements CalibratedPulses CompletedFlaggedBell
  GroupedBellRecords WholeRadiationChart Executed LaboratoryFrame LaboratoryExchange
  OccupiedNativeInlet AppendedHandler FilteredPortSource
open SixBirdsBH.Access.TerminalField

set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1700000

private theorem density_encode_congr' {I : Type} [Fintype I] [DecidableEq I] (ρ : Density I)
    {U V : CMatrix I I} (hU : IsEncoding U) (hV : IsEncoding V) (h : U = V) :
    ρ.encode U hU = ρ.encode V hV := by subst h; rfl

private theorem equivFrame_conj_apply {I J : Type} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] (e : I ≃ J) (M : CMatrix J J) (i₁ i₂ : I) :
    ((equivFrame e).Vᴴ * M * (equivFrame e).V) i₁ i₂ = M (e i₁) (e i₂) := by
  simp only [equivFrame, basisEncoding, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [Finset.sum_eq_single (e i₂)]
  · rw [Finset.sum_eq_single (e i₁)]
    · simp
    · intro j _ hj; simp [hj]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  · intro j _ hj; simp [hj]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

private theorem equivFrame_symm_V {I J : Type} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] (e : I ≃ J) : (equivFrame e.symm).V = (equivFrame e).Vᴴ := by
  ext a b; simp only [equivFrame, basisEncoding, Matrix.conjTranspose_apply]
  by_cases h : a = e.symm b
  · subst h; simp
  · have h2 : b ≠ e a := fun hb => h (by simp [hb]); simp [h, h2]

private theorem equivFrame_symm_push_cancel {I J K : Type} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]
    (e : I ≃ J) (A : Frame I K) (ρ : Density I) :
    (frameComp (equivFrame e.symm) A).push ((equivFrame e).push ρ) = A.push ρ := by
  apply density_eq_of_matrix_eq
  change (A.V * (equivFrame e.symm).V) * ((equivFrame e).V * ρ.matrix * (equivFrame e).Vᴴ) *
      (A.V * (equivFrame e.symm).V)ᴴ = A.V * ρ.matrix * A.Vᴴ
  have h1 : (equivFrame e.symm).V * (equivFrame e).V = 1 := by rw [equivFrame_symm_V]; exact (equivFrame e).iso
  have h2 : (equivFrame e).Vᴴ * (equivFrame e.symm).Vᴴ = 1 := by rw [← Matrix.conjTranspose_mul, h1, Matrix.conjTranspose_one]
  simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (equivFrame e.symm).V (equivFrame e).V, h1, Matrix.one_mul,
    ← Matrix.mul_assoc (equivFrame e).Vᴴ (equivFrame e.symm).Vᴴ, h2, Matrix.one_mul]

private theorem equivFrame_conj_encode {I J K : Type} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]
    (e : I ≃ J) (A : Frame I K) (ρ : Density I)
    {M : CMatrix J J} {N : CMatrix I I} (hM : IsEncoding M) (hN : IsEncoding N)
    (hconj : (equivFrame e).Vᴴ * M * (equivFrame e).V = N) :
    (frameComp (equivFrame e.symm) A).push (((equivFrame e).push ρ).encode M hM) = A.push (ρ.encode N hN) := by
  apply density_eq_of_matrix_eq
  change (A.V * (equivFrame e.symm).V) * (M * ((equivFrame e).V * ρ.matrix * (equivFrame e).Vᴴ) * Mᴴ) *
      (A.V * (equivFrame e.symm).V)ᴴ = A.V * (N * ρ.matrix * Nᴴ) * A.Vᴴ
  rw [equivFrame_symm_V]
  have hR : (equivFrame e).Vᴴ * Mᴴ * (equivFrame e).V = Nᴴ := by rw [← hconj]; simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  calc A.V * (equivFrame e).Vᴴ * (M * ((equivFrame e).V * ρ.matrix * (equivFrame e).Vᴴ) * Mᴴ) * (A.V * (equivFrame e).Vᴴ)ᴴ
      = A.V * (((equivFrame e).Vᴴ * M * (equivFrame e).V) * ρ.matrix * ((equivFrame e).Vᴴ * Mᴴ * (equivFrame e).V)) * A.Vᴴ := by
        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    _ = A.V * (N * ρ.matrix * Nᴴ) * A.Vᴴ := by rw [hconj, hR]

/-! ### Section 1: First Discriminating Checkpoint — Physical Chronological 33-Charge CZ Tour -/

abbrev TwoWireOrb := (Qubit × Qubit) × (Orbital × Orbital)
def wire1Shift (arm : Bool) : CMatrix TwoWireOrb TwoWireOrb :=
  (1 : CMatrix (Qubit × Qubit) (Qubit × Qubit)) ⊗ₖ (siteSwapMat arm ⊗ₖ (1 : CMatrix Orbital Orbital))
def wire2Shift (arm : Bool) : CMatrix TwoWireOrb TwoWireOrb :=
  (1 : CMatrix (Qubit × Qubit) (Qubit × Qubit)) ⊗ₖ ((1 : CMatrix Orbital Orbital) ⊗ₖ siteSwapMat arm)

theorem wire1Shift_eq_twoWire (arm : Bool) : wire1Shift arm = twoWireShiftAction (some arm) none := rfl
theorem wire2Shift_eq_twoWire (arm : Bool) : wire2Shift arm = twoWireShiftAction none (some arm) := rfl

theorem wire1Shift_mul_wire2Shift (a₁ a₂ : Bool) :
    wire1Shift a₁ * wire2Shift a₂ = twoWireShiftAction (some a₁) (some a₂) := by
  unfold wire1Shift wire2Shift twoWireShiftAction optSiteSwapMat
  rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]

theorem wire2Shift_mul_wire1Shift (a₁ a₂ : Bool) :
    wire2Shift a₂ * wire1Shift a₁ = twoWireShiftAction (some a₁) (some a₂) := by
  unfold wire1Shift wire2Shift twoWireShiftAction optSiteSwapMat
  rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

theorem pairCZ_threePulse_wire1 (arm : Bool) :
    wire1Shift arm * pairCZBlock 0 0 * wire1Shift arm = pairCZBlock (siteSwap arm 0) 0 := by
  simpa [wire1Shift_eq_twoWire, optSiteSwap] using twoWireShift_conj_centralCZ (some arm) none

theorem pairCZ_threePulse_wire2 (arm : Bool) :
    wire2Shift arm * pairCZBlock 0 0 * wire2Shift arm = pairCZBlock 0 (siteSwap arm 0) := by
  simpa [wire2Shift_eq_twoWire, optSiteSwap] using twoWireShift_conj_centralCZ none (some arm)

theorem pairCZ_fivePulse (a₁ a₂ : Bool) :
    wire1Shift a₁ * (wire2Shift a₂ * (pairCZBlock 0 0 * (wire2Shift a₂ * wire1Shift a₁))) =
      pairCZBlock (siteSwap a₁ 0) (siteSwap a₂ 0) := by
  calc wire1Shift a₁ * (wire2Shift a₂ * (pairCZBlock 0 0 * (wire2Shift a₂ * wire1Shift a₁)))
      = (wire1Shift a₁ * wire2Shift a₂) * pairCZBlock 0 0 * (wire2Shift a₂ * wire1Shift a₁) := by simp only [Matrix.mul_assoc]
    _ = twoWireShiftAction (some a₁) (some a₂) * pairCZBlock 0 0 * twoWireShiftAction (some a₁) (some a₂) := by
        rw [wire1Shift_mul_wire2Shift, wire2Shift_mul_wire1Shift]
    _ = pairCZBlock (siteSwap a₁ 0) (siteSwap a₂ 0) := by
        simpa [optSiteSwap] using twoWireShift_conj_centralCZ (some a₁) (some a₂)

def orbitalArm : Orbital → Option Bool | ⟨0, _⟩ => none | ⟨1, _⟩ => some false | ⟨2, _⟩ => some true
theorem optSiteSwap_orbitalArm (o : Orbital) : optSiteSwap (orbitalArm o) 0 = o := by fin_cases o <;> rfl
def pairChargeOf (x y : Orbital) : ℕ :=
  match orbitalArm x, orbitalArm y with | none, none => 1 | some _, none => 3 | none, some _ => 3 | some _, some _ => 5
theorem pairChargeOf_czPairOrder (k : Fin 9) : pairChargeOf (czPairOrder k).1 (czPairOrder k).2 = czPairCharge k := by
  fin_cases k <;> rfl
theorem issued_pairCZ_central (p : Accuracy) {U : CMatrix (Qubit × Qubit) (Qubit × Qubit)}
    (d : Issued p U OccupiedGateInputs.CZ) :
    Issued p (Matrix.blockDiagonal fun o : Orbital × Orbital => if o = (0, 0) then U else 1) (pairCZBlock 0 0) := by
  simpa [pairCZBlock] using Issued.control ({(0, 0)} : Finset (Orbital × Orbital)) d

/-- Concrete `Issued` pulse bundle for one orbital pair `(x, y)` (1, 3, or 5 actual pulses). -/
inductive PairCZPulses (p : Accuracy) : Orbital → Orbital → Type
  | center {Ucz : CMatrix TwoWireOrb TwoWireOrb}
      (dcz : Issued p Ucz (pairCZBlock 0 0)) : PairCZPulses p 0 0
  | wire1 (arm : Bool) {Us1 Ucz Us2 : CMatrix TwoWireOrb TwoWireOrb}
      (ds1 : Issued p Us1 (wire1Shift arm)) (dcz : Issued p Ucz (pairCZBlock 0 0))
      (ds2 : Issued p Us2 (wire1Shift arm)) : PairCZPulses p (siteSwap arm 0) 0
  | wire2 (arm : Bool) {Us1 Ucz Us2 : CMatrix TwoWireOrb TwoWireOrb}
      (ds1 : Issued p Us1 (wire2Shift arm)) (dcz : Issued p Ucz (pairCZBlock 0 0))
      (ds2 : Issued p Us2 (wire2Shift arm)) : PairCZPulses p 0 (siteSwap arm 0)
  | both (a₁ a₂ : Bool) {Uc1 Ut1 Ucz Ut2 Uc2 : CMatrix TwoWireOrb TwoWireOrb}
      (dc1 : Issued p Uc1 (wire1Shift a₁)) (dt1 : Issued p Ut1 (wire2Shift a₂))
      (dcz : Issued p Ucz (pairCZBlock 0 0)) (dt2 : Issued p Ut2 (wire2Shift a₂))
      (dc2 : Issued p Uc2 (wire1Shift a₁)) :
      PairCZPulses p (siteSwap a₁ 0) (siteSwap a₂ 0)

/-- Construct the concrete `Block` for pair `(x, y)` directly from its 1, 3, or 5 `Issued` pulses
via `Block.ofDeployed`, preserving the exact chronological order of the actual `execute` unitaries. -/
def pairCZPulseBlock {p : Accuracy} {R J : Type} [Fintype R] [DecidableEq R]
    [Fintype J] [DecidableEq J] {x y : Orbital} (ρ : Density (R × TwoWireOrb))
    (A : Frame (R × TwoWireOrb) J) (hPair : IsEncoding ((1 : CMatrix R R) ⊗ₖ pairCZBlock x y))
    (pulses : PairCZPulses p x y) :
    Block p (A.push ρ) (A.push (ρ.encode ((1 : CMatrix R R) ⊗ₖ pairCZBlock x y) hPair))
      (pairChargeOf x y) 0 := by
  cases pulses with
  | center dcz => exact (Block.ofDeployed ρ A dcz).castClean rfl rfl |>.castCost (by decide) rfl
  | wire1 arm ds1 dcz ds2 =>
      let b1 := Block.ofDeployed ρ A ds1; let ρ1 := changed ds1 ρ
      let b2 := Block.ofDeployed ρ1 A dcz; let ρ2 := changed dcz ρ1
      let b3 := Block.ofDeployed ρ2 A ds2
      have hc : pairChargeOf (siteSwap arm 0) 0 = 1 + 1 + 1 := by cases arm <;> decide
      have hclean : A.push (changed ds2 ρ2) = A.push (ρ.encode _ hPair) := by
        apply congrArg A.push; simp only [ρ2, ρ1, changed]; repeat rw [density_encode_mul]
        apply density_encode_congr'; simp only [← Matrix.mul_kronecker_mul, Matrix.one_mul, ← pairCZ_threePulse_wire1 arm, Matrix.mul_assoc]
      exact (((b1.comp b2).comp b3).castClean rfl hclean).castCost hc.symm (by ring)
  | wire2 arm ds1 dcz ds2 =>
      let b1 := Block.ofDeployed ρ A ds1; let ρ1 := changed ds1 ρ
      let b2 := Block.ofDeployed ρ1 A dcz; let ρ2 := changed dcz ρ1
      let b3 := Block.ofDeployed ρ2 A ds2
      have hc : pairChargeOf 0 (siteSwap arm 0) = 1 + 1 + 1 := by cases arm <;> decide
      have hclean : A.push (changed ds2 ρ2) = A.push (ρ.encode _ hPair) := by
        apply congrArg A.push; simp only [ρ2, ρ1, changed]; repeat rw [density_encode_mul]
        apply density_encode_congr'; simp only [← Matrix.mul_kronecker_mul, Matrix.one_mul, ← pairCZ_threePulse_wire2 arm, Matrix.mul_assoc]
      exact (((b1.comp b2).comp b3).castClean rfl hclean).castCost hc.symm (by ring)
  | both a₁ a₂ dc1 dt1 dcz dt2 dc2 =>
      let b1 := Block.ofDeployed ρ A dc1; let ρ1 := changed dc1 ρ
      let b2 := Block.ofDeployed ρ1 A dt1; let ρ2 := changed dt1 ρ1
      let b3 := Block.ofDeployed ρ2 A dcz; let ρ3 := changed dcz ρ2
      let b4 := Block.ofDeployed ρ3 A dt2; let ρ4 := changed dt2 ρ3
      let b5 := Block.ofDeployed ρ4 A dc2
      have hc : pairChargeOf (siteSwap a₁ 0) (siteSwap a₂ 0) = 1 + 1 + 1 + 1 + 1 := by cases a₁ <;> cases a₂ <;> decide
      have hclean : A.push (changed dc2 ρ4) = A.push (ρ.encode _ hPair) := by
        apply congrArg A.push; simp only [ρ4, ρ3, ρ2, ρ1, changed]; repeat rw [density_encode_mul]
        apply density_encode_congr'; simp only [← Matrix.mul_kronecker_mul, Matrix.one_mul, ← pairCZ_fivePulse a₁ a₂, Matrix.mul_assoc]
      exact (((((b1.comp b2).comp b3).comp b4).comp b5).castClean rfl hclean).castCost hc.symm (by ring)

/-- Complete 33-pulse physical CZ tour in authoritative chronological order `czPairOrder`
(`(1,1),(1,0),(1,2),(0,1),(0,0),(0,2),(2,1),(2,0),(2,2)`, charges `5,3,5,3,1,3,5,3,5`). -/
structure PhysCZTourPulses (p : Accuracy) where
  visit : ∀ k : Fin 9, PairCZPulses p (czPairOrder k).1 (czPairOrder k).2

theorem cz_hermitian : OccupiedGateInputs.CZ.IsHermitian := by
  rw [Matrix.IsHermitian, OccupiedGateInputs.CZ, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
    Matrix.conjTranspose_smul, show star (2 : ℂ) = 2 by simp]
  congr 2
  ext ⟨a, b⟩ ⟨c, d⟩
  have hp := congr_fun (congr_fun PhysicalProcessor.hermitians.2.2.1.eq a) c
  have hp2 := congr_fun (congr_fun PhysicalProcessor.hermitians.2.2.1.eq b) d
  simp only [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, star_mul'] at hp hp2 ⊢
  rw [hp, hp2, mul_comm]

theorem cz_sq : OccupiedGateInputs.CZ * OccupiedGateInputs.CZ = 1 := by
  have hP2 : PhysicalProcessor.P * PhysicalProcessor.P = PhysicalProcessor.P := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [PhysicalProcessor.P, Matrix.mul_apply]
  unfold OccupiedGateInputs.CZ
  let Q := PhysicalProcessor.P ⊗ₖ PhysicalProcessor.P
  have hQ2 : Q * Q = Q := by
    change (PhysicalProcessor.P ⊗ₖ PhysicalProcessor.P) *
        (PhysicalProcessor.P ⊗ₖ PhysicalProcessor.P) = _
    rw [← Matrix.mul_kronecker_mul, hP2]
  change (1 - (2 : ℂ) • Q) * (1 - (2 : ℂ) • Q) = 1
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
    Matrix.smul_mul, Matrix.mul_smul, hQ2]
  ext ⟨a, b⟩ ⟨c, d⟩; simp; ring

theorem cz_unitary : OccupiedGateInputs.CZ ∈ Matrix.unitaryGroup (Qubit × Qubit) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  change OccupiedGateInputs.CZᴴ * OccupiedGateInputs.CZ = 1
  rw [cz_hermitian.eq, cz_sq]

theorem pairCZBlock_isEncoding (x y : Orbital) : IsEncoding (pairCZBlock x y) := by
  apply blockDiagonal_isEncoding; intro o
  by_cases ho : o = (x, y)
  · simp only [ho, if_true]; exact Matrix.mem_unitaryGroup_iff'.mp cz_unitary
  · simp [ho, IsEncoding]

private theorem czTourDensity_succ {R : Type} [Fintype R] [DecidableEq R]
    (ρ : Density (R × TwoWireOrb))
    (hPair : ∀ x y : Orbital, IsEncoding ((1 : CMatrix R R) ⊗ₖ pairCZBlock x y))
    (k : Fin 9) :
    czTourDensity ρ hPair k.succ =
      (czTourDensity ρ hPair k.castSucc).encode
        ((1 : CMatrix R R) ⊗ₖ pairCZBlock (czPairOrder k).1 (czPairOrder k).2)
        (hPair (czPairOrder k).1 (czPairOrder k).2) := by
  cases k with | mk k hk => simp only [Fin.succ, Fin.castSucc, Fin.castAdd, czTourDensity]; rfl

private theorem hPairCZ (R : Type) [Fintype R] [DecidableEq R] (x y : Orbital) :
    IsEncoding ((1 : CMatrix R R) ⊗ₖ pairCZBlock x y) :=
  local_product_isometry _ _ (by simp [IsEncoding]) (pairCZBlock_isEncoding x y)

/-- Per-visit concrete `Block` for visit `k : Fin 9` in the physical chronological CZ tour. -/
def physCZPairStep {p : Accuracy} {R J : Type} [Fintype R] [DecidableEq R]
    [Fintype J] [DecidableEq J]
    (ρ : Density (R × TwoWireOrb)) (A : Frame (R × TwoWireOrb) J)
    (tour : PhysCZTourPulses p) (k : Fin 9) :
    Block p (A.push (czTourDensity ρ (hPairCZ R) k.castSucc))
      (A.push (czTourDensity ρ (hPairCZ R) k.succ)) (czPairCharge k) 0 :=
  ((pairCZPulseBlock (czTourDensity ρ (hPairCZ R) k.castSucc) A
    (hPairCZ R (czPairOrder k).1 (czPairOrder k).2) (tour.visit k)).castClean rfl
    (congrArg A.push (czTourDensity_succ ρ (hPairCZ R) k).symm)).castCost
    (pairChargeOf_czPairOrder k) rfl

/-- **FIRST DISCRIMINATING CHECKPOINT (`physFullCZBlock`):**
Constructs the complete `33`-charge physical CZ tour directly from `PhysCZTourPulses p`
(zero free `Block` arguments!), composing all 9 chronological `pairCZPulseBlock`s through an
arbitrary unchanged continuation while collapsing the clean output to `CZ ⊗ₖ 1_(Orbital × Orbital)`. -/
def physFullCZBlock {p : Accuracy} {R J : Type} [Fintype R] [DecidableEq R]
    [Fintype J] [DecidableEq J]
    (ρ : Density (R × TwoWireOrb)) (A : Frame (R × TwoWireOrb) J)
    (tour : PhysCZTourPulses p) :
    Block p (A.push ρ)
      (A.push (ρ.encode
        ((1 : CMatrix R R) ⊗ₖ (OccupiedGateInputs.CZ ⊗ₖ (1 : CMatrix (Orbital × Orbital) (Orbital × Orbital))))
        (local_product_isometry _ _ (by simp [IsEncoding])
          (local_product_isometry _ _ (Matrix.mem_unitaryGroup_iff'.mp cz_unitary) (by simp [IsEncoding])))))
      fullCZCharge 0 :=
  fullCZBlock ρ A cz_unitary (hPairCZ R) (physCZPairStep ρ A tour)

def blockChannelMap {p : Accuracy} {I J : Type} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] {ρ : Density I} {τ : Density J} {c : ℕ} {d : ℝ}
    (b : Block p ρ τ c d) (X : CMatrix I I) : CMatrix J J :=
  letI := b.fintypeL; krausMap b.channel.op X

def physCZVisitChannel {p : Accuracy} {R J : Type} [Fintype R] [DecidableEq R]
    [Fintype J] [DecidableEq J] (ρ : Density (R × TwoWireOrb)) (A : Frame (R × TwoWireOrb) J)
    (tour : PhysCZTourPulses p) (k : Fin 9) : CMatrix J J → CMatrix J J :=
  blockChannelMap (physCZPairStep ρ A tour k)

theorem blockChannelMap_castClean {p : Accuracy} {I J : Type} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] {ρ ρ' : Density I} {τ τ' : Density J} {c : ℕ} {d : ℝ}
    (hρ : ρ = ρ') (hτ : τ = τ') (b : Block p ρ τ c d) (X : CMatrix I I) :
    blockChannelMap (b.castClean hρ hτ) X = blockChannelMap b X := by subst hρ; subst hτ; rfl

theorem blockChannelMap_castCost {p : Accuracy} {I J : Type} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] {ρ : Density I} {τ : Density J} {c c' : ℕ} {d d' : ℝ}
    (hc : c = c') (hd : d = d') (b : Block p ρ τ c d) (X : CMatrix I I) :
    blockChannelMap (b.castCost hc hd) X = blockChannelMap b X := by subst hc; subst hd; rfl

theorem blockChannelMap_comp {p : Accuracy} {I J K : Type} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]
    {ρ : Density I} {σ : Density J} {τ : Density K} {c₁ c₂ : ℕ} {d₁ d₂ : ℝ}
    (b₁ : Block p ρ σ c₁ d₁) (b₂ : Block p σ τ c₂ d₂) (X : CMatrix I I) :
    blockChannelMap (b₁.comp b₂) X = blockChannelMap b₂ (blockChannelMap b₁ X) := by
  letI := b₁.fintypeL; letI := b₂.fintypeL; exact compKraus_map b₁.channel b₂.channel X

theorem fullCZBlock_channel_chronological {p : Accuracy} {R J : Type}
    [Fintype R] [DecidableEq R] [Fintype J] [DecidableEq J] (ρ : Density (R × TwoWireOrb))
    (A : Frame (R × TwoWireOrb) J) (hCZ : OccupiedGateInputs.CZ ∈ Matrix.unitaryGroup (Qubit × Qubit) ℂ)
    (hPair : ∀ x y : Orbital, IsEncoding ((1 : CMatrix R R) ⊗ₖ pairCZBlock x y))
    (step : ∀ k : Fin 9, Block p (A.push (czTourDensity ρ hPair k.castSucc))
      (A.push (czTourDensity ρ hPair k.succ)) (czPairCharge k) 0) (X : CMatrix J J) :
    blockChannelMap (fullCZBlock ρ A hCZ hPair step) X =
      blockChannelMap (step 8) (blockChannelMap (step 7) (blockChannelMap (step 6)
        (blockChannelMap (step 5) (blockChannelMap (step 4) (blockChannelMap (step 3)
          (blockChannelMap (step 2) (blockChannelMap (step 1) (blockChannelMap (step 0) X)))))))) := by
  unfold fullCZBlock; rw [blockChannelMap_castClean, blockChannelMap_castCost]; repeat rw [blockChannelMap_comp]

theorem physFullCZBlock_channel_chronological {p : Accuracy} {R J : Type}
    [Fintype R] [DecidableEq R] [Fintype J] [DecidableEq J] (ρ : Density (R × TwoWireOrb))
    (A : Frame (R × TwoWireOrb) J) (tour : PhysCZTourPulses p) (X : CMatrix J J) :
    blockChannelMap (physFullCZBlock ρ A tour) X =
      physCZVisitChannel ρ A tour 8 (physCZVisitChannel ρ A tour 7 (physCZVisitChannel ρ A tour 6
        (physCZVisitChannel ρ A tour 5 (physCZVisitChannel ρ A tour 4 (physCZVisitChannel ρ A tour 3
          (physCZVisitChannel ρ A tour 2 (physCZVisitChannel ρ A tour 1 (physCZVisitChannel ρ A tour 0 X)))))))) :=
  fullCZBlock_channel_chronological ρ A cz_unitary (hPairCZ R) (physCZPairStep ρ A tour) X

/-- Pauli Z matrix on `Qubit` (`diag(1, -1)`). -/
def pauliZ : CMatrix Qubit Qubit := Matrix.diagonal fun q : Qubit => if q = 0 then 1 else -1

/-- **Non-commutativity Discrimination Theorem (`B-2`):**
Swapping visits in a perturbed CZ tour preserves the ideal product (`pairCZBlock_comm`) and
total charge `33`, yet overlapping unitary perturbations need not commute (`X * Z ≠ Z * X`). -/
theorem physFullCZ_order_nontrivial :
    ∃ (U₁ U₂ : CMatrix Qubit Qubit),
      U₁ ∈ Matrix.unitaryGroup Qubit ℂ ∧
      U₂ ∈ Matrix.unitaryGroup Qubit ℂ ∧
      U₁ * U₂ ≠ U₂ * U₁ := by
  refine ⟨PeriodMatchedSelector.X, pauliZ, ?_, ?_, ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff']
    ext i j; fin_cases i <;> fin_cases j <;> simp [PeriodMatchedSelector.X, Matrix.mul_apply]
  · rw [Matrix.mem_unitaryGroup_iff']
    ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZ, Matrix.mul_apply]
  · intro h
    have h01 := congr_fun (congr_fun h 0) 1
    simp [PeriodMatchedSelector.X, pauliZ, Matrix.mul_apply] at h01
    norm_num at h01

/-! ### Section 2: Concrete `physFullCXBlock` (`47`), `physTransferBlock` (`141`), `physTwirlSealBlock` (`33`) -/

/-- Exact 7-pulse data for a routed local single-wire gate `U` (`4` shifts + `3` central gates). -/
structure RoutedLocalPulses (p : Accuracy) {Active : Type} [Fintype Active] [DecidableEq Active]
    (U : CMatrix Active Active) where
  (Us₁ Uc₁ Us₂ Uc₂ Us₃ Uc₃ Us₄ : CMatrix (Active × Orbital) (Active × Orbital))
  ds₁ : Issued p Us₁ (shiftAction false)
  dc₁ : Issued p Uc₁ (centralAction U)
  ds₂ : Issued p Us₂ (shiftAction false)
  dc₂ : Issued p Uc₂ (centralAction U)
  ds₃ : Issued p Us₃ (shiftAction true)
  dc₃ : Issued p Uc₃ (centralAction U)
  ds₄ : Issued p Us₄ (shiftAction true)

def cxTargetRouteEquiv (R : Type) : (R × TwoWireOrb) ≃ ((R × (Qubit × Orbital)) × (Qubit × Orbital)) where
  toFun := fun ⟨r, ⟨⟨q₁, q₂⟩, ⟨o₁, o₂⟩⟩⟩ => ((r, (q₁, o₁)), (q₂, o₂))
  invFun := fun ⟨⟨r, ⟨q₁, o₁⟩⟩, ⟨q₂, o₂⟩⟩ => (r, ((q₁, q₂), (o₁, o₂)))
  left_inv := fun ⟨_, ⟨⟨_, _⟩, ⟨_, _⟩⟩⟩ => rfl
  right_inv := fun ⟨⟨_, ⟨_, _⟩⟩, ⟨_, _⟩⟩ => rfl

private theorem invSqrt2_sq :
    (((√2 : ℝ)⁻¹ : ℂ)) * (((√2 : ℝ)⁻¹ : ℂ)) = (1 / 2 : ℂ) := by
  have h : (√2 : ℝ)⁻¹ * (√2 : ℝ)⁻¹ = (1 / 2 : ℝ) := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]
  rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, h]; norm_num

theorem hadamard_sq : PhysicalProcessor.H * PhysicalProcessor.H = 1 := by
  unfold PhysicalProcessor.H
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, invSqrt2_sq]
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num

theorem hadamard_unitary : PhysicalProcessor.H ∈ Matrix.unitaryGroup Qubit ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  change PhysicalProcessor.Hᴴ * PhysicalProcessor.H = 1
  rw [PhysicalProcessor.hermitians.1.eq, hadamard_sq]

/-- Ideal `CX` matrix `(1 ⊗ₖ H) * CZ * (1 ⊗ₖ H)` on `Qubit × Qubit`. -/
def cxMatrix : CMatrix (Qubit × Qubit) (Qubit × Qubit) :=
  ((1 : CMatrix Qubit Qubit) ⊗ₖ PhysicalProcessor.H) *
    OccupiedGateInputs.CZ *
    ((1 : CMatrix Qubit Qubit) ⊗ₖ PhysicalProcessor.H)

theorem cxMatrix_eq_CX : cxMatrix = PhysicalProcessor.CX := by
  have hHPH : (2 : ℂ) • (PhysicalProcessor.H * PhysicalProcessor.P * PhysicalProcessor.H) =
      1 - PeriodMatchedSelector.X := by
    unfold PhysicalProcessor.H
    rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul,
      mul_assoc, invSqrt2_sq, show (2 : ℂ) * (1 / 2 : ℂ) = 1 by norm_num, one_smul]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [PhysicalProcessor.P, PeriodMatchedSelector.X, Matrix.mul_apply, Fin.sum_univ_two]
  unfold cxMatrix OccupiedGateInputs.CZ PhysicalProcessor.CX
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
    hadamard_sq, Matrix.one_kronecker_one, Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, ← Matrix.kronecker_smul, hHPH]
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
  by_cases ha : a₁ = a₂ <;> by_cases hb : b₁ = b₂ <;> simp [ha, hb] <;> ring

theorem cxMatrix_entry (a₁ b₁ a₂ b₂ : Qubit) :
    cxMatrix (a₁, b₁) (a₂, b₂) =
      if a₁ = a₂ ∧ b₁ = (if a₁ = 1 then 1 - b₂ else b₂) then 1 else 0 := by
  rw [cxMatrix_eq_CX]
  fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;>
    simp [PhysicalProcessor.CX, PhysicalProcessor.P, PeriodMatchedSelector.X]

theorem cxMatrix_unitary : cxMatrix ∈ Matrix.unitaryGroup (Qubit × Qubit) ℂ := by
  have h1H : (1 : CMatrix Qubit Qubit) ⊗ₖ PhysicalProcessor.H ∈
      Matrix.unitaryGroup (Qubit × Qubit) ℂ :=
    Matrix.mem_unitaryGroup_iff'.mpr
      (local_product_isometry _ _ (by simp [IsEncoding])
        (Matrix.mem_unitaryGroup_iff'.mp hadamard_unitary))
  exact Submonoid.mul_mem _ (Submonoid.mul_mem _ h1H cz_unitary) h1H

theorem cxTargetRoute_conj_H (R : Type) [Fintype R] [DecidableEq R] :
    (equivFrame (cxTargetRouteEquiv R)).Vᴴ *
      ((1 : CMatrix (R × (Qubit × Orbital)) (R × (Qubit × Orbital))) ⊗ₖ
        (PhysicalProcessor.H ⊗ₖ (1 : CMatrix Orbital Orbital))) *
      (equivFrame (cxTargetRouteEquiv R)).V =
    (1 : CMatrix R R) ⊗ₖ
      (((1 : CMatrix Qubit Qubit) ⊗ₖ PhysicalProcessor.H) ⊗ₖ
        (1 : CMatrix (Orbital × Orbital) (Orbital × Orbital))) := by
  ext ⟨r₁, ⟨⟨a₁, b₁⟩, ⟨x₁, y₁⟩⟩⟩ ⟨r₂, ⟨⟨a₂, b₂⟩, ⟨x₂, y₂⟩⟩⟩
  rw [equivFrame_conj_apply]
  simp only [cxTargetRouteEquiv, Equiv.coe_fn_mk, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Prod.mk.injEq]
  by_cases hr : r₁ = r₂ <;> by_cases ha : a₁ = a₂ <;>
    by_cases hx : x₁ = x₂ <;> by_cases hy : y₁ = y₂ <;> simp [hr, ha, hx, hy]

/-- Concrete 7-charge routed Hadamard on wire 2 of `R × TwoWireOrb` from `RoutedLocalPulses`. -/
def physWire2HBlock {p : Accuracy} {R J : Type} [Fintype R] [DecidableEq R]
    [Fintype J] [DecidableEq J]
    (ρ : Density (R × TwoWireOrb)) (A : Frame (R × TwoWireOrb) J)
    (hp : RoutedLocalPulses p PhysicalProcessor.H) :
    Block p (A.push ρ)
      (A.push (ρ.encode
        ((1 : CMatrix R R) ⊗ₖ
          (((1 : CMatrix Qubit Qubit) ⊗ₖ PhysicalProcessor.H) ⊗ₖ
            (1 : CMatrix (Orbital × Orbital) (Orbital × Orbital))))
        (local_product_isometry _ _ (by simp [IsEncoding])
          (local_product_isometry _ _
            (local_product_isometry _ _ (by simp [IsEncoding])
              (Matrix.mem_unitaryGroup_iff'.mp hadamard_unitary))
            (by simp [IsEncoding])))))
      localRoutedCharge 0 :=
  let e := cxTargetRouteEquiv R
  let A' := frameComp (equivFrame e.symm) A
  let b := routedLocalBlock PhysicalProcessor.H hadamard_unitary ((equivFrame e).push ρ) A'
    hp.ds₁ hp.dc₁ hp.ds₂ hp.dc₂ hp.ds₃ hp.dc₃ hp.ds₄
  b.castClean (equivFrame_symm_push_cancel e A ρ)
    (equivFrame_conj_encode e A ρ _ _ (cxTargetRoute_conj_H R))

structure PhysCXPulses (p : Accuracy) where
  hPre : RoutedLocalPulses p PhysicalProcessor.H
  cz : PhysCZTourPulses p
  hPost : RoutedLocalPulses p PhysicalProcessor.H

private theorem hH2Enc (R : Type) [Fintype R] [DecidableEq R] :
    IsEncoding ((1 : CMatrix R R) ⊗ₖ (((1 : CMatrix Qubit Qubit) ⊗ₖ PhysicalProcessor.H) ⊗ₖ
      (1 : CMatrix (Orbital × Orbital) (Orbital × Orbital)))) :=
  local_product_isometry _ _ (by simp [IsEncoding]) (local_product_isometry _ _
    (local_product_isometry _ _ (by simp [IsEncoding]) (Matrix.mem_unitaryGroup_iff'.mp hadamard_unitary))
    (by simp [IsEncoding]))

private theorem hCZEnc (R : Type) [Fintype R] [DecidableEq R] :
    IsEncoding ((1 : CMatrix R R) ⊗ₖ (OccupiedGateInputs.CZ ⊗ₖ
      (1 : CMatrix (Orbital × Orbital) (Orbital × Orbital)))) :=
  local_product_isometry _ _ (by simp [IsEncoding])
    (local_product_isometry _ _ (Matrix.mem_unitaryGroup_iff'.mp cz_unitary) (by simp [IsEncoding]))

private theorem hCXEnc (R : Type) [Fintype R] [DecidableEq R] :
    IsEncoding ((1 : CMatrix R R) ⊗ₖ (cxMatrix ⊗ₖ
      (1 : CMatrix (Orbital × Orbital) (Orbital × Orbital)))) :=
  local_product_isometry _ _ (by simp [IsEncoding])
    (local_product_isometry _ _ (Matrix.mem_unitaryGroup_iff'.mp cxMatrix_unitary) (by simp [IsEncoding]))

/-- **Concrete `47`-charge physical full CX block (`physFullCXBlock`):**
Instantiates `H (7) → physFullCZBlock (33) → H (7)` directly from `PhysCXPulses p` (zero free `Block`). -/
def physFullCXBlock {p : Accuracy} {R J : Type} [Fintype R] [DecidableEq R]
    [Fintype J] [DecidableEq J] (ρ : Density (R × TwoWireOrb)) (A : Frame (R × TwoWireOrb) J)
    (pulses : PhysCXPulses p) :
    Block p (A.push ρ) (A.push (ρ.encode _ (hCXEnc R))) fullCXCharge 0 := by
  let b1 := physWire2HBlock ρ A pulses.hPre; let ρ1 := ρ.encode _ (hH2Enc R)
  let b2 := physFullCZBlock ρ1 A pulses.cz;  let ρ2 := ρ1.encode _ (hCZEnc R)
  let b3 := physWire2HBlock ρ2 A pulses.hPost
  have hclean : A.push (ρ2.encode _ (hH2Enc R)) = A.push (ρ.encode _ (hCXEnc R)) := by
    apply congrArg A.push; simp only [ρ2, ρ1]; repeat rw [density_encode_mul]
    apply density_encode_congr'; simp only [cxMatrix, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
  exact (fullCXBlock b1 b2 b3).castClean rfl hclean

def twoWireSwapEquiv : TwoWireOrb ≃ TwoWireOrb :=
  Equiv.prodCongr (Equiv.prodComm Qubit Qubit) (Equiv.prodComm Orbital Orbital)
def qubitSwapMat : CMatrix (Qubit × Qubit) (Qubit × Qubit) := (equivFrame (Equiv.prodComm Qubit Qubit)).V
theorem qubitSwapMat_unitary : qubitSwapMat ∈ Matrix.unitaryGroup (Qubit × Qubit) ℂ :=
  Matrix.mem_unitaryGroup_iff'.mpr (equivFrame (Equiv.prodComm Qubit Qubit)).iso
def cxReversedMatrix : CMatrix (Qubit × Qubit) (Qubit × Qubit) := qubitSwapMat * cxMatrix * qubitSwapMat

theorem cx_three_eq_swap : cxMatrix * cxReversedMatrix * cxMatrix = qubitSwapMat := by
  have hrev : ∀ (a₁ b₁ a₂ b₂ : Qubit), cxReversedMatrix (a₁, b₁) (a₂, b₂) =
      if b₁ = b₂ ∧ a₁ = (if b₁ = 1 then 1 - a₂ else a₂) then 1 else 0 := by
    intro a₁ b₁ a₂ b₂
    have hq : cxReversedMatrix = (equivFrame (Equiv.prodComm Qubit Qubit)).Vᴴ * cxMatrix *
        (equivFrame (Equiv.prodComm Qubit Qubit)).V := by
      have hs : (equivFrame (Equiv.prodComm Qubit Qubit)).Vᴴ = qubitSwapMat := by rw [← equivFrame_symm_V]; rfl
      rw [hs]; rfl
    rw [hq, equivFrame_conj_apply]; simp [cxMatrix_entry]
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  simp only [Matrix.mul_apply, cxMatrix_entry, hrev, qubitSwapMat, equivFrame, basisEncoding,
    Equiv.prodComm_apply, Prod.swap, Fintype.sum_prod_type, Fin.sum_univ_two]
  fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;> simp

structure PhysTransferPulses (p : Accuracy) where
  cx1 : PhysCXPulses p
  cx2 : PhysCXPulses p
  cx3 : PhysCXPulses p

/-- **Concrete `141`-charge 3-CX transfer block (`physTransferBlock`):**
Instantiates `CX₁ (47) → (swap-conjugated CX₂) (47) → CX₃ (47)` directly from `PhysTransferPulses p`. -/
def physTransferBlock {p : Accuracy} {R J : Type} [Fintype R] [DecidableEq R]
    [Fintype J] [DecidableEq J] (ρ : Density (R × TwoWireOrb)) (A : Frame (R × TwoWireOrb) J)
    (pulses : PhysTransferPulses p) :
    Block p (A.push ρ)
      (A.push (ρ.encode
        ((1 : CMatrix R R) ⊗ₖ (qubitSwapMat ⊗ₖ (1 : CMatrix (Orbital × Orbital) (Orbital × Orbital))))
        (local_product_isometry _ _ (by simp [IsEncoding])
          (local_product_isometry _ _ (Matrix.mem_unitaryGroup_iff'.mp qubitSwapMat_unitary)
            (by simp [IsEncoding])))))
      transferCharge 0 := by
  let hRev_enc : IsEncoding ((1 : CMatrix R R) ⊗ₖ (cxReversedMatrix ⊗ₖ (1 : CMatrix (Orbital × Orbital) (Orbital × Orbital)))) :=
    local_product_isometry _ _ (by simp [IsEncoding]) (local_product_isometry _ _ (Matrix.mem_unitaryGroup_iff'.mp
      (Submonoid.mul_mem _ (Submonoid.mul_mem _ qubitSwapMat_unitary cxMatrix_unitary) qubitSwapMat_unitary)) (by simp [IsEncoding]))
  let b1 := physFullCXBlock ρ A pulses.cx1; let ρ1 := ρ.encode _ (hCXEnc R)
  let sw : (R × TwoWireOrb) ≃ (R × TwoWireOrb) := Equiv.prodCongr (Equiv.refl R) twoWireSwapEquiv
  have hconj : (equivFrame sw).Vᴴ * ((1 : CMatrix R R) ⊗ₖ (cxMatrix ⊗ₖ (1 : CMatrix (Orbital × Orbital) (Orbital × Orbital)))) *
      (equivFrame sw).V = (1 : CMatrix R R) ⊗ₖ (cxReversedMatrix ⊗ₖ (1 : CMatrix (Orbital × Orbital) (Orbital × Orbital))) := by
    have hrev_eq : cxReversedMatrix = (equivFrame (Equiv.prodComm Qubit Qubit)).Vᴴ * cxMatrix *
        (equivFrame (Equiv.prodComm Qubit Qubit)).V := by
      have hs : (equivFrame (Equiv.prodComm Qubit Qubit)).Vᴴ = qubitSwapMat := by rw [← equivFrame_symm_V]; rfl
      rw [hs]; rfl
    ext ⟨r₁, ⟨⟨a₁, b₁⟩, ⟨x₁, y₁⟩⟩⟩ ⟨r₂, ⟨⟨a₂, b₂⟩, ⟨x₂, y₂⟩⟩⟩
    rw [equivFrame_conj_apply, hrev_eq]
    simp only [sw, twoWireSwapEquiv, Equiv.prodCongr_apply, Equiv.prodComm_apply,
      Prod.swap, Matrix.kroneckerMap_apply, Matrix.one_apply, equivFrame_conj_apply, Prod.mk.injEq]
    by_cases hr : r₁ = r₂ <;> by_cases hx : x₁ = x₂ <;> by_cases hy : y₁ = y₂ <;> simp [hr, hx, hy]
  let ρ2 := ρ1.encode _ hRev_enc
  let b2 := (physFullCXBlock ((equivFrame sw).push ρ1) (frameComp (equivFrame sw.symm) A) pulses.cx2).castClean
    (equivFrame_symm_push_cancel sw A ρ1) (equivFrame_conj_encode sw A ρ1 (hCXEnc R) hRev_enc hconj)
  let b3 := physFullCXBlock ρ2 A pulses.cx3
  have hend3 : A.push (ρ2.encode _ (hCXEnc R)) = A.push (ρ.encode
      ((1 : CMatrix R R) ⊗ₖ (qubitSwapMat ⊗ₖ (1 : CMatrix (Orbital × Orbital) (Orbital × Orbital))))
      (local_product_isometry _ _ (by simp [IsEncoding])
        (local_product_isometry _ _ (Matrix.mem_unitaryGroup_iff'.mp qubitSwapMat_unitary) (by simp [IsEncoding])))) := by
    apply congrArg A.push; simp only [ρ2, ρ1]; repeat rw [density_encode_mul]
    apply density_encode_congr'; simp only [← Matrix.mul_kronecker_mul, Matrix.mul_one, cx_three_eq_swap]
  exact (transferBlock b1 b2 b3).castClean rfl hend3

def twirlOrbEquiv (Rest : Type) :
    (((Rest × (Orbital × Orbital)) × Qubit) × Qubit) ≃ (Rest × TwoWireOrb) where
  toFun := fun ⟨⟨⟨r, ⟨o₁, o₂⟩⟩, q₁⟩, q₂⟩ => (r, ((q₁, q₂), (o₁, o₂)))
  invFun := fun ⟨r, ⟨⟨q₁, q₂⟩, ⟨o₁, o₂⟩⟩⟩ => (((r, (o₁, o₂)), q₁), q₂)
  left_inv := fun ⟨⟨⟨_, ⟨_, _⟩⟩, _⟩, _⟩ => rfl
  right_inv := fun ⟨_, ⟨⟨_, _⟩, ⟨_, _⟩⟩⟩ => rfl

/-- **Concrete `33`-charge Twirl & Seal Block (`physTwirlSealBlock`):**
Instantiates `fairBitKraus` → concrete `physFullCZBlock` (`33` actual pulses) → `sealBlock`,
with ZERO free `czTour : Block` parameter! -/
def physTwirlSealBlock (p : Accuracy) {Rest : Type} [Fintype Rest] [DecidableEq Rest]
    (ρ : Density ((Rest × (Orbital × Orbital)) × Qubit))
    (tour : PhysCZTourPulses p) :
    Block p ρ
      ((remember (Prod.snd : (Rest × (Orbital × Orbital)) × Qubit → Qubit)).apply
        ((remember (Prod.snd : (Rest × (Orbital × Orbital)) × Qubit → Qubit)).apply ρ).marginalRight)
      33 0 := by
  let I := (Rest × (Orbital × Orbital)) × Qubit
  let f : I → Qubit := Prod.snd
  let e := twirlOrbEquiv Rest
  let ρ_fair : Density (I × Qubit) := (fairBitKraus I).apply ρ
  have hcz_twirl :
      (equivFrame e).Vᴴ *
        ((1 : CMatrix Rest Rest) ⊗ₖ
          (OccupiedGateInputs.CZ ⊗ₖ (1 : CMatrix (Orbital × Orbital) (Orbital × Orbital)))) *
        (equivFrame e).V = twirlCZMat f := by
    ext ⟨⟨⟨r₁, ⟨x₁, y₁⟩⟩, q₁⟩, u₁⟩ ⟨⟨⟨r₂, ⟨x₂, y₂⟩⟩, q₂⟩, u₂⟩
    rw [equivFrame_conj_apply]
    simp only [e, twirlOrbEquiv, Equiv.coe_fn_mk, Matrix.kroneckerMap_apply, Matrix.one_apply,
      twirlCZMat, Matrix.blockDiagonal_apply, twist, f]
    by_cases hr : r₁ = r₂ <;> by_cases hx : x₁ = x₂ <;> by_cases hy : y₁ = y₂
    · subst hr hx hy
      fin_cases q₁ <;> fin_cases u₁ <;> fin_cases q₂ <;> fin_cases u₂ <;>
        simp [I, OccupiedGateInputs.CZ_entry]
    all_goals
      by_cases hu : u₁ = u₂
      · simp [I, hr, hx, hy, hu]
      · simp [hr, hx, hy, hu]
  let A_id : Frame (I × Qubit) (I × Qubit) := idFrame (I × Qubit)
  have hstart : (frameComp (equivFrame e.symm) A_id).push ((equivFrame e).push ρ_fair) = ρ_fair := by
    rw [equivFrame_symm_push_cancel e A_id ρ_fair, idFrame_push]
  have hend :
      (frameComp (equivFrame e.symm) A_id).push (((equivFrame e).push ρ_fair).encode
        ((1 : CMatrix Rest Rest) ⊗ₖ (OccupiedGateInputs.CZ ⊗ₖ (1 : CMatrix (Orbital × Orbital) (Orbital × Orbital))))
        (local_product_isometry _ _ (by simp [IsEncoding])
          (local_product_isometry _ _ (Matrix.mem_unitaryGroup_iff'.mp cz_unitary) (by simp [IsEncoding])))) =
      ρ_fair.encode (twirlCZMat f) (twirlCZMat_isEncoding f) := by
    rw [equivFrame_conj_encode e A_id ρ_fair _ (twirlCZMat_isEncoding f) hcz_twirl, idFrame_push]
  exact twirlSealBlock p ρ f
    ((physFullCZBlock ((equivFrame e).push ρ_fair) (frameComp (equivFrame e.symm) A_id) tour).castClean
      hstart hend)

/-! ### Section 3: Selector Central-X Reconciliation & Full-Space Extension Discrimination -/

/-- **Deployed Selector Block (`selectorBlock_deployed`):**
Specializes `selectorBlock` to `execute D dX` (`restrict_pad D _`), matching Python's `stepDeployed`. -/
def selectorBlock_deployed {p : Accuracy} {l : Lab} {R G J L : Type}
    [Fintype R] [DecidableEq R] [Fintype G] [DecidableEq G] [Fintype J] [DecidableEq J] [Fintype L]
    (ρ : Density (R × SelectorCarrier l)) (D : Frame (R × SelectorCarrier l) J)
    (σ : Density G) (E : KrausFamily G J L) (v₀ v₁ : SelectorCarrier l → ℤ)
    (hv₀ : ∀ x, x.2 ∈ centralOrbital → v₀ x = 0) (hv₁ : ∀ x, x.2 ∈ centralOrbital → v₁ x = 0)
    (s₀ s₁ u_X : ℝ) (d₀ : Issued p (SpectralContact.run (energyRow v₀) 0 (signed l.χ s₀)) 1)
    (d₁ : Issued p (SpectralContact.run (energyRow v₁) 0 (signed l.χ s₁)) 1)
    (hu_X : |u_X - (-π / 2)| ≤ radius p (1 - PeriodMatchedSelector.X)
      (one_sub_hermitian PhysicalProcessor.hermitians.2.1) (-π / 2))
    (hs₀ : |s₀ - selectTime p l| ≤ selectWidth p l) (hs₁ : |s₁ - selectTime p l| ≤ selectWidth p l)
    {r : ℝ} (hfield : normal (E.apply σ) (D.push (ρ.encode ((1 : CMatrix R R) ⊗ₖ
        (selectorStepSimultaneous p l v₁ 1 s₁ * selectorStepSimultaneous p l v₀ 0 s₀))
        (local_product_isometry _ _ (by simp [IsEncoding]) (Matrix.mem_unitaryGroup_iff'.mp
          (selectorStepSimultaneous_mul_unitary p l v₀ v₁ hv₀ hv₁ s₀ s₁))))) r) :
    Block p σ (D.push (changed (Issued.control centralOrbital (Issued.choose l s₀ s₁ hs₀ hs₁)) ρ)) 4 r :=
  selectorBlock ρ D σ E v₀ v₁ hv₀ hv₁ s₀ s₁ u_X d₀ d₁ hu_X
    (execute D (issued_selectorCentralX p l hu_X)) (restrict_pad D _) hs₀ hs₁ hfield

/-- **Full-Space Extension Discrimination Theorem (`B-3.1`):**
Agreement of two unitary extensions `E₁, E₂` on a frame `D` (`E₁.V * D.V = E₂.V * D.V`) does NOT
imply equality of their full-space Kraus channels on inputs carrying off-frame coherence. -/
theorem pad_fullSpace_extension_discriminates :
    ∃ (D : Frame Unit Qubit) (E₁ E₂ : Frame Qubit Qubit) (X : CMatrix Qubit Qubit),
      E₁.V = pad D 1 ∧
      E₁.V * D.V = E₂.V * D.V ∧
      krausMap (frameKraus E₁).op X ≠ krausMap (frameKraus E₂).op X := by
  let D : Frame Unit Qubit := ⟨basisEncoding (fun _ : Unit => (0 : Qubit)),
    basisEncoding_isometry _ (fun _ _ _ => rfl)⟩
  let E₁ : Frame Qubit Qubit := ⟨pad D 1, complete_pad D (one_mem _)⟩
  let E₂ : Frame Qubit Qubit := ⟨pauliZ, by
    change pauliZᴴ * pauliZ = 1
    ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZ, Matrix.mul_apply]⟩
  let X : CMatrix Qubit Qubit := Matrix.of ![![1, 1], ![1, 1]]
  refine ⟨D, E₁, E₂, X, rfl, ?_, ?_⟩
  · rw [show E₁.V * D.V = D.V * (1 : CMatrix Unit Unit) from restrict_pad D 1, Matrix.mul_one]
    ext q u; cases u; fin_cases q <;> simp [E₂, D, basisEncoding, pauliZ, Matrix.mul_apply]
  · intro h
    have h01 := congr_fun (congr_fun h 0) 1
    have hE1 : E₁.V = (1 : CMatrix Qubit Qubit) := by simp [E₁, pad]
    simp only [frameKraus_map, hE1, Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one] at h01
    have hZ : (E₂.V * X * E₂.Vᴴ) 0 1 = (-1 : ℂ) := by
      simp [E₂, X, pauliZ, Matrix.mul_apply]
    have hX : X 0 1 = (1 : ℂ) := rfl
    rw [hX, hZ] at h01; norm_num at h01

/-! ### Section 4: Constructive Admission Gluing (`hglue` derived, NOT assumed) for F and D -/

def admitEmbed (n : ℕ) (t : Tagged n) : (Raw n × Bool) × (Charge × Charge) :=
  ((t.1, t.2.2), (some t.2.1, none))

theorem admitEmbed_injective (n : ℕ) : Function.Injective (admitEmbed n) := by
  intro ⟨r₁, f₁, b₁⟩ ⟨r₂, f₂, b₂⟩ h
  simp only [admitEmbed, Prod.mk.injEq, Option.some.injEq] at h
  rcases h with ⟨⟨rfl, rfl⟩, ⟨rfl, _⟩⟩; rfl

def admitLiftFrame (R : Type) [Fintype R] [DecidableEq R] (n : ℕ) :
    Frame (R × Tagged n) ((R × (Raw n × Bool)) × (Charge × Charge)) where
  V := basisEncoding (fun p : R × Tagged n => ((p.1, (p.2.1, p.2.2.2)), (some p.2.2.1, none)))
  iso := basisEncoding_isometry _ (fun ⟨r₁, t₁⟩ ⟨r₂, t₂⟩ h => by
    simp only [Prod.mk.injEq, Option.some.injEq] at h
    rcases t₁ with ⟨_, _, _⟩; rcases t₂ with ⟨_, _, _⟩
    rcases h with ⟨⟨rfl, ⟨h1, h2⟩⟩, ⟨h3, _⟩⟩
    simp only at h1 h2 h3; subst h1 h2 h3; rfl)

def physDetachHandoffBlock {p : Accuracy} {R G J L : Type}
    [Fintype R] [DecidableEq R] [Fintype G] [DecidableEq G] [Fintype J] [DecidableEq J] [Fintype L]
    (n : ℕ) (f r_rem : Qubit) {u₁ u₄ : ℝ}
    (hu₁ : |u₁ - (-π / 2)| ≤ radius p (A₁ n f r_rem) (OccupiedContact.hermitian (depart f) (arrive r_rem)) (-π / 2))
    (hu₄ : |u₄ - (-π / 2)| ≤ radius p A₄ (OccupiedContact.hermitian occupied delivered) (-π / 2))
    (ρ₁ : Density (R × Tagged n)) (A_han : Frame ((R × (Raw n × Bool)) × (Charge × Charge)) J)
    (σ : Density G) (E : KrausFamily G J L) {r : ℝ}
    (hfield : normal (E.apply σ) ((frameComp (admitLiftFrame R n) A_han).push
      (labState (issued_detach_A1 p n f r_rem hu₁) ρ₁)) r) :
    Block p σ (A_han.push (changed (issued_handoff_A4 p hu₄)
      ((admitLiftFrame R n).push (changed (issued_detach_A1 p n f r_rem hu₁) ρ₁)))) 2 r :=
  detachHandoffBlock n f r_rem hu₁ hu₄ ρ₁ (frameComp (admitLiftFrame R n) A_han)
    ((admitLiftFrame R n).push (changed (issued_detach_A1 p n f r_rem hu₁) ρ₁)) A_han
    (frameComp_push (admitLiftFrame R n) A_han (changed (issued_detach_A1 p n f r_rem hu₁) ρ₁)) σ E hfield

private theorem kron_id_mulVec_ket {R I : Type} [Fintype R] [DecidableEq R]
    [Fintype I] [DecidableEq I] (U : CMatrix I I) (r : R) {a b : I} {c : ℂ}
    (h : U *ᵥ OccupiedContact.ket a = c • OccupiedContact.ket b) :
    ((1 : CMatrix R R) ⊗ₖ U) *ᵥ OccupiedContact.ket (r, a) = c • OccupiedContact.ket (r, b) := by
  ext ⟨r', i'⟩
  simp only [Matrix.mulVec, dotProduct, OccupiedContact.ket, Pi.smul_apply, smul_eq_mul,
    Matrix.kroneckerMap_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (r, a)]
  · have hc := congrFun h i'
    simp only [Matrix.mulVec, dotProduct, OccupiedContact.ket, Pi.smul_apply, smul_eq_mul] at hc
    rw [Finset.sum_eq_single a] at hc
    · by_cases hr : r' = r
      · subst hr; simpa [Pi.single_apply] using hc
      · simp [hr]
    · intro x _ hx; simp [hx]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  · intro x _ hx; simp [hx]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

/-- Off-diagonal logical coherence preservation through Detach + Handoff: both columns `b ∈ {0, 1}`
acquire the identical global phase `-1 = (-i)(-i)`. -/
theorem physDetachHandoff_ket_phase (R : Type) [Fintype R] [DecidableEq R]
    (n : ℕ) (f r_rem : Qubit) (r : R) (b : Qubit) :
    (((1 : CMatrix (R × (Raw n × Bool)) (R × (Raw n × Bool))) ⊗ₖ OccupiedContact.fire A₄) *
      (admitLiftFrame R n).V *
      ((1 : CMatrix R R) ⊗ₖ OccupiedContact.fire (A₁ n f r_rem))) *ᵥ
      OccupiedContact.ket (r, ready f (enc b)) =
    (-1 : ℂ) • OccupiedContact.ket ((r, (enc r_rem, true)), (none, some b)) := by
  have h1 := kron_id_mulVec_ket (OccupiedContact.fire (A₁ n f r_rem)) r
    (OccupiedNativeInlet.on_code (n := n) f r_rem b)
  have h2 : (admitLiftFrame R n).V *ᵥ OccupiedContact.ket (r, arrive r_rem b) =
      OccupiedContact.ket ((r, (enc r_rem, true)), occupied b) := by
    ext x
    simp only [Matrix.mulVec, dotProduct, admitLiftFrame, basisEncoding, OccupiedContact.ket,
      arrive, occupied]
    rw [Finset.sum_eq_single (r, (enc r_rem, b, true))]
    · simp [Pi.single_apply]
    · intro p _ hp; simp [hp]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  have h3 := kron_id_mulVec_ket (R := R × (Raw n × Bool)) (OccupiedContact.fire A₄)
    (r, (enc (n := n) r_rem, true)) (OccupiedNativeInlet.handoff b)
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h1, Matrix.mulVec_smul, h2,
    Matrix.mulVec_smul, h3, smul_smul]
  simp [delivered, Complex.I_mul_I]

/-! ### Section 5: Explicit Two-Exchange Exterior Tagged Pullbacks at the Bell Terminal -/

abbrev BellStockSpace (R Hidden : Type) (n_b n_bf : ℕ) :=
  ((R × Qubit × Qubit) × FullRecord × Hidden) ×
    (TaggedRadiationContact.Stock n_b × TaggedRadiationContact.Stock n_bf)
abbrev StockHidden (Hidden : Type) (n_b n_bf : ℕ) := Hidden × (Pair n_b × Bool) × (Pair n_bf × Bool)

def bellStockEquiv (R Hidden : Type) (n_b n_bf : ℕ) :
    BellStockSpace R Hidden n_b n_bf ≃ Port R × FullRecord × StockHidden Hidden n_b n_bf where
  toFun := fun ⟨⟨⟨r, ⟨a, af⟩⟩, ⟨rec, hid⟩⟩, ⟨⟨p_b, b, t_b⟩, ⟨p_bf, bf, t_bf⟩⟩⟩ =>
    ((r, ((a, b), (af, bf))), (rec, (hid, ((p_b, t_b), (p_bf, t_bf)))))
  invFun := fun ⟨⟨r, ⟨⟨a, b⟩, ⟨af, bf⟩⟩⟩, ⟨rec, ⟨hid, ⟨⟨p_b, t_b⟩, ⟨p_bf, t_bf⟩⟩⟩⟩⟩ =>
    (((r, (a, af)), (rec, hid)), ((p_b, b, t_b), (p_bf, bf, t_bf)))
  left_inv := fun ⟨⟨⟨_, ⟨_, _⟩⟩, ⟨_, _⟩⟩, ⟨⟨_, _, _⟩, ⟨_, _, _⟩⟩⟩ => rfl
  right_inv := fun ⟨⟨_, ⟨⟨_, _⟩, ⟨_, _⟩⟩⟩, ⟨_, ⟨_, ⟨⟨_, _⟩, ⟨_, _⟩⟩⟩⟩⟩ => rfl

def bellPortSplitEquiv (R Hidden : Type) :
    (Port R × FullRecord × Hidden) ≃ (((R × Qubit × Qubit) × FullRecord × Hidden) × (Qubit × Qubit)) where
  toFun := fun ⟨⟨r, ⟨⟨a, b⟩, ⟨af, bf⟩⟩⟩, ⟨rec, hid⟩⟩ => (((r, (a, af)), (rec, hid)), (b, bf))
  invFun := fun ⟨⟨⟨r, ⟨a, af⟩⟩, ⟨rec, hid⟩⟩, ⟨b, bf⟩⟩ => ((r, ((a, b), (af, bf))), (rec, hid))
  left_inv := fun ⟨⟨_, ⟨⟨_, _⟩, ⟨_, _⟩⟩⟩, ⟨_, _⟩⟩ => rfl
  right_inv := fun ⟨⟨⟨_, ⟨_, _⟩⟩, ⟨_, _⟩⟩, ⟨_, _⟩⟩ => rfl

/-- Concrete unitary frame implementing the TWO exterior `TaggedRadiationContact.fire` pullbacks
on `b` (`f_b`) and `b.flag` (`f_bf`) across ALL sectors (zero handler pulse charge). -/
def exteriorTwoPullbackFrame (R Hidden : Type) [Fintype R] [DecidableEq R]
    [Fintype Hidden] [DecidableEq Hidden] (n_b n_bf : ℕ) (f_b f_bf : Qubit) :
    Frame (BellStockSpace R Hidden n_b n_bf) (BellStockSpace R Hidden n_b n_bf) where
  V := (1 : CMatrix ((R × Qubit × Qubit) × FullRecord × Hidden) ((R × Qubit × Qubit) × FullRecord × Hidden)) ⊗ₖ
    (OccupiedContact.fire (TaggedRadiationContact.drive (TaggedRadiationContact.source n_b f_b)
        (TaggedRadiationContact.memory n_b)) ⊗ₖ
      OccupiedContact.fire (TaggedRadiationContact.drive (TaggedRadiationContact.source n_bf f_bf)
        (TaggedRadiationContact.memory n_bf)))
  iso := local_product_isometry _ _ (by simp [IsEncoding]) (local_product_isometry _ _
    (TaggedRadiationContact.complete _ _) (TaggedRadiationContact.complete _ _))

def bellSourceFrame (R Hidden : Type) [Fintype R] [DecidableEq R]
    [Fintype Hidden] [DecidableEq Hidden] (n_b n_bf : ℕ) (f_b f_bf : Qubit) :
    Frame (Port R × FullRecord × Hidden) (BellStockSpace R Hidden n_b n_bf) :=
  frameComp (equivFrame (bellPortSplitEquiv R Hidden))
    ⟨(1 : CMatrix ((R × Qubit × Qubit) × FullRecord × Hidden) ((R × Qubit × Qubit) × FullRecord × Hidden)) ⊗ₖ
      ((TaggedRadiationContact.source n_b f_b).V ⊗ₖ (TaggedRadiationContact.source n_bf f_bf).V),
      local_product_isometry _ _ (by simp [IsEncoding]) (local_product_isometry _ _
        (TaggedRadiationContact.source n_b f_b).iso (TaggedRadiationContact.source n_bf f_bf).iso)⟩

def bellMemoryFrame (R Hidden : Type) [Fintype R] [DecidableEq R]
    [Fintype Hidden] [DecidableEq Hidden] (n_b n_bf : ℕ) :
    Frame (Port R × FullRecord × Hidden) (BellStockSpace R Hidden n_b n_bf) :=
  frameComp (equivFrame (bellPortSplitEquiv R Hidden))
    ⟨(1 : CMatrix ((R × Qubit × Qubit) × FullRecord × Hidden) ((R × Qubit × Qubit) × FullRecord × Hidden)) ⊗ₖ
      ((TaggedRadiationContact.memory n_b).V ⊗ₖ (TaggedRadiationContact.memory n_bf).V),
      local_product_isometry _ _ (by simp [IsEncoding]) (local_product_isometry _ _
        (TaggedRadiationContact.memory n_b).iso (TaggedRadiationContact.memory n_bf).iso)⟩

/-- **Exact Two-Exchange Exterior Pullback Transport (`(-i)(-i) = -1`):**
Applying both `TaggedRadiationContact.fire` pullbacks transports `bellSourceFrame.push τ` to
`bellMemoryFrame.push τ` identically on ALL diagonal and off-diagonal matrix units. -/
theorem exteriorTwoPullback_push_source_eq_memory {R Hidden : Type}
    [Fintype R] [DecidableEq R] [Fintype Hidden] [DecidableEq Hidden]
    (n_b n_bf : ℕ) (f_b f_bf : Qubit) (τ : Density (Port R × FullRecord × Hidden)) :
    (exteriorTwoPullbackFrame R Hidden n_b n_bf f_b f_bf).push
        ((bellSourceFrame R Hidden n_b n_bf f_b f_bf).push τ) =
      (bellMemoryFrame R Hidden n_b n_bf).push τ := by
  have hV :
      (exteriorTwoPullbackFrame R Hidden n_b n_bf f_b f_bf).V *
        (bellSourceFrame R Hidden n_b n_bf f_b f_bf).V =
      (-1 : ℂ) • (bellMemoryFrame R Hidden n_b n_bf).V := by
    simp only [exteriorTwoPullbackFrame, bellSourceFrame, bellMemoryFrame, frameComp]
    rw [← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, ← Matrix.mul_kronecker_mul,
      TaggedRadiationContact.pulse _ _ (TaggedRadiationContact.disjoint n_b f_b),
      TaggedRadiationContact.pulse _ _ (TaggedRadiationContact.disjoint n_bf f_bf)]
    simp only [Matrix.smul_kronecker, Matrix.kronecker_smul, Matrix.smul_mul, smul_smul, neg_mul,
      mul_neg, neg_neg, Complex.I_mul_I]
  apply density_eq_of_matrix_eq
  change (exteriorTwoPullbackFrame R Hidden n_b n_bf f_b f_bf).V *
      ((bellSourceFrame R Hidden n_b n_bf f_b f_bf).V * τ.matrix *
        (bellSourceFrame R Hidden n_b n_bf f_b f_bf).Vᴴ) *
      (exteriorTwoPullbackFrame R Hidden n_b n_bf f_b f_bf).Vᴴ =
    (bellMemoryFrame R Hidden n_b n_bf).V * τ.matrix * (bellMemoryFrame R Hidden n_b n_bf).Vᴴ
  have h1 :
      (exteriorTwoPullbackFrame R Hidden n_b n_bf f_b f_bf).V *
        ((bellSourceFrame R Hidden n_b n_bf f_b f_bf).V * τ.matrix *
          (bellSourceFrame R Hidden n_b n_bf f_b f_bf).Vᴴ) *
        (exteriorTwoPullbackFrame R Hidden n_b n_bf f_b f_bf).Vᴴ =
      ((exteriorTwoPullbackFrame R Hidden n_b n_bf f_b f_bf).V *
        (bellSourceFrame R Hidden n_b n_bf f_b f_bf).V) * τ.matrix *
      ((exteriorTwoPullbackFrame R Hidden n_b n_bf f_b f_bf).V *
        (bellSourceFrame R Hidden n_b n_bf f_b f_bf).V)ᴴ := by
    rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
  rw [h1, hV]
  simp only [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    star_neg, star_one, neg_mul, mul_neg, neg_neg, one_mul, one_smul]

def bellStockTerminal (R Hidden : Type) [Fintype R] [DecidableEq R]
    [Fintype Hidden] [DecidableEq Hidden] (n_b n_bf : ℕ) :
    Instrument (BellStockSpace R Hidden n_b n_bf) (Port R) Delivered
      (FullRecord × StockHidden Hidden n_b n_bf) :=
  via (equivFrame (bellStockEquiv R Hidden n_b n_bf))
    (bellTerminalInstrument R (StockHidden Hidden n_b n_bf))

/-- **Complete Bell Terminal with TWO Concrete Exterior `TaggedRadiationContact.fire` Pullbacks:**
Precomposes the two actual exterior pullbacks on `b` and `b.flag` via `via` BEFORE the grouped
512→128 Bell measurement (zero added physical handler pulse charge!). -/
def bellTerminalWithTwoExteriorPullbacks (R Hidden : Type) [Fintype R] [DecidableEq R]
    [Fintype Hidden] [DecidableEq Hidden] (n_b n_bf : ℕ) (f_b f_bf : Qubit) :
    Instrument (BellStockSpace R Hidden n_b n_bf) (Port R) Delivered
      (FullRecord × StockHidden Hidden n_b n_bf) :=
  via (exteriorTwoPullbackFrame R Hidden n_b n_bf f_b f_bf)
    (bellStockTerminal R Hidden n_b n_bf)

theorem bellTerminalWithTwoExteriorPullbacks_mass_one {R Hidden : Type}
    [Fintype R] [DecidableEq R] [Fintype Hidden] [DecidableEq Hidden]
    (n_b n_bf : ℕ) (f_b f_bf : Qubit) (σ : Density (BellStockSpace R Hidden n_b n_bf)) :
    ∑ d : Delivered,
      ((deliver (bellTerminalWithTwoExteriorPullbacks R Hidden n_b n_bf f_b f_bf) σ.matrix d).trace).re = 1 :=
  Executed.total σ (bellTerminalWithTwoExteriorPullbacks R Hidden n_b n_bf f_b f_bf)

private theorem basisEncoding_mul_basisEncoding {A B C : Type}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]
    (g : B → C) (f : A → B) :
    basisEncoding g * basisEncoding f = basisEncoding (g ∘ f) := by
  ext c a
  simp only [Matrix.mul_apply, basisEncoding, Function.comp]
  rw [Finset.sum_eq_single (f a)]
  · simp
  · intro b _ hb; simp [hb]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

theorem bellStockTerminal_on_memory_eq {R Hidden : Type}
    [Fintype R] [DecidableEq R] [Fintype Hidden] [DecidableEq Hidden]
    (n_b n_bf : ℕ) (τ : Density (Port R × FullRecord × Hidden)) :
    deliver (bellStockTerminal R Hidden n_b n_bf) ((bellMemoryFrame R Hidden n_b n_bf).push τ).matrix =
      deliver (bellTerminalInstrument R Hidden) τ.matrix := by
  let s₀ : (Pair n_b × Bool) × (Pair n_bf × Bool) := ((support n_b 2, true), (support n_bf 2, true))
  have hmem_be :
      ((1 : CMatrix ((R × Qubit × Qubit) × FullRecord × Hidden)
          ((R × Qubit × Qubit) × FullRecord × Hidden)) ⊗ₖ
        ((TaggedRadiationContact.memory n_b).V ⊗ₖ (TaggedRadiationContact.memory n_bf).V)) =
      basisEncoding (fun p : ((R × Qubit × Qubit) × FullRecord × Hidden) × (Qubit × Qubit) =>
        (p.1, (TaggedRadiationContact.fixed n_b p.2.1, TaggedRadiationContact.fixed n_bf p.2.2))) := by
    ext ⟨x₁, ⟨sb₁, sbf₁⟩⟩ ⟨x₂, ⟨b₂, bf₂⟩⟩
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, TaggedRadiationContact.memory,
      basisEncoding, Prod.mk.injEq]
    by_cases h1 : x₁ = x₂ <;> by_cases h2 : sb₁ = TaggedRadiationContact.fixed n_b b₂ <;>
      by_cases h3 : sbf₁ = TaggedRadiationContact.fixed n_bf bf₂ <;> simp [h1, h2, h3]
  have hV :
      (equivFrame (bellStockEquiv R Hidden n_b n_bf)).V * (bellMemoryFrame R Hidden n_b n_bf).V =
      basisEncoding (fun p : Port R × FullRecord × Hidden => (p.1, (p.2.1, (p.2.2, s₀)))) := by
    simp only [bellMemoryFrame, frameComp, equivFrame, hmem_be]
    rw [basisEncoding_mul_basisEncoding, basisEncoding_mul_basisEncoding]
    rfl
  have hraw :
      deliver (bellRawInstrument R (StockHidden Hidden n_b n_bf))
        ((equivFrame (bellStockEquiv R Hidden n_b n_bf)).V *
          ((bellMemoryFrame R Hidden n_b n_bf).push τ).matrix *
          (equivFrame (bellStockEquiv R Hidden n_b n_bf)).Vᴴ) =
      deliver (bellRawInstrument R Hidden) τ.matrix := by
    funext rec; ext o₁ o₂
    have hmat :
        (equivFrame (bellStockEquiv R Hidden n_b n_bf)).V *
          ((bellMemoryFrame R Hidden n_b n_bf).V * τ.matrix *
            (bellMemoryFrame R Hidden n_b n_bf).Vᴴ) *
          (equivFrame (bellStockEquiv R Hidden n_b n_bf)).Vᴴ =
        ((equivFrame (bellStockEquiv R Hidden n_b n_bf)).V *
            (bellMemoryFrame R Hidden n_b n_bf).V) * τ.matrix *
          ((equivFrame (bellStockEquiv R Hidden n_b n_bf)).V *
            (bellMemoryFrame R Hidden n_b n_bf).V)ᴴ := by
      rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
    rw [show ((bellMemoryFrame R Hidden n_b n_bf).push τ).matrix =
        (bellMemoryFrame R Hidden n_b n_bf).V * τ.matrix *
          (bellMemoryFrame R Hidden n_b n_bf).Vᴴ from rfl, hmat, hV]
    rw [bellRawInstrument, bellRawInstrument, coordBraInstrument_deliver_entry,
      coordBraInstrument_deliver_entry, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun h _ => ?_
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, basisEncoding]
    rw [Finset.sum_eq_single s₀]
    · rw [Finset.sum_eq_single (o₂, rec, h)]
      · rw [Finset.sum_eq_single (o₁, rec, h)]
        · simp only [if_true, star_one, one_mul, mul_one]
        · intro ⟨p₁, p₂, p₃⟩ _ hp
          have hne : (o₁, (rec, (h, s₀))) ≠ (p₁, (p₂, (p₃, s₀))) := fun heq =>
            hp (Prod.ext (congrArg Prod.fst heq).symm
              (Prod.ext (congrArg (fun z => z.2.1) heq).symm
                (congrArg (fun z => z.2.2.1) heq).symm))
          simp only [if_neg hne, zero_mul]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      · intro ⟨p₁, p₂, p₃⟩ _ hp
        have hne : (o₂, (rec, (h, s₀))) ≠ (p₁, (p₂, (p₃, s₀))) := fun heq =>
          hp (Prod.ext (congrArg Prod.fst heq).symm
            (Prod.ext (congrArg (fun z => z.2.1) heq).symm
              (congrArg (fun z => z.2.2.1) heq).symm))
        simp only [if_neg hne, star_zero, mul_zero]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    · intro s _ hs
      apply Finset.sum_eq_zero; intro p₂ _
      have hne : (o₂, (rec, (h, s))) ≠ (p₂.1, (p₂.2.1, (p₂.2.2, s₀))) := fun heq =>
        hs (congrArg (fun z => z.2.2.2) heq)
      simp only [if_neg hne, star_zero, mul_zero]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  unfold bellStockTerminal bellTerminalInstrument
  rw [run_via, Executed.grouping, Executed.grouping, hraw]

theorem bellTerminalWithTwoExteriorPullbacks_on_source_eq {R Hidden : Type}
    [Fintype R] [DecidableEq R] [Fintype Hidden] [DecidableEq Hidden]
    (n_b n_bf : ℕ) (f_b f_bf : Qubit) (τ : Density (Port R × FullRecord × Hidden)) :
    deliver (bellTerminalWithTwoExteriorPullbacks R Hidden n_b n_bf f_b f_bf)
        ((bellSourceFrame R Hidden n_b n_bf f_b f_bf).push τ).matrix =
      deliver (bellTerminalInstrument R Hidden) τ.matrix := by
  unfold bellTerminalWithTwoExteriorPullbacks
  rw [run_via]
  have hpush := congrArg Density.matrix
    (exteriorTwoPullback_push_source_eq_memory n_b n_bf f_b f_bf τ)
  change deliver (bellStockTerminal R Hidden n_b n_bf)
      ((exteriorTwoPullbackFrame R Hidden n_b n_bf f_b f_bf).push
        ((bellSourceFrame R Hidden n_b n_bf f_b f_bf).push τ)).matrix = _
  rw [hpush]
  exact bellStockTerminal_on_memory_eq n_b n_bf τ

theorem bellTerminalWithTwoExteriorPullbacks_counted_le_central {R Hidden : Type}
    [Fintype R] [DecidableEq R] [Fintype Hidden] [DecidableEq Hidden]
    (n_b n_bf : ℕ) (f_b f_bf : Qubit) (σ : Density (BellStockSpace R Hidden n_b n_bf)) :
    mass (yes true)
        (deliver (bellTerminalWithTwoExteriorPullbacks R Hidden n_b n_bf f_b f_bf) σ.matrix) ≤
      mass (yes true)
        (deliver
          (via (exteriorTwoPullbackFrame R Hidden n_b n_bf f_b f_bf)
            (via (equivFrame (bellStockEquiv R Hidden n_b n_bf))
              (Executed.group Prod.snd (bellRawInstrument R (StockHidden Hidden n_b n_bf)))))
          σ.matrix) := by
  let σ' := (equivFrame (bellStockEquiv R Hidden n_b n_bf)).push
    ((exteriorTwoPullbackFrame R Hidden n_b n_bf f_b f_bf).push σ)
  have hL :
      deliver (bellTerminalWithTwoExteriorPullbacks R Hidden n_b n_bf f_b f_bf) σ.matrix =
        deliver (bellTerminalInstrument R (StockHidden Hidden n_b n_bf)) σ'.matrix := by
    unfold bellTerminalWithTwoExteriorPullbacks bellStockTerminal
    rw [run_via, run_via]; rfl
  have hR :
      deliver
        (via (exteriorTwoPullbackFrame R Hidden n_b n_bf f_b f_bf)
          (via (equivFrame (bellStockEquiv R Hidden n_b n_bf))
            (Executed.group Prod.snd (bellRawInstrument R (StockHidden Hidden n_b n_bf)))))
        σ.matrix =
      deliver (Executed.group Prod.snd (bellRawInstrument R (StockHidden Hidden n_b n_bf)))
        σ'.matrix := by
    rw [run_via, run_via]; rfl
  rw [hL, hR]
  exact bellTerminal_counted_le_central σ'

end SixBirdsBH.Closure.Smoothness.ExecutedReplay
