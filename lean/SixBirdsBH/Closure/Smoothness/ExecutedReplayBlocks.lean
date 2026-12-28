import SixBirdsBH.Closure.Smoothness.ExecutedReplaySemantics
import SixBirdsBH.Closure.Smoothness.OccupiedNativeInlet

/-!
# Executed Replay Macro Blocks & Discriminating Checkpoints (A3.4 Module 2)

Constructs every finite macro block of the 4D executed schedule as a continuation-preserving
`Block` / `ReplayChain` through an arbitrary unchanged continuation `M`:
1. `selectorBlock` (`labs → free₀ → free₁ → spin → choose`, charge `4` + normal price `r`,
   simultaneous controlled block-diagonal factorization, full-space `ofGate` spin, zero inverse).
2. `receiveBlock` (`receive → free`, charge `2` + normal price `r`, simultaneous factorization, `q = 1000`).
3. `thermalBlankBlock` (`flip p.b = p.b / 4`, `faithful_bit`), `twirlSealBlock` (`fairBitKraus` → 33-row CZ →
   `sealBlock` via `SourceFlagBlocks.forget_history` & `refine_twice`), and `history_inert_trace`.
4. `routedLocal_eq_kron` / `routedLocalBlock` (`7`), `twoWireShift_conj_centralCZ` /
   `fullCZ_nine_pairs_eq_kron` / `fullCZBlock` (`33`), `fullCXBlock` (`47`), `transferBlock` (`141`),
   `centralCZ_issued`, `acousticResetBlock`, and `detachHandoffBlock` (`2`, phase `-1`).
-/

noncomputable section
open scoped Matrix Kronecker Matrix.Norms.L2Operator BigOperators Real
namespace SixBirdsBH.Closure.Smoothness.ExecutedReplay

open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Instruments
open SixBirdsBH.Closure.Smoothness CompleteSuffix CalibratedCommands JointWordErrors
  NormalRecordPrices ReadoutReplacements CalibratedPulses CompletedFlaggedBell
  GroupedBellRecords WholeRadiationChart Executed LaboratoryFrame LaboratoryExchange
  OccupiedNativeInlet

set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1700000

private theorem density_encode_congr {I : Type} [Fintype I] [DecidableEq I] (ρ : Density I)
    {U V : CMatrix I I} (hU : IsEncoding U) (hV : IsEncoding V) (h : U = V) :
    ρ.encode U hU = ρ.encode V hV := by
  subst h; rfl

/-! ### Section 1: 3-Orbital Carrier & Common Control Helpers -/

/-- Three physical orbital slots (`0` = central active arm, `1` = `-1` arm, `2` = `+1` arm). -/
abbrev Orbital := Fin 3
def centralOrbital : Finset Orbital := {0}

def siteSwap (arm : Bool) : Orbital → Orbital
  | ⟨0, _⟩ => if arm then 2 else 1
  | ⟨1, _⟩ => if arm then 1 else 0
  | ⟨2, _⟩ => if arm then 0 else 2

theorem siteSwap_invol (arm : Bool) (o : Orbital) : siteSwap arm (siteSwap arm o) = o := by
  cases arm <;> fin_cases o <;> rfl

def siteSwapEquiv (arm : Bool) : Orbital ≃ Orbital :=
  ⟨siteSwap arm, siteSwap arm, siteSwap_invol arm, siteSwap_invol arm⟩

def siteSwapMat (arm : Bool) : CMatrix Orbital Orbital := (equivFrame (siteSwapEquiv arm)).V

theorem siteSwapMat_sq (arm : Bool) : siteSwapMat arm * siteSwapMat arm = 1 := by
  ext i j
  simp only [Matrix.mul_apply, siteSwapMat, equivFrame, basisEncoding, Matrix.one_apply]
  rw [Finset.sum_eq_single (siteSwap arm j)]
  · simp [siteSwapEquiv, siteSwap_invol]
  · intro k _ hk; simp [siteSwapEquiv, hk]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

theorem siteSwapMat_hermitian (arm : Bool) : (siteSwapMat arm).IsHermitian := by
  rw [Matrix.IsHermitian]; ext i j
  simp only [Matrix.conjTranspose_apply, siteSwapMat, equivFrame, basisEncoding, siteSwapEquiv, Equiv.coe_fn_mk]
  cases arm <;> fin_cases i <;> fin_cases j <;> simp [siteSwap]

/-- Exact generator `1 - siteSwapMat arm` fires to `siteSwapMat arm` at area `-π/2`. -/
theorem siteSwapMat_from_spin (arm : Bool) :
    SpectralContact.run (1 - siteSwapMat arm) 0 (-π / 2) = siteSwapMat arm := by
  rw [PhysicalProcessor.nominal, PhysicalProcessor.involutive (siteSwapMat_sq arm)]

theorem one_sub_hermitian {J : Type} [Fintype J] [DecidableEq J] {A : CMatrix J J}
    (hA : A.IsHermitian) : (1 - A).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hA.eq]

/-- Helper: `blockDiagonal` lifts an `IsEncoding` family on each block. -/
theorem blockDiagonal_isEncoding {α β : Type} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (f : α → CMatrix β β) (hf : ∀ a, IsEncoding (f a)) :
    IsEncoding (Matrix.blockDiagonal f) := by
  change (Matrix.blockDiagonal f)ᴴ * Matrix.blockDiagonal f = 1
  have hct : (Matrix.blockDiagonal f)ᴴ = Matrix.blockDiagonal (fun a => (f a)ᴴ) := by
    ext ⟨b₁, a₁⟩ ⟨b₂, a₂⟩
    by_cases ha : a₁ = a₂
    · subst ha; simp [Matrix.conjTranspose_apply, Matrix.blockDiagonal_apply]
    · simp [Matrix.conjTranspose_apply, Matrix.blockDiagonal_apply, ha, Ne.symm ha]
  rw [hct, ← Matrix.blockDiagonal_mul]
  have h1 : (fun a => (f a)ᴴ * f a) = fun _ => (1 : CMatrix β β) := funext fun a => hf a
  rw [h1]; exact Matrix.blockDiagonal_one

theorem blockDiagonal_unitary {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (f : α → CMatrix β β) (hf : ∀ a, f a ∈ Matrix.unitaryGroup β ℂ) :
    Matrix.blockDiagonal f ∈ Matrix.unitaryGroup (β × α) ℂ :=
  Matrix.mem_unitaryGroup_iff'.mpr (blockDiagonal_isEncoding f (fun a => Matrix.mem_unitaryGroup_iff'.mp (hf a)))

def orbitalCentralEquiv (I : Type) : (I × Orbital) ≃ (Orbital × I) := Equiv.prodComm I Orbital

theorem orbitalCentral_mul_block {I : Type} [Fintype I] [DecidableEq I] (U₁ U₂ : CMatrix I I) :
    (Matrix.blockDiagonal fun o : Orbital => if o ∈ centralOrbital then U₂ else 1) *
    (Matrix.blockDiagonal fun o : Orbital => if o ∈ centralOrbital then U₁ else 1) =
    (Matrix.blockDiagonal fun o : Orbital => if o ∈ centralOrbital then U₂ * U₁ else 1) := by
  rw [← Matrix.blockDiagonal_mul]; congr 1; funext o; by_cases ho : o ∈ centralOrbital <;> simp [ho]

/-- **Controlled block-diagonal passive decomposition:**
Whenever `v : (Active × Tag) → ℤ` vanishes on `active : Finset Tag`, the passive evolution
`SpectralContact.run (energyRow v) 0 t` acts as `1` on `active` and as the diagonal phase
evolution `exp(i t v(a, s))` on inactive sectors `s ∉ active`. -/
theorem energyRow_run_blockDiagonal {Active Tag : Type} [Fintype Active] [DecidableEq Active]
    [Fintype Tag] [DecidableEq Tag] (active : Finset Tag)
    (v : (Active × Tag) → ℤ) (hv : ∀ x, x.2 ∈ active → v x = 0) (t : ℝ) :
    SpectralContact.run (energyRow v) 0 t =
      Matrix.blockDiagonal fun s : Tag =>
        if s ∈ active then 1 else
          Matrix.diagonal fun a : Active => Complex.exp ((t : ℂ) * Complex.I * (v (a, s) : ℂ)) := by
  letI : NormedAlgebra ℚ (CMatrix (Active × Tag) (Active × Tag)) :=
    NormedAlgebra.restrictScalars ℚ ℂ _
  rw [SpectralContact.run, Complex.ofReal_zero, zero_smul, zero_add, energyRow,
    ← Matrix.diagonal_smul, Matrix.exp_diagonal]
  ext ⟨a₁, s₁⟩ ⟨a₂, s₂⟩
  by_cases hs : s₁ = s₂
  · subst hs
    by_cases ha : s₁ ∈ active
    · by_cases hq : a₁ = a₂
      · subst hq; simp [ha, Pi.coe_exp, hv (a₁, s₁) ha]
      · simp [ha, hq]
    · by_cases hq : a₁ = a₂
      · subst hq; simp [ha, Pi.coe_exp, ← Complex.exp_eq_exp_ℂ]
      · simp [ha, hq]
  · have hne : (a₁, s₁) ≠ (a₂, s₂) := fun h => hs (congrArg Prod.snd h)
    simp [Matrix.blockDiagonal_apply, hs, hne]

/-! ### Section 2: First Discriminating Checkpoint — Selector Block (`labs → free₀ → free₁ → spin → choose`) -/

/-- Live carrier for the selector block: `(active occupation × spin) × orbital`,
matching `Issued.control` directly (`I × Orbital`). -/
abbrev SelectorCarrier (l : Lab) := (Qubit × Fin (l.N + 1)) × Orbital

/-- Simultaneous controlled block-diagonal laboratory + inactive passive step `j ∈ {0, 1}`
at actual duration `s`: acts as `LaboratoryFrame.lab ... j ... s` on `centralOrbital = {0}`
and as the passive energy-row phase `exp(i · signed l.χ s · v(a, o))` on inactive orbitals `{1, 2}`. -/
def selectorStepSimultaneous (p : Accuracy) (l : Lab) (v : SelectorCarrier l → ℤ)
    (j : ℕ) (s : ℝ) : CMatrix (SelectorCarrier l) (SelectorCarrier l) :=
  Matrix.blockDiagonal fun o : Orbital =>
    if o ∈ centralOrbital then
      Matrix.blockDiagonal fun n : Fin (l.N + 1) =>
        LaboratoryFrame.lab l.C l.D n j l.χ s p.b
    else
      Matrix.diagonal fun a : Qubit × Fin (l.N + 1) =>
        Complex.exp ((signed l.χ s : ℂ) * Complex.I * (v (a, o) : ℂ))

/-- Active laboratory product `L₁(s₁) * L₀(s₀)` on the central orbital (`o = 0`), identity on inactive orbitals. -/
def selectorLabPair (p : Accuracy) (l : Lab) (s₀ s₁ : ℝ) : CMatrix (SelectorCarrier l) (SelectorCarrier l) :=
  Matrix.blockDiagonal fun o : Orbital =>
    if o ∈ centralOrbital then
      Matrix.blockDiagonal fun n : Fin (l.N + 1) =>
        LaboratoryFrame.lab l.C l.D n 1 l.χ s₁ p.b * LaboratoryFrame.lab l.C l.D n 0 l.χ s₀ p.b
    else 1

/-- **Controlled block-diagonal simultaneous factorization for the selector (`expand`):**
When `v₀, v₁` vanish on `centralOrbital = {0}`, the product of the two simultaneous physical
block-diagonal evolutions `(F₁_inact ⊕ L₁(s₁)) * (F₀_inact ⊕ L₀(s₀))` factorizes EXACTLY into
`F₀(s₀) * (F₁(s₁) * selectorLabPair p l s₀ s₁)`. -/
theorem selector_simultaneous_factorization (p : Accuracy) (l : Lab)
    (v₀ v₁ : SelectorCarrier l → ℤ)
    (hv₀ : ∀ x, x.2 ∈ centralOrbital → v₀ x = 0)
    (hv₁ : ∀ x, x.2 ∈ centralOrbital → v₁ x = 0) (s₀ s₁ : ℝ) :
    selectorStepSimultaneous p l v₁ 1 s₁ * selectorStepSimultaneous p l v₀ 0 s₀ =
      SpectralContact.run (energyRow v₀) 0 (signed l.χ s₀) *
        (SpectralContact.run (energyRow v₁) 0 (signed l.χ s₁) *
          selectorLabPair p l s₀ s₁) := by
  rw [energyRow_run_blockDiagonal centralOrbital v₀ hv₀,
    energyRow_run_blockDiagonal centralOrbital v₁ hv₁]
  unfold selectorStepSimultaneous selectorLabPair
  simp only [← Matrix.blockDiagonal_mul]
  congr 1
  funext o
  by_cases ho : o ∈ centralOrbital
  · simp only [ho, if_true, Matrix.one_mul, ← Matrix.blockDiagonal_mul]
  · simp only [ho, if_false, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
    congr 1
    funext a
    ring

/-- Central spin flip `X` across all occupations `Fin (l.N + 1)` on the central orbital (`o = 0`),
identity on inactive orbitals. -/
def selectorCentralX (l : Lab) : CMatrix (SelectorCarrier l) (SelectorCarrier l) :=
  Matrix.blockDiagonal fun o : Orbital =>
    if o ∈ centralOrbital then
      Matrix.blockDiagonal fun _ : Fin (l.N + 1) => PeriodMatchedSelector.X
    else 1

/-- Full composite selector `X * (L₁(s₁) * L₀(s₀))` on the central orbital, identity on inactive orbitals. -/
def selectorComposite (p : Accuracy) (l : Lab) (s₀ s₁ : ℝ) : CMatrix (SelectorCarrier l) (SelectorCarrier l) :=
  Matrix.blockDiagonal fun o : Orbital =>
    if o ∈ centralOrbital then CalibratedCommands.selectors p l s₀ s₁ else 1

/-- Ideal selector `idealSelectors l` on the central orbital, identity on inactive orbitals. -/
def selectorIdeal (l : Lab) : CMatrix (SelectorCarrier l) (SelectorCarrier l) :=
  Matrix.blockDiagonal fun o : Orbital =>
    if o ∈ centralOrbital then CalibratedCommands.idealSelectors l else 1

/-- **Key algebraic associativity identity (`associate`):**
`selectorCentralX l * selectorLabPair p l s₀ s₁ = selectorComposite p l s₀ s₁`
with ZERO matrix inverse and ZERO extra charge. -/
theorem selectorCentralX_mul_labPair (p : Accuracy) (l : Lab) (s₀ s₁ : ℝ) :
    selectorCentralX l * selectorLabPair p l s₀ s₁ = selectorComposite p l s₀ s₁ := by
  unfold selectorCentralX selectorLabPair selectorComposite CalibratedCommands.selectors
  rw [orbitalCentral_mul_block]
  congr 1
  funext o
  by_cases ho : o ∈ centralOrbital
  · simp only [ho, if_true]
    rw [← Matrix.blockDiagonal_mul]
  · simp [ho]

/-- Unitarity of `selectorLabPair p l s₀ s₁` for ALL actual times `s₀, s₁`. -/
theorem selectorLabPair_unitary (p : Accuracy) (l : Lab) (s₀ s₁ : ℝ) :
    selectorLabPair p l s₀ s₁ ∈ Matrix.unitaryGroup (SelectorCarrier l) ℂ := by
  apply blockDiagonal_unitary
  intro o
  by_cases ho : o ∈ centralOrbital
  · simp only [ho, if_true]
    apply blockDiagonal_unitary
    intro n
    have hlab : ∀ (j : ℕ) (t : ℝ),
        LaboratoryFrame.lab l.C l.D n j l.χ t p.b ∈ Matrix.unitaryGroup Qubit ℂ := fun j t => by
      unfold LaboratoryFrame.lab
      exact Submonoid.mul_mem _ (LaboratoryFrame.frame_unit _ _)
        (SpectralContact.unitary (PeriodMatchedSelector.hermitian _ _) _ _)
    exact Submonoid.mul_mem _ (hlab 1 s₁) (hlab 0 s₀)
  · simp only [ho, if_false]
    exact one_mem _

/-- Unitarity of the simultaneous two-step selector evolution when `v₀, v₁` vanish on `centralOrbital`. -/
theorem selectorStepSimultaneous_mul_unitary (p : Accuracy) (l : Lab)
    (v₀ v₁ : SelectorCarrier l → ℤ)
    (hv₀ : ∀ x, x.2 ∈ centralOrbital → v₀ x = 0)
    (hv₁ : ∀ x, x.2 ∈ centralOrbital → v₁ x = 0) (s₀ s₁ : ℝ) :
    selectorStepSimultaneous p l v₁ 1 s₁ * selectorStepSimultaneous p l v₀ 0 s₀ ∈
      Matrix.unitaryGroup (SelectorCarrier l) ℂ := by
  rw [selector_simultaneous_factorization p l v₀ v₁ hv₀ hv₁ s₀ s₁]
  exact Submonoid.mul_mem _ (SpectralContact.unitary (realRow v₀) 0 _)
    (Submonoid.mul_mem _ (SpectralContact.unitary (realRow v₁) 0 _)
      (selectorLabPair_unitary p l s₀ s₁))

/-- Exact `Issued` witness for the central spin `X` across all occupations on the central orbital,
derived directly from `Issued.spin` + `PhysicalProcessor.gates` + `Issued.control`. -/
theorem issued_selectorCentralX (p : Accuracy) (l : Lab) {u : ℝ}
    (hu : |u - (-π / 2)| ≤ radius p (1 - PeriodMatchedSelector.X)
      (one_sub_hermitian PhysicalProcessor.hermitians.2.1) (-π / 2)) :
    Issued p
      (Matrix.blockDiagonal fun o : Orbital =>
        if o ∈ centralOrbital then
          Matrix.blockDiagonal fun _ : Fin (l.N + 1) =>
            SpectralContact.run (1 - PeriodMatchedSelector.X) 0 u
        else 1)
      (selectorCentralX l) := by
  have hx : Issued p (SpectralContact.run (1 - PeriodMatchedSelector.X) 0 u)
      PeriodMatchedSelector.X := by
    have h0 := Issued.spin (p := p) (1 - PeriodMatchedSelector.X)
      (one_sub_hermitian PhysicalProcessor.hermitians.2.1) (-π / 2) u hu
    rwa [PhysicalProcessor.nominal, PhysicalProcessor.gates.2.1] at h0
  have h1 : Issued p
      (Matrix.blockDiagonal fun _ : Fin (l.N + 1) =>
        SpectralContact.run (1 - PeriodMatchedSelector.X) 0 u)
      (Matrix.blockDiagonal fun _ : Fin (l.N + 1) => PeriodMatchedSelector.X) := by
    simpa using Issued.control (Finset.univ : Finset (Fin (l.N + 1))) hx
  exact Issued.control centralOrbital h1

/-- Common positive timing guard simultaneously covering `selectWidth p l` AND both passive
energy rows `v₀, v₁` at the SAME nominal time `selectTime p l = duration l.χ (periods p.b)`. -/
theorem selectorGuards_exist (p : Accuracy) (l : Lab)
    (v₀ v₁ : SelectorCarrier l → ℤ) :
    ∃ η : ℝ, 0 < η ∧ η ≤ selectWidth p l ∧
      ∀ s₀ s₁ : ℝ, |s₀ - selectTime p l| ≤ η → |s₁ - selectTime p l| ≤ η →
        Issued p (SpectralContact.run (energyRow v₀) 0 (signed l.χ s₀)) 1 ∧
        Issued p (SpectralContact.run (energyRow v₁) 0 (signed l.χ s₁)) 1 ∧
        Issued p (selectorComposite p l s₀ s₁) (selectorIdeal l) := by
  have hq : 4 ∣ periods p.b := (period_budget p.pos).2.1
  obtain ⟨η₀, hη₀, hp₀⟩ := Executed.passive p l.strength v₀ hq
  obtain ⟨η₁, hη₁, hp₁⟩ := Executed.passive p l.strength v₁ hq
  have hsw : 0 < selectWidth p l := (CalibratedCommands.guards p l).1
  obtain ⟨η, hη, hle_sw, hle_both⟩ :=
    Executed.tighter (fun i : Fin 2 => if i = 0 then η₀ else η₁)
      (fun i => by fin_cases i <;> assumption) (selectWidth p l) hsw
  refine ⟨η, hη, hle_sw, fun s₀ s₁ hs₀ hs₁ => ?_⟩
  have h0 : |s₀ - duration l.χ (periods p.b)| ≤ η₀ :=
    hs₀.trans (by simpa using hle_both 0)
  have h1 : |s₁ - duration l.χ (periods p.b)| ≤ η₁ :=
    hs₁.trans (by simpa using hle_both 1)
  refine ⟨hp₀ s₀ h0, hp₁ s₁ h1, ?_⟩
  exact Issued.control centralOrbital
    (Issued.choose l s₀ s₁ (hs₀.trans hle_sw) (hs₁.trans hle_sw))

/-- First discriminating checkpoint (`labs → free₀ → free₁ → spin → choose`): starts from the
unfactored simultaneous controlled block-diagonal evolution (with `v₀, v₁` zero on `centralOrbital`)
and an arbitrary full-space physical spin unitary `E_X`, producing charge **`4`** + normal price `r`. -/
def selectorBlock {p : Accuracy} {l : Lab} {R G J L : Type}
    [Fintype R] [DecidableEq R] [Fintype G] [DecidableEq G]
    [Fintype J] [DecidableEq J] [Fintype L]
    (ρ : Density (R × SelectorCarrier l)) (D : Frame (R × SelectorCarrier l) J)
    (σ : Density G) (E : KrausFamily G J L)
    (v₀ v₁ : SelectorCarrier l → ℤ)
    (hv₀ : ∀ x, x.2 ∈ centralOrbital → v₀ x = 0)
    (hv₁ : ∀ x, x.2 ∈ centralOrbital → v₁ x = 0)
    (s₀ s₁ u_X : ℝ)
    (d₀ : Issued p (SpectralContact.run (energyRow v₀) 0 (signed l.χ s₀)) 1)
    (d₁ : Issued p (SpectralContact.run (energyRow v₁) 0 (signed l.χ s₁)) 1)
    (hu_X : |u_X - (-π / 2)| ≤ radius p (1 - PeriodMatchedSelector.X)
      (one_sub_hermitian PhysicalProcessor.hermitians.2.1) (-π / 2))
    (E_X : Frame J J)
    (hE_X : E_X.V * D.V = D.V * ((1 : CMatrix R R) ⊗ₖ
      (Matrix.blockDiagonal fun o : Orbital =>
        if o ∈ centralOrbital then
          Matrix.blockDiagonal fun _ : Fin (l.N + 1) =>
            SpectralContact.run (1 - PeriodMatchedSelector.X) 0 u_X
        else 1)))
    (hs₀ : |s₀ - selectTime p l| ≤ selectWidth p l)
    (hs₁ : |s₁ - selectTime p l| ≤ selectWidth p l)
    {r : ℝ}
    (hfield : normal (E.apply σ)
      (D.push (ρ.encode ((1 : CMatrix R R) ⊗ₖ
        (selectorStepSimultaneous p l v₁ 1 s₁ * selectorStepSimultaneous p l v₀ 0 s₀))
        (local_product_isometry _ _ (by simp [IsEncoding])
          (Matrix.mem_unitaryGroup_iff'.mp
            (selectorStepSimultaneous_mul_unitary p l v₀ v₁ hv₀ hv₁ s₀ s₁))))) r) :
    Block p σ
      (D.push (changed (Issued.control centralOrbital (Issued.choose l s₀ s₁ hs₀ hs₁)) ρ))
      4 r := by
  let F₀ := SpectralContact.run (energyRow v₀) 0 (signed l.χ s₀)
  let F₁ := SpectralContact.run (energyRow v₁) 0 (signed l.χ s₁)
  let A := selectorLabPair p l s₀ s₁
  let dX := issued_selectorCentralX p l hu_X
  let dCh := Issued.control centralOrbital (Issued.choose l s₀ s₁ hs₀ hs₁)
  have hA_enc : IsEncoding ((1 : CMatrix R R) ⊗ₖ A) :=
    local_product_isometry _ _ (by simp [IsEncoding])
      (Matrix.mem_unitaryGroup_iff'.mp (selectorLabPair_unitary p l s₀ s₁))
  have hF₁_enc : IsEncoding ((1 : CMatrix R R) ⊗ₖ F₁) := issued_actual_isEncoding d₁
  have hF₀_enc : IsEncoding ((1 : CMatrix R R) ⊗ₖ F₀) := issued_actual_isEncoding d₀
  have hF₁A_enc : IsEncoding ((1 : CMatrix R R) ⊗ₖ (F₁ * A)) :=
    local_product_isometry _ _ (by simp [IsEncoding])
      (Matrix.mem_unitaryGroup_iff'.mp
        (Submonoid.mul_mem _ (CalibratedCommands.bound p d₁).actual
          (selectorLabPair_unitary p l s₀ s₁)))
  have hF₀F₁A_enc : IsEncoding ((1 : CMatrix R R) ⊗ₖ (F₀ * (F₁ * A))) :=
    local_product_isometry _ _ (by simp [IsEncoding])
      (Matrix.mem_unitaryGroup_iff'.mp
        (Submonoid.mul_mem _ (CalibratedCommands.bound p d₀).actual
          (Submonoid.mul_mem _ (CalibratedCommands.bound p d₁).actual
            (selectorLabPair_unitary p l s₀ s₁))))
  have hfact_eq :
      D.push (ρ.encode ((1 : CMatrix R R) ⊗ₖ
        (selectorStepSimultaneous p l v₁ 1 s₁ * selectorStepSimultaneous p l v₀ 0 s₀))
        (local_product_isometry _ _ (by simp [IsEncoding])
          (Matrix.mem_unitaryGroup_iff'.mp
            (selectorStepSimultaneous_mul_unitary p l v₀ v₁ hv₀ hv₁ s₀ s₁)))) =
      D.push (ρ.encode ((1 : CMatrix R R) ⊗ₖ (F₀ * (F₁ * A))) hF₀F₁A_enc) :=
    congrArg D.push (density_encode_congr ρ _ _ (by rw [selector_simultaneous_factorization p l v₀ v₁ hv₀ hv₁ s₀ s₁]))
  let b_field := (Block.ofField p σ E hfield).castClean rfl hfact_eq
  let ρA : Density (R × SelectorCarrier l) := ρ.encode ((1 : CMatrix R R) ⊗ₖ A) hA_enc
  let ρF₁A : Density (R × SelectorCarrier l) := ρ.encode ((1 : CMatrix R R) ⊗ₖ (F₁ * A)) hF₁A_enc
  let b_exp1 := (ReplayChain.stepExpand (p := p) ρ D hF₁A_enc hF₀_enc hF₀F₁A_enc).toBlock
  let b_free0 := (Block.ofVary ρF₁A D d₀).castClean rfl (congrArg D.push (changed_one d₀ ρF₁A))
  let b_exp2 := (ReplayChain.stepExpand (p := p) ρ D hA_enc hF₁_enc hF₁A_enc).toBlock
  let b_free1 := (Block.ofVary ρA D d₁).castClean rfl (congrArg D.push (changed_one d₁ ρA))
  let b_spin := Block.ofGate ρA D D E_X dX hE_X
  have hX_enc : IsEncoding ((1 : CMatrix R R) ⊗ₖ selectorCentralX l) := issued_ideal_isEncoding dX
  have hXA_enc : IsEncoding ((1 : CMatrix R R) ⊗ₖ (selectorCentralX l * A)) := by
    rw [selectorCentralX_mul_labPair]; exact issued_actual_isEncoding dCh
  have h_assoc_eq : D.push (ρ.encode ((1 : CMatrix R R) ⊗ₖ (selectorCentralX l * A)) hXA_enc) =
      D.push (labState dCh ρ) :=
    congrArg D.push (density_encode_congr ρ _ _ (by rw [selectorCentralX_mul_labPair]; rfl))
  let b_assoc := (ReplayChain.stepAssociate (p := p) ρ D hA_enc hX_enc hXA_enc).toBlock.castClean
    rfl h_assoc_eq
  let b_choose := Block.ofVary ρ D dCh
  exact (((((((b_field.comp b_exp1).comp b_free0).comp b_exp2).comp b_free1).comp b_spin).comp
    b_assoc).comp b_choose).castCost (by omega) (by ring)

/-! ### Section 3: Second Discriminating Checkpoint — Receive Block (`receive → free`) -/

/-- Live carrier for the receive block (`Qubit × Sector`). -/
abbrev ReceiveCarrier (Sector : Type) := Qubit × Sector

def receiveActive (l : Lab) {Sector : Type} [Fintype Sector] [DecidableEq Sector]
    (active : Finset Sector) (w : ℝ) : CMatrix (ReceiveCarrier Sector) (ReceiveCarrier Sector) :=
  Matrix.blockDiagonal fun s : Sector => if s ∈ active then CalibratedCommands.exchange l w else 1

def receiveStepSimultaneous (l : Lab) {Sector : Type} [Fintype Sector] [DecidableEq Sector]
    (active : Finset Sector) (v_rec : ReceiveCarrier Sector → ℤ) (w : ℝ) :
    CMatrix (ReceiveCarrier Sector) (ReceiveCarrier Sector) :=
  Matrix.blockDiagonal fun s : Sector =>
    if s ∈ active then CalibratedCommands.exchange l w
    else Matrix.diagonal fun q : Qubit => Complex.exp ((signed l.χ w : ℂ) * Complex.I * (v_rec (q, s) : ℂ))

/-- **Controlled block-diagonal simultaneous factorization for receive (`expand`):**
When `v_rec` vanishes on `active`, `receiveStepSimultaneous l active v_rec w` factorizes EXACTLY
into `SpectralContact.run (energyRow v_rec) 0 (signed l.χ w) * receiveActive l active w`. -/
theorem receive_simultaneous_factorization (l : Lab) {Sector : Type}
    [Fintype Sector] [DecidableEq Sector] (active : Finset Sector)
    (v_rec : ReceiveCarrier Sector → ℤ) (hv_rec : ∀ x, x.2 ∈ active → v_rec x = 0) (w : ℝ) :
    receiveStepSimultaneous l active v_rec w =
      SpectralContact.run (energyRow v_rec) 0 (signed l.χ w) * receiveActive l active w := by
  rw [energyRow_run_blockDiagonal active v_rec hv_rec]
  unfold receiveStepSimultaneous receiveActive
  rw [← Matrix.blockDiagonal_mul]
  congr 1
  funext s
  by_cases hs : s ∈ active <;> simp [hs]

/-- Common positive timing guard simultaneously covering `swapWidth p l` AND the passive
energy row `v_rec` at the SAME nominal time `LaboratoryExchange.length l.χ` (`q = 1000`, `4 ∣ 1000`). -/
theorem receiveGuards_exist (p : Accuracy) (l : Lab) {Sector : Type}
    [Fintype Sector] [DecidableEq Sector] (active : Finset Sector)
    (v_rec : ReceiveCarrier Sector → ℤ) :
    ∃ η : ℝ, 0 < η ∧ η ≤ swapWidth p l ∧
      ∀ w : ℝ, |w - LaboratoryExchange.length l.χ| ≤ η →
        Issued p (SpectralContact.run (energyRow v_rec) 0 (signed l.χ w)) 1 ∧
        Issued p (receiveActive l active w)
          (receiveActive l active (LaboratoryExchange.length l.χ)) := by
  have hq : 4 ∣ (1000 : ℕ) := by decide
  obtain ⟨η_p, hη_p, hp⟩ := Executed.passive p l.strength v_rec hq
  have hsw : 0 < swapWidth p l := (CalibratedCommands.guards p l).2.2.2.1
  have hdur : duration l.χ (1000 : ℕ) = LaboratoryExchange.length l.χ := by
    unfold duration LaboratoryExchange.length
    have hχ : l.χ ≠ 0 := l.strength.ne'
    push_cast
    field_simp [hχ]
    ring
  obtain ⟨η, hη, hle_sw, hle_p⟩ :=
    Executed.tighter (fun _ : Unit => η_p) (fun _ => hη_p) (swapWidth p l) hsw
  refine ⟨η, hη, hle_sw, fun w hw => ?_⟩
  have hw_p : |w - duration l.χ (1000 : ℕ)| ≤ η_p := by
    rw [hdur]; exact hw.trans (hle_p ())
  refine ⟨hp w hw_p, ?_⟩
  exact Issued.control active (Issued.receive l w (hw.trans hle_sw))

/-- Second discriminating checkpoint (`receive → free`): starts from the unfactored simultaneous
controlled block-diagonal evolution (with `hv_rec` zero on `active`), using the same `w` (`q = 1000`),
producing charge **`2`** + normal price `r`. -/
def receiveBlock {p : Accuracy} {l : Lab} {Sector R G J L : Type}
    [Fintype Sector] [DecidableEq Sector] [Fintype R] [DecidableEq R]
    [Fintype G] [DecidableEq G] [Fintype J] [DecidableEq J] [Fintype L]
    (active : Finset Sector)
    (ρ : Density (R × ReceiveCarrier Sector)) (D : Frame (R × ReceiveCarrier Sector) J)
    (σ : Density G) (E : KrausFamily G J L)
    (v_rec : ReceiveCarrier Sector → ℤ)
    (hv_rec : ∀ x, x.2 ∈ active → v_rec x = 0) (w : ℝ)
    (d_free : Issued p (SpectralContact.run (energyRow v_rec) 0 (signed l.χ w)) 1)
    (hw : |w - LaboratoryExchange.length l.χ| ≤ swapWidth p l)
    {r : ℝ}
    (hfield : normal (E.apply σ)
      (D.push (ρ.encode ((1 : CMatrix R R) ⊗ₖ receiveStepSimultaneous l active v_rec w)
        (local_product_isometry _ _ (by simp [IsEncoding])
          (Matrix.mem_unitaryGroup_iff'.mp (by
            rw [receive_simultaneous_factorization l active v_rec hv_rec w]
            exact Submonoid.mul_mem _ (CalibratedCommands.bound p d_free).actual
              (CalibratedCommands.bound p
                (Issued.control active (Issued.receive l w hw))).actual))))) r) :
    Block p σ
      (D.push (changed (Issued.control active (Issued.receive l w hw)) ρ))
      2 r := by
  let F := SpectralContact.run (energyRow v_rec) 0 (signed l.χ w)
  let dRecv := Issued.control active (Issued.receive l w hw)
  let A := receiveActive l active w
  have hA_enc : IsEncoding ((1 : CMatrix R R) ⊗ₖ A) := issued_actual_isEncoding dRecv
  have hF_enc : IsEncoding ((1 : CMatrix R R) ⊗ₖ F) := issued_actual_isEncoding d_free
  have hFA_enc : IsEncoding ((1 : CMatrix R R) ⊗ₖ (F * A)) :=
    local_product_isometry _ _ (by simp [IsEncoding])
      (Matrix.mem_unitaryGroup_iff'.mp
        (Submonoid.mul_mem _ (CalibratedCommands.bound p d_free).actual
          (CalibratedCommands.bound p dRecv).actual))
  have hfact_eq :
      D.push (ρ.encode ((1 : CMatrix R R) ⊗ₖ receiveStepSimultaneous l active v_rec w)
        (local_product_isometry _ _ (by simp [IsEncoding])
          (Matrix.mem_unitaryGroup_iff'.mp (by
            rw [receive_simultaneous_factorization l active v_rec hv_rec w]
            exact Submonoid.mul_mem _ (CalibratedCommands.bound p d_free).actual
              (CalibratedCommands.bound p dRecv).actual)))) =
      D.push (ρ.encode ((1 : CMatrix R R) ⊗ₖ (F * A)) hFA_enc) :=
    congrArg D.push (density_encode_congr ρ _ _ (by rw [receive_simultaneous_factorization l active v_rec hv_rec w]))
  let ρA : Density (R × ReceiveCarrier Sector) := ρ.encode ((1 : CMatrix R R) ⊗ₖ A) hA_enc
  let b_field := (Block.ofField p σ E hfield).castClean rfl hfact_eq
  let b_exp := (ReplayChain.stepExpand (p := p) ρ D hA_enc hF_enc hFA_enc).toBlock
  let b_free := (Block.ofVary ρA D d_free).castClean rfl (congrArg D.push (changed_one d_free ρA))
  let b_recv := Block.ofVary ρ D dRecv
  exact (((b_field.comp b_exp).comp b_free).comp b_recv).castCost (by omega) (by ring)

/-! ### Section 4: Thermal Blank, Twirl & Seal, and Historical Flag Inertness -/

/-- Thermal blank block (`charge = 1`, `normalPrice = 0`, `flip p.b = p.b / 4`). -/
def thermalBlankBlock (p : Accuracy) {I : Type} [Fintype I] [DecidableEq I] (ρ : Density I) :
    Block p ρ (ρ.tensor (basisState (0 : Qubit))) 1 0 :=
  Block.ofBlank p ρ

theorem thermalBlank_flip_eq (p : Accuracy) : CalibratedPulses.flip p.b = p.b / 4 := rfl

theorem thermalBlank_prepared_eq (p : Accuracy) {I : Type} [Fintype I] [DecidableEq I]
    (ρ : Density I) :
    ((prepare I p).apply ρ).matrix = ρ.matrix ⊗ₖ PhysicalProcessor.thermalBit (p.b / 4) := by
  rw [Executed.prepared, ← OccupiedGateInputs.faithful_bit, thermalBlank_flip_eq]

/-- Controlled-Z dephasing matrix between a flag `f : I → Qubit` and the appended fair coin
`u : Qubit`: `blockDiagonal (twist f)`. -/
def twirlCZMat {I : Type} [Fintype I] [DecidableEq I] (f : I → Qubit) :
    CMatrix (I × Qubit) (I × Qubit) :=
  Matrix.blockDiagonal (twist f)

theorem twirlCZMat_isEncoding {I : Type} [Fintype I] [DecidableEq I] (f : I → Qubit) :
    IsEncoding (twirlCZMat f) := by
  apply blockDiagonal_isEncoding
  intro u
  change (twist f u)ᴴ * twist f u = 1
  ext i j
  by_cases h : i = j
  · subst h; generalize hf : f i = b
    fin_cases u <;> fin_cases b <;> simp [twist, hf]
  · simp [twist, h]

/-- **Exact fair-coin + CZ dephasing identity (`SourceFlagBlocks.phase_split` & `forget_history`):**
Appending the fair coin (`fairBitKraus I`), applying the CZ twirl (`twirlCZMat f`), and tracing out
the coin (`marginalRight`) produces `((remember f).apply ρ).marginalRight` identically. -/
theorem twirl_dephase_eq_remember {I : Type} [Fintype I] [DecidableEq I]
    (f : I → Qubit) (ρ : Density I) :
    (((fairBitKraus I).apply ρ).encode (twirlCZMat f) (twirlCZMat_isEncoding f)).marginalRight =
      ((remember f).apply ρ).marginalRight := by
  apply density_eq_of_matrix_eq
  rw [forget_history]
  ext i j
  have hterm (u : Qubit) :
      ((((fairBitKraus I).apply ρ).encode (twirlCZMat f) (twirlCZMat_isEncoding f)).matrix
        (i, u) (j, u)) =
      (1 / 2 : ℂ) * (twist f u * ρ.matrix * (twist f u)ᴴ) i j := by
    have hrhs : (twist f u * ρ.matrix * (twist f u)ᴴ) i j =
        (if u = 1 ∧ f i = 1 then (-1 : ℂ) else 1) * ρ.matrix i j *
          star (if u = 1 ∧ f j = 1 then (-1 : ℂ) else 1) := by
      simp [twist, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul, Matrix.mul_diagonal]
    rw [hrhs]
    simp only [Density.encode, twirlCZMat, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.blockDiagonal_apply]
    rw [Finset.sum_eq_single (j, u)]
    · rw [Finset.sum_eq_single (i, u)]
      · simp only [if_true, fairBitKraus_apply_entry, twist, Matrix.diagonal_apply]
        ring
      · intro ⟨a, w⟩ _ hp
        by_cases hw : w = u
        · subst hw; have ha : i ≠ a := fun h => hp (Prod.ext h.symm rfl)
          simp [twist, ha]
        · simp [Ne.symm hw]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    · intro ⟨b, w⟩ _ hp
      by_cases hw : w = u
      · subst hw; have hb : j ≠ b := fun h => hp (Prod.ext h.symm rfl)
        simp [twist, hb]
      · simp [Ne.symm hw]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  simp only [Density.marginalRight, partialTraceRight, Fin.sum_univ_two,
    Matrix.smul_apply, smul_eq_mul, Matrix.add_apply, hterm 0, hterm 1, ← mul_add]

/-- Seal block after restricting away from the private coin:
first traces out the coin `Qubit` via `partialTraceRightKraus`, then records the dephased
historical flag via `SourceFlagBlocks.remember f` (`charge = 0`, `normalPrice = 0`). -/
def sealBlock (p : Accuracy) {I : Type} [Fintype I] [DecidableEq I]
    (ρ : Density (I × Qubit)) (f : I → Qubit) :
    Block p ρ ((remember f).apply ρ.marginalRight) 0 0 :=
  ((Block.ofMove p ρ (partialTraceRightKraus I Qubit)).castClean rfl
      (partialTraceRightKraus_apply ρ)).comp
    (Block.ofHistory p ρ.marginalRight f) |>.castCost (by omega) (by ring)

/-- **Complete Twirl & Seal Block (`fairBitKraus` → 33-charge CZ tour → `sealBlock`):**
Composes the fair-bit append (`charge = 0`), the 33-charge full CZ twirl tour producing
`twirlCZMat f`, and `sealBlock` (`partialTraceRightKraus` + `remember f`, `charge = 0`),
delivering `((remember f).apply ((remember f).apply ρ).marginalRight)` at exact finite charge **`33`**. -/
def twirlSealBlock (p : Accuracy) {I : Type} [Fintype I] [DecidableEq I]
    (ρ : Density I) (f : I → Qubit)
    (czTour : Block p ((fairBitKraus I).apply ρ)
      (((fairBitKraus I).apply ρ).encode (twirlCZMat f) (twirlCZMat_isEncoding f)) 33 0) :
    Block p ρ ((remember f).apply ((remember f).apply ρ).marginalRight) 33 0 :=
  (((Block.ofMove p ρ (fairBitKraus I)).comp czTour).comp
      (sealBlock p (((fairBitKraus I).apply ρ).encode (twirlCZMat f) (twirlCZMat_isEncoding f)) f)).castClean
    rfl (by rw [twirl_dephase_eq_remember f ρ]) |>.castCost (by omega) (by ring)

/-- **Idempotence of sealing on the already dephased state (`SourceFlagBlocks.refine_twice`):**
Ignoring the recorded historical flag after `twirlSealBlock` leaves the dephased state identically
unchanged on every matrix unit. -/
theorem twirlSeal_idempotent_marginal {I : Type} [Fintype I] [DecidableEq I]
    (f : I → Qubit) (ρ : Density I) :
    ((remember f).apply ((remember f).apply ρ).marginalRight).marginalRight =
      ((remember f).apply ρ).marginalRight :=
  density_eq_of_matrix_eq (refine_twice f ρ)

/-- **Historical flag inertness theorem:**
Any complete Kraus channel `E` acting on registers `J` disjoint from the historical `Qubit`
register (`tensorRightKraus Qubit E`) commutes with the historical flag projection `latch Prod.fst a`,
preserving the exact trace weight of every historical sector through ALL subsequent operations
(including faulty controls or restorations). -/
theorem history_inert_trace {J K L : Type} [Fintype J] [DecidableEq J]
    [Fintype K] [DecidableEq K] [Fintype L]
    (E : KrausFamily J K L) (a : Bool) (X : CMatrix (Qubit × J) (Qubit × J)) :
    (latch (fun p : Qubit × K => p.1 == 1) a *
        krausMap (tensorRightKraus Qubit E).op X).trace =
      (latch (fun p : Qubit × J => p.1 == 1) a * X).trace := by
  have hcomm : ∀ l : L,
      latch (fun p : Qubit × K => p.1 == 1) a * ((1 : CMatrix Qubit Qubit) ⊗ₖ E.op l) =
      ((1 : CMatrix Qubit Qubit) ⊗ₖ E.op l) * latch (fun p : Qubit × J => p.1 == 1) a := fun l => by
    ext ⟨q₁, k₁⟩ ⟨q₂, j₂⟩
    simp only [latch, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.kroneckerMap_apply,
      Matrix.one_apply]
    by_cases hq : q₁ = q₂
    · subst hq; simp
    · simp [hq]
  unfold krausMap tensorRightKraus
  simp only [Matrix.mul_sum, Matrix.trace_sum]
  have hterm : ∀ l : L,
      (latch (fun p : Qubit × K => p.1 == 1) a *
        (((1 : CMatrix Qubit Qubit) ⊗ₖ E.op l) * X *
          ((1 : CMatrix Qubit Qubit) ⊗ₖ E.op l)ᴴ)).trace =
      ((((1 : CMatrix Qubit Qubit) ⊗ₖ E.op l)ᴴ * ((1 : CMatrix Qubit Qubit) ⊗ₖ E.op l)) *
        (latch (fun p : Qubit × J => p.1 == 1) a * X)).trace := fun l => by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hcomm l, Matrix.mul_assoc _ _ X,
      Matrix.trace_mul_cycle]
  simp_rw [hterm]
  rw [← Matrix.trace_sum, ← Finset.sum_mul]
  have hcomp : ∑ l : L,
      ((1 : CMatrix Qubit Qubit) ⊗ₖ E.op l)ᴴ * ((1 : CMatrix Qubit Qubit) ⊗ₖ E.op l) = 1 :=
    (tensorRightKraus Qubit E).complete
  rw [hcomp, Matrix.one_mul]

/-! ### Section 5: Orbital Routing, Full CZ (`33`), Full CX (`47`), and 3-CX Transfer (`141`) -/

/-- Central-orbital action of `U : CMatrix Active Active` on `Active × Orbital`. -/
def centralAction {Active : Type} [Fintype Active] [DecidableEq Active]
    (U : CMatrix Active Active) : CMatrix (Active × Orbital) (Active × Orbital) :=
  Matrix.blockDiagonal fun o : Orbital => if o = 0 then U else 1

/-- Shift matrix `(1_Active ⊗ₖ siteSwapMat arm)` on `Active × Orbital`. -/
def shiftAction {Active : Type} [Fintype Active] [DecidableEq Active]
    (arm : Bool) : CMatrix (Active × Orbital) (Active × Orbital) :=
  (1 : CMatrix Active Active) ⊗ₖ siteSwapMat arm

/-- **Exact orbital-coherence preservation for a 7-row local routed gate:**
The 7-stroke sequence (`x = -1, 0, +1`: `shift_1`, `central U`, `shift_1`, `central U`,
`shift_2`, `central U`, `shift_2`) equals `U ⊗ₖ 1_Orbital` identically across ALL orbital
matrix units (preserving off-diagonal orbital coherences, independent of incoming orbital). -/
theorem routedLocal_eq_kron {Active : Type} [Fintype Active] [DecidableEq Active]
    (U : CMatrix Active Active) :
    shiftAction true * centralAction U * shiftAction true *
      centralAction U *
      (shiftAction false * centralAction U * shiftAction false) =
    U ⊗ₖ (1 : CMatrix Orbital Orbital) := by
  have hconj (arm : Bool) :
      shiftAction arm * centralAction U * shiftAction arm =
      Matrix.blockDiagonal fun o : Orbital => if o = (if arm then 2 else 1) then U else 1 := by
    ext ⟨a₁, o₁⟩ ⟨a₂, o₂⟩
    simp only [Matrix.mul_apply, shiftAction, centralAction, Matrix.kroneckerMap_apply,
      Matrix.one_apply, Matrix.blockDiagonal_apply, siteSwapMat, equivFrame, basisEncoding,
      siteSwapEquiv, Equiv.coe_fn_mk]
    rw [Finset.sum_eq_single (a₂, siteSwap arm o₂)]
    · rw [Finset.sum_eq_single (a₁, siteSwap arm o₁)]
      · cases arm <;> fin_cases o₁ <;> fin_cases o₂ <;> simp [siteSwap]
      · intro ⟨a, o⟩ _ hp
        by_cases ha : a₁ = a
        · subst ha
          have ho : o₁ ≠ siteSwap arm o := fun h => hp (Prod.ext rfl (by
            have := congrArg (siteSwap arm) h; simpa [siteSwap_invol] using this.symm))
          simp [ho]
        · simp [ha]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    · intro ⟨a, o⟩ _ hp
      by_cases ha : a = a₂
      · have ho : o ≠ siteSwap arm o₂ := fun h => hp (Prod.ext ha h)
        simp [ho]
      · simp [ha]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  rw [hconj true, hconj false]
  unfold centralAction
  rw [← Matrix.blockDiagonal_mul, ← Matrix.blockDiagonal_mul]
  ext ⟨a₁, o₁⟩ ⟨a₂, o₂⟩
  fin_cases o₁ <;> fin_cases o₂ <;> simp [Matrix.blockDiagonal_apply, Matrix.kroneckerMap_apply]

/-- Two-wire 9-orbital-pair `CZ` tour identity: conjugating the central two-wire `CZ` by each of the
9 ordered orbital-pair shifts `(x, y) ∈ Orbital × Orbital` and multiplying across all 9 pairs
equals `CZ ⊗ₖ 1_(Orbital × Orbital)`, preserving ALL off-diagonal two-wire orbital coherences. -/
def pairCZBlock (x y : Orbital) :
    CMatrix ((Qubit × Qubit) × (Orbital × Orbital)) ((Qubit × Qubit) × (Orbital × Orbital)) :=
  Matrix.blockDiagonal fun p : Orbital × Orbital =>
    if p = (x, y) then OccupiedGateInputs.CZ else 1

/-- Two-wire orbital shift on `(Qubit × Qubit) × (Orbital × Orbital)`, shifting wire 1 by
`arm₁ : Option Bool` (none = identity, some b = `siteSwapMat b`) and wire 2 by `arm₂`. -/
def optSiteSwapMat : Option Bool → CMatrix Orbital Orbital
  | none => 1
  | some b => siteSwapMat b

def optSiteSwap : Option Bool → Orbital → Orbital
  | none, o => o
  | some b, o => siteSwap b o

theorem optSiteSwap_invol (a : Option Bool) (o : Orbital) :
    optSiteSwap a (optSiteSwap a o) = o := by
  cases a with
  | none => rfl
  | some b => exact siteSwap_invol b o

def twoWireShiftAction (arm₁ arm₂ : Option Bool) :
    CMatrix ((Qubit × Qubit) × (Orbital × Orbital)) ((Qubit × Qubit) × (Orbital × Orbital)) :=
  (1 : CMatrix (Qubit × Qubit) (Qubit × Qubit)) ⊗ₖ (optSiteSwapMat arm₁ ⊗ₖ optSiteSwapMat arm₂)

/-- **Two-wire shift conjugation (`24` shifts + `9` central `CZ`s = `33` pulses):**
Conjugating the central two-wire `CZ` (`pairCZBlock 0 0`) by `twoWireShiftAction arm₁ arm₂`
equals `pairCZBlock (optSiteSwap arm₁ 0) (optSiteSwap arm₂ 0)` identically on all matrix units. -/
theorem twoWireShift_conj_centralCZ (arm₁ arm₂ : Option Bool) :
    twoWireShiftAction arm₁ arm₂ * pairCZBlock 0 0 * twoWireShiftAction arm₁ arm₂ =
      pairCZBlock (optSiteSwap arm₁ 0) (optSiteSwap arm₂ 0) := by
  have hopt : ∀ (a : Option Bool) (o₁ o₂ : Orbital),
      optSiteSwapMat a o₁ o₂ = if o₁ = optSiteSwap a o₂ then 1 else 0 := fun a o₁ o₂ => by
    cases a with
    | none => simp [optSiteSwapMat, optSiteSwap, Matrix.one_apply]
    | some b => simp [optSiteSwapMat, optSiteSwap, siteSwapMat, equivFrame, basisEncoding, siteSwapEquiv]
  have hinj : ∀ (a : Option Bool) (x y : Orbital), optSiteSwap a x = optSiteSwap a y ↔ x = y :=
    fun a x y => ⟨fun h => by have := congrArg (optSiteSwap a) h; simpa [optSiteSwap_invol] using this,
      congrArg _⟩
  ext ⟨q₁, ⟨a₁, b₁⟩⟩ ⟨q₂, ⟨a₂, b₂⟩⟩
  simp only [Matrix.mul_apply, twoWireShiftAction, pairCZBlock, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Matrix.blockDiagonal_apply, hopt]
  rw [Finset.sum_eq_single (q₂, (optSiteSwap arm₁ a₂, optSiteSwap arm₂ b₂))]
  · rw [Finset.sum_eq_single (q₁, (optSiteSwap arm₁ a₁, optSiteSwap arm₂ b₁))]
    · have h1 : optSiteSwap arm₁ a₁ = optSiteSwap arm₁ a₂ ↔ a₁ = a₂ := hinj arm₁ a₁ a₂
      have h2 : optSiteSwap arm₂ b₁ = optSiteSwap arm₂ b₂ ↔ b₁ = b₂ := hinj arm₂ b₁ b₂
      have h3 : optSiteSwap arm₁ a₁ = 0 ↔ a₁ = optSiteSwap arm₁ 0 := by
        rw [← hinj arm₁ a₁ (optSiteSwap arm₁ 0), optSiteSwap_invol]
      have h4 : optSiteSwap arm₂ b₁ = 0 ↔ b₁ = optSiteSwap arm₂ 0 := by
        rw [← hinj arm₂ b₁ (optSiteSwap arm₂ 0), optSiteSwap_invol]
      simp [optSiteSwap_invol, Prod.mk.injEq, h1, h2, h3, h4]
    · intro ⟨q, ⟨x, y⟩⟩ _ hp
      by_cases hq : q₁ = q
      · subst hq
        by_cases ha : a₁ = optSiteSwap arm₁ x
        · have hb : b₁ ≠ optSiteSwap arm₂ y := fun h => hp (Prod.ext rfl (Prod.ext
            (by rw [ha, optSiteSwap_invol]) (by rw [h, optSiteSwap_invol])))
          simp [hb]
        · simp [ha]
      · simp [hq]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  · intro ⟨q, ⟨x, y⟩⟩ _ hp
    by_cases hq : q = q₂
    · by_cases ha : x = optSiteSwap arm₁ a₂
      · have hb : y ≠ optSiteSwap arm₂ b₂ := fun h => hp (Prod.ext hq (Prod.ext ha h))
        simp [hb]
      · simp [ha]
    · simp [hq]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

/-- Disjoint 9-pair `pairCZBlock` matrices commute identically (ideal clean commutation only;
actual perturbed shift/CZ channels do NOT commute in general). -/
theorem pairCZBlock_comm (x₁ y₁ x₂ y₂ : Orbital) :
    pairCZBlock x₁ y₁ * pairCZBlock x₂ y₂ = pairCZBlock x₂ y₂ * pairCZBlock x₁ y₁ := by
  unfold pairCZBlock
  rw [← Matrix.blockDiagonal_mul, ← Matrix.blockDiagonal_mul]
  congr 1
  funext p
  by_cases h1 : p = (x₁, y₁) <;> by_cases h2 : p = (x₂, y₂) <;> simp [h1, h2]

theorem fullCZ_nine_pairs_eq_kron :
    (pairCZBlock 0 0 * pairCZBlock 0 1 * pairCZBlock 0 2) *
    (pairCZBlock 1 0 * pairCZBlock 1 1 * pairCZBlock 1 2) *
    (pairCZBlock 2 0 * pairCZBlock 2 1 * pairCZBlock 2 2) =
    OccupiedGateInputs.CZ ⊗ₖ (1 : CMatrix (Orbital × Orbital) (Orbital × Orbital)) := by
  unfold pairCZBlock; simp only [← Matrix.blockDiagonal_mul]
  ext ⟨q₁, ⟨a₁, b₁⟩⟩ ⟨q₂, ⟨a₂, b₂⟩⟩
  fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;>
    simp [Matrix.blockDiagonal_apply, Matrix.kroneckerMap_apply]

/-- Authoritative physical chronological product of the 9 `pairCZBlock`s (visit 0 = `(1,1)`
applied first through visit 8 = `(2,2)` applied last), matching `check_matched_readout_execution.py:full_cz`. -/
theorem fullCZ_nine_pairs_phys_order :
    pairCZBlock 2 2 * (pairCZBlock 2 0 * (pairCZBlock 2 1 *
      (pairCZBlock 0 2 * (pairCZBlock 0 0 * (pairCZBlock 0 1 *
        (pairCZBlock 1 2 * (pairCZBlock 1 0 * pairCZBlock 1 1))))))) =
    OccupiedGateInputs.CZ ⊗ₖ (1 : CMatrix (Orbital × Orbital) (Orbital × Orbital)) := by
  unfold pairCZBlock; simp only [← Matrix.blockDiagonal_mul]
  ext ⟨q₁, ⟨a₁, b₁⟩⟩ ⟨q₂, ⟨a₂, b₂⟩⟩
  fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;>
    simp [Matrix.blockDiagonal_apply, Matrix.kroneckerMap_apply]

/-- **Concrete 7-charge routed local gate block (`routedLocal_eq_kron` + `siteSwapMat_from_spin`):**
Instantiates all 7 `Block.ofDeployed` steps (4 calibrated orbital shifts + 3 central-orbital gates)
on `R × (Active × Orbital)` and collapses their product via `routedLocal_eq_kron` to
`U ⊗ₖ 1_Orbital` at exact finite charge **`7`**. -/
def routedLocalBlock {p : Accuracy} {Active R J : Type}
    [Fintype Active] [DecidableEq Active] [Fintype R] [DecidableEq R]
    [Fintype J] [DecidableEq J]
    (U : CMatrix Active Active) (hU : U ∈ Matrix.unitaryGroup Active ℂ)
    (ρ : Density (R × (Active × Orbital))) (A : Frame (R × (Active × Orbital)) J)
    {Us₁ Us₂ Us₃ Us₄ Uc₁ Uc₂ Uc₃ : CMatrix (Active × Orbital) (Active × Orbital)}
    (ds₁ : Issued p Us₁ (shiftAction false)) (dc₁ : Issued p Uc₁ (centralAction U))
    (ds₂ : Issued p Us₂ (shiftAction false)) (dc₂ : Issued p Uc₂ (centralAction U))
    (ds₃ : Issued p Us₃ (shiftAction true)) (dc₃ : Issued p Uc₃ (centralAction U))
    (ds₄ : Issued p Us₄ (shiftAction true)) :
    Block p (A.push ρ)
      (A.push (ρ.encode ((1 : CMatrix R R) ⊗ₖ (U ⊗ₖ (1 : CMatrix Orbital Orbital)))
        (local_product_isometry _ _ (by simp [IsEncoding])
          (local_product_isometry _ _ (Matrix.mem_unitaryGroup_iff'.mp hU) (by simp [IsEncoding])))))
      7 0 := by
  let b1 := Block.ofDeployed ρ A ds₁; let ρ1 := changed ds₁ ρ
  let b2 := Block.ofDeployed ρ1 A dc₁; let ρ2 := changed dc₁ ρ1
  let b3 := Block.ofDeployed ρ2 A ds₂; let ρ3 := changed ds₂ ρ2
  let b4 := Block.ofDeployed ρ3 A dc₂; let ρ4 := changed dc₂ ρ3
  let b5 := Block.ofDeployed ρ4 A ds₃; let ρ5 := changed ds₃ ρ4
  let b6 := Block.ofDeployed ρ5 A dc₃; let ρ6 := changed dc₃ ρ5
  let b7 := Block.ofDeployed ρ6 A ds₄
  have hclean : A.push (changed ds₄ ρ6) =
      A.push (ρ.encode ((1 : CMatrix R R) ⊗ₖ (U ⊗ₖ (1 : CMatrix Orbital Orbital)))
        (local_product_isometry _ _ (by simp [IsEncoding])
          (local_product_isometry _ _ (Matrix.mem_unitaryGroup_iff'.mp hU) (by simp [IsEncoding])))) := by
    apply congrArg A.push
    simp only [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, changed]
    repeat rw [density_encode_mul]
    apply density_encode_congr
    simp only [← Matrix.mul_kronecker_mul, Matrix.one_mul, ← routedLocal_eq_kron U, Matrix.mul_assoc]
  exact (((((((b1.comp b2).comp b3).comp b4).comp b5).comp b6).comp b7).castClean rfl hclean).castCost
    (by omega) (by ring)

/-- Elementary row counts for routed primitives: local `7`, full `CZ` `33` (`24` shifts + `9` CZ),
full `CX` `47`, `3`-CX transfer `141`. -/
def localRoutedCharge : ℕ := 7
def fullCZCharge : ℕ := 33
def fullCXCharge : ℕ := 47
def transferCharge : ℕ := 141

theorem routed_charge_identities :
    fullCZCharge = 24 + 9 ∧
    fullCXCharge = localRoutedCharge + fullCZCharge + localRoutedCharge ∧
    transferCharge = 3 * fullCXCharge := by
  decide

/-- Authoritative physical chronological 9-orbital-pair order matching `check_matched_readout_execution.py:full_cz`:
`(-1,-1),(-1,0),(-1,1),(0,-1),(0,0),(0,1),(1,-1),(1,0),(1,1)` = Lean `(1,1),(1,0),(1,2),(0,1),(0,0),(0,2),(2,1),(2,0),(2,2)`. -/
def czPairOrder : Fin 9 → Orbital × Orbital
  | ⟨0, _⟩ => (1, 1) | ⟨1, _⟩ => (1, 0) | ⟨2, _⟩ => (1, 2)
  | ⟨3, _⟩ => (0, 1) | ⟨4, _⟩ => (0, 0) | ⟨5, _⟩ => (0, 2)
  | ⟨6, _⟩ => (2, 1) | ⟨7, _⟩ => (2, 0) | ⟨8, _⟩ => (2, 2)

/-- Authoritative per-visit pulse charges `(5, 3, 5, 3, 1, 3, 5, 3, 5)` (`24` shifts + `9` central `CZ` = `33`). -/
def czPairCharge : Fin 9 → ℕ
  | ⟨0, _⟩ => 5 | ⟨1, _⟩ => 3 | ⟨2, _⟩ => 5
  | ⟨3, _⟩ => 3 | ⟨4, _⟩ => 1 | ⟨5, _⟩ => 3
  | ⟨6, _⟩ => 5 | ⟨7, _⟩ => 3 | ⟨8, _⟩ => 5

def czTourDensity {R : Type} [Fintype R] [DecidableEq R]
    (ρ : Density (R × ((Qubit × Qubit) × (Orbital × Orbital))))
    (hPair : ∀ x y : Orbital, IsEncoding ((1 : CMatrix R R) ⊗ₖ pairCZBlock x y)) :
    Fin 10 → Density (R × ((Qubit × Qubit) × (Orbital × Orbital)))
  | ⟨0, _⟩ => ρ
  | ⟨k + 1, hk⟩ =>
      let prev := czTourDensity ρ hPair ⟨k, by omega⟩
      let xy := czPairOrder ⟨k, by omega⟩
      prev.encode ((1 : CMatrix R R) ⊗ₖ pairCZBlock xy.1 xy.2) (hPair xy.1 xy.2)

/-- Concrete `33`-charge full `CZ` tour in authoritative physical chronological order (`5,3,5,3,1,3,5,3,5`). -/
def fullCZBlock {p : Accuracy} {R J : Type} [Fintype R] [DecidableEq R]
    [Fintype J] [DecidableEq J]
    (ρ : Density (R × ((Qubit × Qubit) × (Orbital × Orbital))))
    (A : Frame (R × ((Qubit × Qubit) × (Orbital × Orbital))) J)
    (hCZ : OccupiedGateInputs.CZ ∈ Matrix.unitaryGroup (Qubit × Qubit) ℂ)
    (hPair : ∀ x y : Orbital, IsEncoding ((1 : CMatrix R R) ⊗ₖ pairCZBlock x y))
    (step : ∀ k : Fin 9,
      Block p (A.push (czTourDensity ρ hPair k.castSucc))
        (A.push (czTourDensity ρ hPair k.succ)) (czPairCharge k) 0) :
    Block p (A.push ρ)
      (A.push (ρ.encode
        ((1 : CMatrix R R) ⊗ₖ (OccupiedGateInputs.CZ ⊗ₖ (1 : CMatrix (Orbital × Orbital) (Orbital × Orbital))))
        (local_product_isometry _ _ (by simp [IsEncoding])
          (local_product_isometry _ _ (Matrix.mem_unitaryGroup_iff'.mp hCZ) (by simp [IsEncoding])))))
      fullCZCharge 0 := by
  have hclean : A.push (czTourDensity ρ hPair (Fin.succ 8)) =
      A.push (ρ.encode
        ((1 : CMatrix R R) ⊗ₖ (OccupiedGateInputs.CZ ⊗ₖ (1 : CMatrix (Orbital × Orbital) (Orbital × Orbital))))
        (local_product_isometry _ _ (by simp [IsEncoding])
          (local_product_isometry _ _ (Matrix.mem_unitaryGroup_iff'.mp hCZ) (by simp [IsEncoding])))) := by
    apply congrArg A.push
    change czTourDensity ρ hPair ⟨9, by omega⟩ = _
    simp only [czTourDensity, czPairOrder]
    repeat rw [density_encode_mul]
    apply density_encode_congr
    simp only [← Matrix.mul_kronecker_mul, Matrix.one_mul, ← fullCZ_nine_pairs_phys_order,
      Matrix.mul_assoc]
  have hstart : A.push (czTourDensity ρ hPair (Fin.castSucc 0)) = A.push ρ := by
    apply congrArg A.push; change czTourDensity ρ hPair ⟨0, by omega⟩ = ρ; simp only [czTourDensity]
  let b := ((((((((step 0).comp (step 1)).comp (step 2)).comp (step 3)).comp (step 4)).comp
    (step 5)).comp (step 6)).comp (step 7)).comp (step 8)
  exact (b.castCost (by rfl) (by norm_num)).castClean hstart hclean

/-- Compositional `47`-charge full CX block from `H` (`7`) + `CZ` (`33`) + `H` (`7`). -/
def fullCXBlock {p : Accuracy} {I : Type} [Fintype I] [DecidableEq I]
    {ρ₀ ρ₁ ρ₂ ρ₃ : Density I}
    (h₁ : Block p ρ₀ ρ₁ localRoutedCharge 0)
    (cz : Block p ρ₁ ρ₂ fullCZCharge 0)
    (h₂ : Block p ρ₂ ρ₃ localRoutedCharge 0) :
    Block p ρ₀ ρ₃ fullCXCharge 0 :=
  ((h₁.comp cz).comp h₂).castCost (by decide) (by ring)

/-- Compositional `141`-charge 3-CX swap (`load`) block from three full CX blocks. -/
def transferBlock {p : Accuracy} {I : Type} [Fintype I] [DecidableEq I]
    {ρ₀ ρ₁ ρ₂ ρ₃ : Density I}
    (c₁ : Block p ρ₀ ρ₁ fullCXCharge 0)
    (c₂ : Block p ρ₁ ρ₂ fullCXCharge 0)
    (c₃ : Block p ρ₂ ρ₃ fullCXCharge 0) :
    Block p ρ₀ ρ₃ transferCharge 0 :=
  ((c₁.comp c₂).comp c₃).castCost (by decide) (by ring)

/-- Normalized central `CZ` generator identity (preserving `ζ⁻¹` gain and nominal area `π ζ`). -/
theorem centralCZ_issued (p : Accuracy) {ζ u : ℝ} (hζ : 0 < ζ)
    (hH : ((ζ : ℂ)⁻¹ • (PhysicalProcessor.P ⊗ₖ PhysicalProcessor.P)).IsHermitian)
    (hu : |u - (-π * ζ)| ≤ radius p
      ((ζ : ℂ)⁻¹ • (PhysicalProcessor.P ⊗ₖ PhysicalProcessor.P)) hH (-π * ζ)) :
    Issued p
      (SpectralContact.run ((ζ : ℂ)⁻¹ • (PhysicalProcessor.P ⊗ₖ PhysicalProcessor.P)) 0 u)
      OccupiedGateInputs.CZ := by
  have h0 := Issued.spin (p := p) ((ζ : ℂ)⁻¹ • (PhysicalProcessor.P ⊗ₖ PhysicalProcessor.P))
    hH (-π * ζ) u hu
  rwa [OccupiedGateInputs.normalized hζ] at h0

/-! ### Section 6: Acoustic Reset (`Issued.sound`) and Detach + Handoff (`A₁`, `A₄`) -/

/-- Acoustic reset block (`Issued.sound` via `Block.ofContact`, charge `1` per visit,
preserving vacuum and doublets `1..16` with finite `AcousticWord.finite` axes & angles). -/
def acousticResetBlock {p : Accuracy} {R G J L : Type}
    [Fintype R] [DecidableEq R] [Fintype G] [DecidableEq G]
    [Fintype J] [DecidableEq J] [Fintype L]
    (v : AcousticControls.Level → ℝ) (ang : Fin (count p v) → ℝ)
    (hang : ‖ang - angles p v‖ < width p v)
    (ρ : Density (R × (Qubit × Option AcousticControls.Level)))
    (A : Frame (R × (Qubit × Option AcousticControls.Level)) J)
    (σ : Density G) (E : KrausFamily G J L) {r : ℝ}
    (hfield : normal (E.apply σ) (A.push (labState (Issued.sound v ang hang) ρ)) r) :
    Block p σ (A.push (changed (Issued.sound v ang hang) ρ)) 1 r :=
  Block.ofContact ρ A (Issued.sound v ang hang) σ E hfield

/-- `Issued` witness for `A₁ n f r` (`OccupiedNativeInlet.A₁`) firing to `fire (A₁ n f r)`. -/
theorem issued_detach_A1 (p : Accuracy) (n : ℕ) (f r : Qubit) {u : ℝ}
    (hu : |u - (-π / 2)| ≤ radius p (A₁ n f r) (OccupiedContact.hermitian (depart f) (arrive r)) (-π / 2)) :
    Issued p (SpectralContact.run (A₁ n f r) 0 u) (OccupiedContact.fire (A₁ n f r)) := by
  have h0 := Issued.spin (p := p) (A₁ n f r) (OccupiedContact.hermitian (depart f) (arrive r)) (-π / 2) u hu
  rwa [PhysicalProcessor.nominal] at h0

/-- `Issued` witness for `A₄` (`OccupiedNativeInlet.A₄`) firing to `fire A₄`. -/
theorem issued_handoff_A4 (p : Accuracy) {u : ℝ}
    (hu : |u - (-π / 2)| ≤ radius p A₄ (OccupiedContact.hermitian occupied delivered) (-π / 2)) :
    Issued p (SpectralContact.run A₄ 0 u) (OccupiedContact.fire A₄) := by
  have h0 := Issued.spin (p := p) A₄ (OccupiedContact.hermitian occupied delivered) (-π / 2) u hu
  rwa [PhysicalProcessor.nominal] at h0

/-- Detach (`A₁`, `contact`, charge `1` + normal price `r`) followed by handoff (`A₄`, `deployed`,
charge `1`) for `F` or `D` admission: total finite charge **`2`** + normal price `r`,
preserving off-code rest and equal total phase `-1 = (-i)(-i)` on both logical columns. -/
def detachHandoffBlock {p : Accuracy} {R₁ R₂ G J L : Type}
    [Fintype R₁] [DecidableEq R₁] [Fintype R₂] [DecidableEq R₂]
    [Fintype G] [DecidableEq G] [Fintype J] [DecidableEq J] [Fintype L]
    (n : ℕ) (f r_rem : Qubit) {u₁ u₄ : ℝ}
    (hu₁ : |u₁ - (-π / 2)| ≤ radius p (A₁ n f r_rem) (OccupiedContact.hermitian (depart f) (arrive r_rem)) (-π / 2))
    (hu₄ : |u₄ - (-π / 2)| ≤ radius p A₄ (OccupiedContact.hermitian occupied delivered) (-π / 2))
    (ρ₁ : Density (R₁ × Tagged n)) (A_det : Frame (R₁ × Tagged n) J)
    (ρ₂ : Density (R₂ × (Charge × Charge))) (A_han : Frame (R₂ × (Charge × Charge)) J)
    (hglue : A_det.push (changed (issued_detach_A1 p n f r_rem hu₁) ρ₁) = A_han.push ρ₂)
    (σ : Density G) (E : KrausFamily G J L) {r : ℝ}
    (hfield : normal (E.apply σ)
      (A_det.push (labState (issued_detach_A1 p n f r_rem hu₁) ρ₁)) r) :
    Block p σ (A_han.push (changed (issued_handoff_A4 p hu₄) ρ₂)) 2 r :=
  ((Block.ofContact ρ₁ A_det (issued_detach_A1 p n f r_rem hu₁) σ E hfield).castClean rfl hglue).comp
    (Block.ofDeployed ρ₂ A_han (issued_handoff_A4 p hu₄)) |>.castCost (by omega) (by ring)

/-- Both logical columns of detach + handoff (`OccupiedNativeInlet.both`) acquire the identical
total phase `-1 = (-i) * (-i)`, while off-code inputs retain fallback `f`, idle tag `false`,
and exact raw occupation energy. -/
theorem detachHandoff_columns_and_phase (n : ℕ) (f r_rem : Qubit) (a : Raw n) :
    let b := flavor f a
    let s := waste r_rem a
    OccupiedContact.fire (A₁ n f r_rem) *ᵥ OccupiedContact.ket (ready f a) =
      price a • OccupiedContact.ket (s.1, b, s.2.1) ∧
    OccupiedContact.fire A₄ *ᵥ OccupiedContact.ket (occupied b) =
      -Complex.I • OccupiedContact.ket (s.2.2, some b) ∧
    OccupiedNativeInlet.energy s.1 = OccupiedNativeInlet.energy a ∧
    s.2.2 = none ∧
    (OccupiedNativeInlet.energy a = 1 → price a * (-Complex.I) = -1) := by
  intro b s
  obtain ⟨h1, h2, h3, h4⟩ := OccupiedNativeInlet.both f r_rem a
  refine ⟨h1, h2, h3, h4, fun he => ?_⟩
  simp [price, he, Complex.I_mul_I]

end SixBirdsBH.Closure.Smoothness.ExecutedReplay
