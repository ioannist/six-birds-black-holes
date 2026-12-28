import SixBirdsBH.Closure.Smoothness.SourceFlagBlocks
import SixBirdsBH.Closure.Smoothness.JointFlagTerminal
import SixBirdsBH.Closure.Smoothness.PassiveTours

/-!
# Continuation-Preserving Executed Replay Semantics (A3.4 Module 1)

Defines the compositional continuation-preserving block semantics `Block` and the typed
replay derivation algebra `ReplayChain` interpreting every primitive replay operation
(`read`, `move`, `history`, `blank`, `gate`, `deployed`, `field`, `contact`, `vary`,
`reindex`, `expand`, `associate`) directly into `Executed.Program` and `Executed.Runs`.

Key structural guarantees:
1. Every `Block` carries an explicit complete `KrausFamily I J L` acting on the ENTIRE
   live space `I` (including failed sectors, leakage, spent registers, and references).
2. Lifting across ANY complete continuation instrument `M : Instrument J O C K` preserves
   exact channel semantics `deliver M' X = deliver M (krausMap channel.op X)` for ALL
   input matrices `X : CMatrix I I`, not merely on the clean hybrid state.
3. Sequential composition `Block.comp` composes Kraus families, adds finite charges and
   normal prices, and avoids parenthesized hidden-product-type friction.
4. `ReplayChain` has NO free `Program`, `Runs`, or unrestricted equality constructor:
   every step derives its `Program` constructor from concrete mathematical operands.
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

set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1700000

/-! ### Section 1: Complete Kraus Families & Exact Frame/Reindexing Combinators -/

/-- Extensionality for `Density I` from equality of underlying matrices. -/
theorem density_eq_of_matrix_eq {I : Type} [Fintype I] [DecidableEq I]
    {ρ σ : Density I} (h : ρ.matrix = σ.matrix) : ρ = σ := by
  cases ρ
  cases σ
  cases h
  rfl

/-- Identity complete Kraus family on `I`. -/
def idKraus (I : Type) [Fintype I] [DecidableEq I] : KrausFamily I I Unit where
  op _ := (1 : CMatrix I I)
  complete := by simp

theorem idKraus_map {I : Type} [Fintype I] [DecidableEq I] (X : CMatrix I I) :
    krausMap (idKraus I).op X = X := by
  simp [krausMap, idKraus]

theorem idKraus_apply {I : Type} [Fintype I] [DecidableEq I] (ρ : Density I) :
    (idKraus I).apply ρ = ρ :=
  density_eq_of_matrix_eq (idKraus_map ρ.matrix)

/-- Complete 1-Kraus family induced by an isometric `Frame I J`. -/
def frameKraus {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (A : Frame I J) : KrausFamily I J Unit where
  op _ := A.V
  complete := by simpa using A.iso

theorem frameKraus_map {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (A : Frame I J) (X : CMatrix I I) :
    krausMap (frameKraus A).op X = A.V * X * A.Vᴴ := by
  simp [krausMap, frameKraus]

theorem frameKraus_apply {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (A : Frame I J) (ρ : Density I) :
    (frameKraus A).apply ρ = A.push ρ :=
  density_eq_of_matrix_eq (frameKraus_map A ρ.matrix)

/-- Sequential composition of complete Kraus families on the entire live space. -/
def compKraus {I J K L₁ L₂ : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype K] [DecidableEq K] [Fintype L₁] [Fintype L₂]
    (E₁ : KrausFamily I J L₁) (E₂ : KrausFamily J K L₂) :
    KrausFamily I K (L₁ × L₂) where
  op p := E₂.op p.2 * E₁.op p.1
  complete := by
    simp only [Fintype.sum_prod_type, Matrix.conjTranspose_mul]
    calc
      ∑ a : L₁, ∑ b : L₂, (E₁.op a)ᴴ * (E₂.op b)ᴴ * (E₂.op b * E₁.op a)
          = ∑ a : L₁, (E₁.op a)ᴴ * (∑ b : L₂, (E₂.op b)ᴴ * E₂.op b) * E₁.op a := by
            refine Finset.sum_congr rfl fun a _ => ?_
            simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]
      _ = ∑ a : L₁, (E₁.op a)ᴴ * E₁.op a := by
            simp only [E₂.complete, Matrix.mul_one]
      _ = 1 := E₁.complete

theorem compKraus_map {I J K L₁ L₂ : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype K] [DecidableEq K] [Fintype L₁] [Fintype L₂]
    (E₁ : KrausFamily I J L₁) (E₂ : KrausFamily J K L₂) (X : CMatrix I I) :
    krausMap (compKraus E₁ E₂).op X = krausMap E₂.op (krausMap E₁.op X) := by
  simp only [krausMap, compKraus, Fintype.sum_prod_type, Matrix.conjTranspose_mul,
    Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]
  exact Finset.sum_comm

theorem compKraus_apply {I J K L₁ L₂ : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype K] [DecidableEq K] [Fintype L₁] [Fintype L₂]
    (E₁ : KrausFamily I J L₁) (E₂ : KrausFamily J K L₂) (ρ : Density I) :
    (compKraus E₁ E₂).apply ρ = E₂.apply (E₁.apply ρ) :=
  density_eq_of_matrix_eq (compKraus_map E₁ E₂ ρ.matrix)

/-- Lift a local Kraus family `E : I → J` to act on `R × I → R × J` with `1_R` on spectators/references. -/
def tensorRightKraus (R : Type) [Fintype R] [DecidableEq R]
    {I J L : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype L]
    (E : KrausFamily I J L) : KrausFamily (R × I) (R × J) L where
  op l := (1 : CMatrix R R) ⊗ₖ E.op l
  complete := by
    have h1 : ∀ l : L,
        ((1 : CMatrix R R) ⊗ₖ E.op l)ᴴ * ((1 : CMatrix R R) ⊗ₖ E.op l) =
          (1 : CMatrix R R) ⊗ₖ ((E.op l)ᴴ * E.op l) := fun l => by
      have hct : ((1 : CMatrix R R) ⊗ₖ E.op l)ᴴ = (1 : CMatrix R R) ⊗ₖ (E.op l)ᴴ := by
        ext ⟨r₁, i₁⟩ ⟨r₂, i₂⟩
        by_cases hr : r₁ = r₂ <;> simp [Matrix.conjTranspose_apply, hr, eq_comm]
      rw [hct, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
    simp_rw [h1]
    ext ⟨r₁, i₁⟩ ⟨r₂, i₂⟩
    simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, ← Finset.mul_sum]
    have hE := congr_fun (congr_fun E.complete i₁) i₂
    simp only [Matrix.sum_apply] at hE
    rw [hE]
    by_cases hr : r₁ = r₂ <;> by_cases hi : i₁ = i₂ <;>
      simp [Matrix.one_apply, hr, hi]

/-- Composition of isometric frames. -/
def frameComp {I J K : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype K] [DecidableEq K] (A : Frame I J) (B : Frame J K) : Frame I K where
  V := B.V * A.V
  iso := by
    change (B.V * A.V)ᴴ * (B.V * A.V) = 1
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc B.Vᴴ, B.iso,
      Matrix.one_mul, A.iso]

theorem frameComp_push {I J K : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype K] [DecidableEq K] (A : Frame I J) (B : Frame J K) (ρ : Density I) :
    (frameComp A B).push ρ = B.push (A.push ρ) := by
  apply density_eq_of_matrix_eq
  change (B.V * A.V) * ρ.matrix * (B.V * A.V)ᴴ = B.V * (A.V * ρ.matrix * A.Vᴴ) * B.Vᴴ
  rw [Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

/-- Identity isometric frame on `I`. -/
def idFrame (I : Type) [Fintype I] [DecidableEq I] : Frame I I where
  V := 1
  iso := by simp [IsEncoding]

theorem idFrame_push {I : Type} [Fintype I] [DecidableEq I] (ρ : Density I) :
    (idFrame I).push ρ = ρ := by
  apply density_eq_of_matrix_eq
  change (1 : CMatrix I I) * ρ.matrix * (1 : CMatrix I I)ᴴ = ρ.matrix
  simp

/-- Isometric frame induced by an ordered-factor bijection `e : I ≃ J`. -/
def equivFrame {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (e : I ≃ J) : Frame I J where
  V := basisEncoding e
  iso := basisEncoding_isometry e e.injective

theorem equivFrame_mul_conjTranspose {I J : Type} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] (e : I ≃ J) :
    (equivFrame e).V * (equivFrame e).Vᴴ = 1 := by
  ext j₁ j₂
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, equivFrame, basisEncoding,
    Matrix.one_apply]
  rw [Finset.sum_eq_single (e.symm j₁)]
  · by_cases h : j₁ = j₂
    · subst h; simp
    · simp [h, Ne.symm h]
  · intro i _ hi
    have hne : j₁ ≠ e i := fun h => hi (by simp [h])
    simp [hne]
  · intro h; exact (h (Finset.mem_univ _)).elim

theorem equivFrame_comp {I J K : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype K] [DecidableEq K] (e₁ : I ≃ J) (e₂ : J ≃ K) :
    frameComp (equivFrame e₁) (equivFrame e₂) = equivFrame (e₁.trans e₂) := by
  cases h : frameComp (equivFrame e₁) (equivFrame e₂) with
  | mk V iso =>
    have hV : V = (equivFrame (e₁.trans e₂)).V := by
      have : V = (equivFrame e₂).V * (equivFrame e₁).V := congrArg Frame.V h.symm
      rw [this]
      ext k i
      simp only [Matrix.mul_apply, equivFrame, basisEncoding, Equiv.trans_apply]
      rw [Finset.sum_eq_single (e₁ i)]
      · simp
      · intro j _ hj; simp [hj]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    subst hV
    rfl

private theorem invSqrt2C_mul_star :
    (((1 / Real.sqrt 2 : ℝ) : ℂ)) * star (((1 / Real.sqrt 2 : ℝ) : ℂ)) = (1 / 2 : ℂ) := by
  rw [Complex.star_def, Complex.conj_ofReal]
  norm_cast
  rw [one_div, ← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

/-- Fair private bit append: `(1/√2) • |0⟩ ⊕ (1/√2) • |1⟩` as a complete Kraus family `I → I × Qubit`. -/
def fairBitKraus (I : Type) [Fintype I] [DecidableEq I] : KrausFamily I (I × Qubit) Qubit where
  op u := ((1 / Real.sqrt 2 : ℝ) : ℂ) • (newBit I u).V
  complete := by
    have hV (u : Qubit) : (newBit I u).Vᴴ * (newBit I u).V = 1 := (newBit I u).iso
    simp only [Fin.sum_univ_two, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, hV, ← add_smul, invSqrt2C_mul_star]
    norm_num

theorem fairBitKraus_apply_entry {I : Type} [Fintype I] [DecidableEq I]
    (ρ : Density I) (i j : I) (u v : Qubit) :
    ((fairBitKraus I).apply ρ).matrix (i, u) (j, v) =
      if u = v then (1 / 2 : ℂ) * ρ.matrix i j else 0 := by
  have hterm (w : Qubit) :
      ((fairBitKraus I).op w) * ρ.matrix * ((fairBitKraus I).op w)ᴴ =
        (1 / 2 : ℂ) • ((newBit I w).V * ρ.matrix * (newBit I w).Vᴴ) := by
    simp only [fairBitKraus, Matrix.conjTranspose_smul, Matrix.mul_smul, Matrix.smul_mul,
      smul_smul]
    rw [mul_comm, invSqrt2C_mul_star]
  have hb (w : Qubit) :
      ((newBit I w).V * ρ.matrix * (newBit I w).Vᴴ) (i, u) (j, v) =
        if u = w ∧ v = w then ρ.matrix i j else 0 := by
    by_cases hu : u = w <;> by_cases hv : v = w <;>
      simp [newBit, Matrix.mul_apply, Matrix.conjTranspose_apply, basisEncoding, hu, hv]
  change (krausMap (fairBitKraus I).op ρ.matrix) (i, u) (j, v) = _
  unfold krausMap
  simp_rw [hterm]
  simp only [Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hb]
  fin_cases u <;> fin_cases v <;> simp

private def rightEmbedFrame (A : Type) [Fintype A] [DecidableEq A]
    {B : Type} [Fintype B] [DecidableEq B] (b : B) : Frame A (A × B) :=
  ⟨basisEncoding (fun a => (a, b)), basisEncoding_isometry _ (fun _ _ h => congrArg Prod.fst h)⟩

/-- Complete Kraus realization of tracing out the right factor `B` from `A × B` (e.g., restricting away from a private coin). -/
def partialTraceRightKraus (A B : Type) [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] :
    KrausFamily (A × B) A B where
  op b := (rightEmbedFrame A b).Vᴴ
  complete := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_apply, Matrix.one_apply, rightEmbedFrame]
    have hcell : ∀ b : B,
        ∑ a : A, (basisEncoding (fun x : A => (x, b)) (a₁, b₁) a) *
          star (basisEncoding (fun x : A => (x, b)) (a₂, b₂) a) =
          if b₁ = b ∧ b₂ = b ∧ a₁ = a₂ then (1 : ℂ) else 0 := fun b => by
      by_cases hb1 : b₁ = b
      · subst hb1
        rw [Finset.sum_eq_single a₁]
        · by_cases hb2 : b₂ = b₁ <;> by_cases ha : a₁ = a₂ <;>
            simp [basisEncoding, hb2, ha, Ne.symm]
        · intro a _ ha
          simp [basisEncoding, Ne.symm ha]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      · have hz : ∀ a : A, basisEncoding (fun x : A => (x, b)) (a₁, b₁) a = 0 := fun a => by
          simp [basisEncoding, hb1]
        simp [hz, hb1]
    simp_rw [hcell]
    rw [Finset.sum_eq_single b₁]
    · by_cases hb : b₁ = b₂ <;> by_cases ha : a₁ = a₂ <;> simp [hb, ha, eq_comm]
    · intro b _ hb; simp [Ne.symm hb]
    · intro hm; exact (hm (Finset.mem_univ _)).elim

theorem partialTraceRightKraus_map {A B : Type} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] (X : CMatrix (A × B) (A × B)) :
    krausMap (partialTraceRightKraus A B).op X = partialTraceRight X := by
  ext a₁ a₂
  simp only [krausMap, partialTraceRightKraus, rightEmbedFrame,
    Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_apply, partialTraceRight]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_eq_single (a₂, b)]
  · rw [Finset.sum_eq_single (a₁, b)]
    · simp [basisEncoding]
    · intro p _ hp
      have : basisEncoding (fun a : A => (a, b)) p a₁ = 0 := by
        simp only [basisEncoding, ite_eq_right_iff]
        intro h; exact (hp h).elim
      simp [this]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  · intro p _ hp
    have : basisEncoding (fun a : A => (a, b)) p a₂ = 0 := by
      simp only [basisEncoding, ite_eq_right_iff]
      intro h; exact (hp h).elim
    simp [this]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

theorem partialTraceRightKraus_apply {A B : Type} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] (ρ : Density (A × B)) :
    (partialTraceRightKraus A B).apply ρ = ρ.marginalRight :=
  density_eq_of_matrix_eq (partialTraceRightKraus_map ρ.matrix)

/-! ### Section 2: Algebraic Associativity Lemmas (`expand` & `associate`, Zero Charge, Zero Inverse) -/

/-- Exact composition law for `Density.encode` (zero inverse, pure matrix associativity). -/
theorem density_encode_mul {I : Type} [Fintype I] [DecidableEq I]
    (ρ : Density I) {U₁ U₂ : CMatrix I I} (h₁ : IsEncoding U₁) (h₂ : IsEncoding U₂) :
    (ρ.encode U₁ h₁).encode U₂ h₂ =
      ρ.encode (U₂ * U₁) (by
        change (U₂ * U₁)ᴴ * (U₂ * U₁) = 1
        rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc U₂ᴴ, h₂,
          Matrix.one_mul, h₁]) := by
  apply density_eq_of_matrix_eq
  change U₂ * (U₁ * ρ.matrix * U₁ᴴ) * U₂ᴴ = (U₂ * U₁) * ρ.matrix * (U₂ * U₁)ᴴ
  rw [Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

/-- Exact composition law for local Kronecker encodings `(1_R ⊗ₖ U₂) (1_R ⊗ₖ U₁) = 1_R ⊗ₖ (U₂ * U₁)`. -/
theorem density_encode_kronecker_mul {R I : Type} [Fintype R] [DecidableEq R]
    [Fintype I] [DecidableEq I]
    (ρ : Density (R × I)) {U₁ U₂ : CMatrix I I}
    (h₁ : IsEncoding ((1 : CMatrix R R) ⊗ₖ U₁)) (h₂ : IsEncoding ((1 : CMatrix R R) ⊗ₖ U₂))
    (h₁₂ : IsEncoding ((1 : CMatrix R R) ⊗ₖ (U₂ * U₁))) :
    (ρ.encode ((1 : CMatrix R R) ⊗ₖ U₁) h₁).encode ((1 : CMatrix R R) ⊗ₖ U₂) h₂ =
      ρ.encode ((1 : CMatrix R R) ⊗ₖ (U₂ * U₁)) h₁₂ := by
  apply density_eq_of_matrix_eq
  change ((1 : CMatrix R R) ⊗ₖ U₂) *
      (((1 : CMatrix R R) ⊗ₖ U₁) * ρ.matrix * ((1 : CMatrix R R) ⊗ₖ U₁)ᴴ) *
      ((1 : CMatrix R R) ⊗ₖ U₂)ᴴ =
    ((1 : CMatrix R R) ⊗ₖ (U₂ * U₁)) * ρ.matrix * ((1 : CMatrix R R) ⊗ₖ (U₂ * U₁))ᴴ
  have hm : ((1 : CMatrix R R) ⊗ₖ U₂) * ((1 : CMatrix R R) ⊗ₖ U₁) =
      (1 : CMatrix R R) ⊗ₖ (U₂ * U₁) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hm, Matrix.mul_assoc _ _ ((1 : CMatrix R R) ⊗ₖ U₂)ᴴ,
    ← Matrix.conjTranspose_mul, hm]

theorem labState_eq_encode {R I : Type} [Fintype R] [DecidableEq R] [Fintype I] [DecidableEq I]
    {p : Accuracy} {U V : CMatrix I I} (d : Issued p U V) (ρ : Density (R × I)) :
    (labState d ρ).matrix =
      ((1 : CMatrix R R) ⊗ₖ U) * ρ.matrix * ((1 : CMatrix R R) ⊗ₖ U)ᴴ := rfl

theorem changed_eq_encode {R I : Type} [Fintype R] [DecidableEq R] [Fintype I] [DecidableEq I]
    {p : Accuracy} {U V : CMatrix I I} (d : Issued p U V) (ρ : Density (R × I)) :
    (changed d ρ).matrix =
      ((1 : CMatrix R R) ⊗ₖ V) * ρ.matrix * ((1 : CMatrix R R) ⊗ₖ V)ᴴ := rfl

theorem issued_actual_isEncoding {R I : Type} [Fintype R] [DecidableEq R]
    [Fintype I] [DecidableEq I] {p : Accuracy} {U V : CMatrix I I} (d : Issued p U V) :
    IsEncoding ((1 : CMatrix R R) ⊗ₖ U) :=
  local_product_isometry _ _ (by simp [IsEncoding])
    (Matrix.mem_unitaryGroup_iff'.mp (CalibratedCommands.bound p d).actual)

theorem issued_ideal_isEncoding {R I : Type} [Fintype R] [DecidableEq R]
    [Fintype I] [DecidableEq I] {p : Accuracy} {U V : CMatrix I I} (d : Issued p U V) :
    IsEncoding ((1 : CMatrix R R) ⊗ₖ V) :=
  local_product_isometry _ _ (by simp [IsEncoding])
    (Matrix.mem_unitaryGroup_iff'.mp (CalibratedCommands.bound p d).ideal)

theorem changed_one {R I : Type} [Fintype R] [DecidableEq R] [Fintype I] [DecidableEq I]
    {p : Accuracy} {U : CMatrix I I} (d : Issued p U 1) (ρ : Density (R × I)) :
    changed d ρ = ρ := by
  apply density_eq_of_matrix_eq
  change ((1 : CMatrix R R) ⊗ₖ (1 : CMatrix I I)) * ρ.matrix *
      ((1 : CMatrix R R) ⊗ₖ (1 : CMatrix I I))ᴴ = ρ.matrix
  rw [Matrix.one_kronecker_one]
  simp

/-! ### Section 3: Continuation-Preserving `Block` Semantics -/

/-- A continuation-preserving finite replay block from live space `I` (clean input `ρ`) to
live space `J` (clean output `τ`), with actual complete Kraus channel `channel : I → J`,
finite charge `c`, and normal field price `d`.

For EVERY complete continuation instrument `M : Instrument J O C K` (including failed sectors,
leakage, spent registers, and references), `lift` constructs an instrument `M'` on `I` whose
delivered CQ agrees with `deliver M (krausMap channel.op X)` for ALL matrices `X : CMatrix I I`,
and lifts `Program p τ M Y n e` to `Program p ρ M' Y (c + n) (d + e)`. -/
structure Block (p : Accuracy) {I J : Type} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] (ρ : Density I) (τ : Density J) (c : ℕ) (d : ℝ) where
  L : Type
  [fintypeL : Fintype L]
  channel : KrausFamily I J L
  lift : ∀ {O C K : Type} [Fintype O] [DecidableEq O] [Fintype C] [Fintype K]
    (M : Instrument J O C K) (Y : CQ C O) (n : ℕ) (e : ℝ),
    Program p τ M Y n e →
    ∃ (K' : Type) (_ : Fintype K') (M' : Instrument I O C K'),
      (∀ X : CMatrix I I, deliver M' X = deliver M (krausMap channel.op X)) ∧
      Program p ρ M' Y (c + n) (d + e)

attribute [instance] Block.fintypeL

namespace Block

/-- Identity block (`c = 0`, `d = 0`, `channel = idKraus`). -/
def id (p : Accuracy) {I : Type} [Fintype I] [DecidableEq I] (ρ : Density I) :
    Block p ρ ρ 0 0 where
  L := Unit
  channel := idKraus I
  lift M Y n e q := ⟨_, inferInstance, M, fun X => by rw [idKraus_map], by simpa using q⟩

/-- Sequential composition of blocks: composes complete Kraus channels, adds counts and normal prices,
and preserves delivered outputs on ALL input matrices `X : CMatrix I I`. -/
def comp {p : Accuracy} {I J K : Type} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]
    {ρ : Density I} {σ : Density J} {τ : Density K} {c₁ c₂ : ℕ} {d₁ d₂ : ℝ}
    (b₁ : Block p ρ σ c₁ d₁) (b₂ : Block p σ τ c₂ d₂) :
    Block p ρ τ (c₁ + c₂) (d₁ + d₂) where
  L := b₁.L × b₂.L
  channel := compKraus b₁.channel b₂.channel
  lift M Y n e q := by
    obtain ⟨K₂, fk₂, M₂, hM₂, q₂⟩ := b₂.lift M Y n e q
    letI := fk₂
    obtain ⟨K₁, fk₁, M₁, hM₁, q₁⟩ := b₁.lift M₂ Y (c₂ + n) (d₂ + e) q₂
    letI := fk₁
    refine ⟨K₁, fk₁, M₁, fun X => ?_, ?_⟩
    · rw [hM₁, hM₂, compKraus_map]
    · rwa [add_assoc, add_assoc]

/-- Exact algebraic rewrite of clean endpoints (zero charge, zero normal price, identical channel). -/
def castClean {p : Accuracy} {I J : Type} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J]
    {ρ ρ' : Density I} {τ τ' : Density J} {c : ℕ} {d : ℝ}
    (hρ : ρ = ρ') (hτ : τ = τ') (b : Block p ρ τ c d) : Block p ρ' τ' c d :=
  hρ ▸ hτ ▸ b

/-- Exact arithmetic cast of charge and normal price (identical channel). -/
def castCost {p : Accuracy} {I J : Type} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J]
    {ρ : Density I} {τ : Density J} {c c' : ℕ} {d d' : ℝ}
    (hc : c = c') (hd : d = d') (b : Block p ρ τ c d) : Block p ρ τ c' d' :=
  hc ▸ hd ▸ b

/-- Exact zero-charge algebraic equivalence block (`expand` / `associate`) on equal clean densities. -/
def ofCleanEq (p : Accuracy) {I : Type} [Fintype I] [DecidableEq I]
    {ρ τ : Density I} (h : ρ = τ) : Block p ρ τ 0 0 :=
  h ▸ Block.id p ρ

/-- Primitive `move` block (`Program.move`, `c = 0`, `d = 0`). -/
def ofMove (p : Accuracy) {I J L : Type} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [Fintype L]
    (ρ : Density I) (E : KrausFamily I J L) :
    Block p ρ (E.apply ρ) 0 0 where
  L := L
  channel := E
  lift M Y n e q := by
    refine ⟨L × _, inferInstance, prepend E M, fun X => ?_, ?_⟩
    · funext c
      simp only [deliver, prepend, Instrument.branch, krausMap, Fintype.sum_prod_type,
        Matrix.conjTranspose_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]
      exact Finset.sum_comm
    · simpa using Program.move ρ E q

/-- Primitive `history` block (`remember f`, `c = 0`, `d = 0`). -/
def ofHistory (p : Accuracy) {I : Type} [Fintype I] [DecidableEq I]
    (ρ : Density I) (f : I → Qubit) :
    Block p ρ ((remember f).apply ρ) 0 0 :=
  ofMove p ρ (remember f)

/-- Primitive `field` block (`Program.field`, `c = 0`, `d = r`), requiring a local `normal` witness. -/
def ofField (p : Accuracy) {I J L : Type} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [Fintype L]
    (ρ : Density I) (E : KrausFamily I J L) {σ : Density J} {r : ℝ}
    (f : normal (E.apply ρ) σ r) : Block p ρ σ 0 r where
  L := L
  channel := E
  lift M Y n e q := by
    refine ⟨L × _, inferInstance, prepend E M, fun X => ?_, ?_⟩
    · funext c
      simp only [deliver, prepend, Instrument.branch, krausMap, Fintype.sum_prod_type,
        Matrix.conjTranspose_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]
      exact Finset.sum_comm
    · simpa using Program.field ρ E f q

/-- Primitive `vary` block (`Program.vary`, `c = 1`, `d = 0`, identity channel on `J`). -/
def ofVary {p : Accuracy} {R I J : Type} [Fintype R] [DecidableEq R]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (ρ : Density (R × I)) (D : Frame (R × I) J) {U V : CMatrix I I} (d : Issued p U V) :
    Block p (D.push (labState d ρ)) (D.push (changed d ρ)) 1 0 where
  L := Unit
  channel := idKraus J
  lift M Y n e q := ⟨_, inferInstance, M, fun X => by rw [idKraus_map],
    by simpa using Program.vary ρ D d q⟩

/-- Primitive `blank` block (`Program.blank`, `c = 1`, `d = 0`, actual `prepare I p`). -/
def ofBlank (p : Accuracy) {I : Type} [Fintype I] [DecidableEq I] (ρ : Density I) :
    Block p ρ (ρ.tensor (basisState (0 : Qubit))) 1 0 where
  L := Qubit
  channel := prepare I p
  lift M Y n e q := by
    refine ⟨Qubit × _, inferInstance, prepend (prepare I p) M, fun X => ?_, ?_⟩
    · funext c
      simp only [deliver, prepend, Instrument.branch, krausMap, Fintype.sum_prod_type,
        Matrix.conjTranspose_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]
      exact Finset.sum_comm
    · simpa using Program.blank ρ q

/-- Primitive `gate` block (`Program.gate`, `c = 1`, `d = 0`, channel `frameKraus E`). -/
def ofGate {p : Accuracy} {R I G J : Type} [Fintype R] [DecidableEq R]
    [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G] [Fintype J] [DecidableEq J]
    (ρ : Density (R × I)) (A : Frame (R × I) G) (D : Frame (R × I) J) (E : Frame G J)
    {U V : CMatrix I I} (d : Issued p U V)
    (run : E.V * A.V = D.V * ((1 : CMatrix R R) ⊗ₖ U)) :
    Block p (A.push ρ) (D.push (changed d ρ)) 1 0 where
  L := Unit
  channel := frameKraus E
  lift M Y n e q := ⟨_, inferInstance, via E M, fun X => by rw [run_via, frameKraus_map],
    by simpa using Program.gate ρ A D E d run q⟩

/-- Primitive `deployed` block (`Executed.deployed`, `c = 1`, `d = 0`, channel `frameKraus (execute A d)`). -/
def ofDeployed {p : Accuracy} {R I G : Type} [Fintype R] [DecidableEq R]
    [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    (ρ : Density (R × I)) (A : Frame (R × I) G) {U V : CMatrix I I} (d : Issued p U V) :
    Block p (A.push ρ) (A.push (changed d ρ)) 1 0 :=
  ofGate ρ A A (execute A d) d (restrict_pad A _)

/-- Primitive `contact` block (`Executed.contact`, `c = 1`, `d = r`, channel `E`). -/
def ofContact {p : Accuracy} {R I G J L : Type} [Fintype R] [DecidableEq R]
    [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    [Fintype J] [DecidableEq J] [Fintype L]
    (ρ : Density (R × I)) (A : Frame (R × I) J) {U V : CMatrix I I} (d : Issued p U V)
    (σ : Density G) (E : KrausFamily G J L) {r : ℝ}
    (f : normal (E.apply σ) (A.push (labState d ρ)) r) :
    Block p σ (A.push (changed d ρ)) 1 r :=
  ((ofField p σ E f).comp (ofVary ρ A d)).castCost (by omega) (by ring)

/-- Exact zero-charge isometric frame push (`Program.move` with `frameKraus A`). -/
def ofFrame (p : Accuracy) {I J : Type} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] (ρ : Density I) (A : Frame I J) :
    Block p ρ (A.push ρ) 0 0 :=
  (ofMove p ρ (frameKraus A)).castClean rfl (frameKraus_apply A ρ)

/-- Exact zero-charge ordered-factor reindexing (`equivFrame e`). -/
def ofReindex (p : Accuracy) {I J : Type} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] (ρ : Density I) (e : I ≃ J) :
    Block p ρ ((equivFrame e).push ρ) 0 0 :=
  ofFrame p ρ (equivFrame e)

/-- Close a block with ANY complete terminal instrument `M : Instrument J O C K`,
explicitly producing the complete instrument `M'` on `I`, its exact channel identity for ALL
matrices `X : CMatrix I I`, a `Program`, and the existential `Runs` witness. -/
theorem closeProgram {p : Accuracy} {I J O C K : Type} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [Fintype O] [DecidableEq O] [Fintype C] [Fintype K]
    {ρ : Density I} {τ : Density J} {c : ℕ} {d : ℝ}
    (b : Block p ρ τ c d) (M : Instrument J O C K) :
    ∃ (K' : Type) (_ : Fintype K') (M' : Instrument I O C K'),
      (∀ X : CMatrix I I, deliver M' X = deliver M (krausMap b.channel.op X)) ∧
      Program p ρ M' (deliver M τ.matrix) c d := by
  obtain ⟨K', fk', M', hM', q⟩ := b.lift M (deliver M τ.matrix) 0 0 (Program.read τ M)
  letI := fk'
  refine ⟨K', fk', M', hM', ?_⟩
  simpa using q

/-- Close a block with ANY complete terminal instrument `M`, constructing an explicit `Runs` witness
at the actual delivered output `deliver M (b.channel.apply ρ).matrix`. -/
theorem closeRuns {p : Accuracy} {I J O C K : Type} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [Fintype O] [DecidableEq O] [Fintype C] [Fintype K]
    {ρ : Density I} {τ : Density J} {c : ℕ} {d : ℝ}
    (b : Block p ρ τ c d) (M : Instrument J O C K) :
    Runs p (deliver M (b.channel.apply ρ).matrix) (deliver M τ.matrix) c d := by
  obtain ⟨K', fk', M', hM', q⟩ := b.closeProgram M
  letI := fk'
  exact ⟨I, inferInstance, inferInstance, K', fk', ρ, M', (hM' ρ.matrix).symm, q⟩

end Block

/-! ### Section 4: Typed Replay Derivation Algebra (`ReplayChain`) & Soundness -/

/-- Typed inductive derivation chain of primitive replay instructions.
Every constructor takes concrete mathematical operands (never a free `Program`, `Runs`,
or unrestricted equality oracle); `stepExpand` and `stepAssociate` require proved
matrix-associativity identities on the actual clean density (`charge = 0`). -/
inductive ReplayChain (p : Accuracy) :
    {I J : Type} → [Fintype I] → [DecidableEq I] → [Fintype J] → [DecidableEq J] →
    Density I → Density J → ℕ → ℝ → Type 1
  | nil {I : Type} [Fintype I] [DecidableEq I] (ρ : Density I) :
      ReplayChain p ρ ρ 0 0
  | stepMove {I J L : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype L]
      (ρ : Density I) (E : KrausFamily I J L) :
      ReplayChain p ρ (E.apply ρ) 0 0
  | stepHistory {I : Type} [Fintype I] [DecidableEq I] (ρ : Density I) (f : I → Qubit) :
      ReplayChain p ρ ((remember f).apply ρ) 0 0
  | stepField {I J L : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype L]
      (ρ : Density I) (E : KrausFamily I J L) {σ : Density J} {r : ℝ}
      (f : normal (E.apply ρ) σ r) :
      ReplayChain p ρ σ 0 r
  | stepVary {I J R : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
      [Fintype R] [DecidableEq R]
      (ρ : Density (R × I)) (D : Frame (R × I) J) {U V : CMatrix I I} (d : Issued p U V) :
      ReplayChain p (D.push (labState d ρ)) (D.push (changed d ρ)) 1 0
  | stepBlank {I : Type} [Fintype I] [DecidableEq I] (ρ : Density I) :
      ReplayChain p ρ (ρ.tensor (basisState (0 : Qubit))) 1 0
  | stepGate {I G J R : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
      [Fintype J] [DecidableEq J] [Fintype R] [DecidableEq R]
      (ρ : Density (R × I)) (A : Frame (R × I) G) (D : Frame (R × I) J) (E : Frame G J)
      {U V : CMatrix I I} (d : Issued p U V)
      (run : E.V * A.V = D.V * ((1 : CMatrix R R) ⊗ₖ U)) :
      ReplayChain p (A.push ρ) (D.push (changed d ρ)) 1 0
  | stepDeployed {I G R : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
      [Fintype R] [DecidableEq R]
      (ρ : Density (R × I)) (A : Frame (R × I) G) {U V : CMatrix I I} (d : Issued p U V) :
      ReplayChain p (A.push ρ) (A.push (changed d ρ)) 1 0
  | stepContact {I G J R L : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
      [Fintype J] [DecidableEq J] [Fintype R] [DecidableEq R] [Fintype L]
      (ρ : Density (R × I)) (A : Frame (R × I) J) {U V : CMatrix I I} (d : Issued p U V)
      (σ : Density G) (E : KrausFamily G J L) {r : ℝ}
      (f : normal (E.apply σ) (A.push (labState d ρ)) r) :
      ReplayChain p σ (A.push (changed d ρ)) 1 r
  | stepReindex {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
      (ρ : Density I) (e : I ≃ J) :
      ReplayChain p ρ ((equivFrame e).push ρ) 0 0
  | stepExpand {I J R : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
      [Fintype R] [DecidableEq R]
      (ρ : Density (R × I)) (D : Frame (R × I) J) {U₁ U₂ : CMatrix I I}
      (h₁ : IsEncoding ((1 : CMatrix R R) ⊗ₖ U₁))
      (h₂ : IsEncoding ((1 : CMatrix R R) ⊗ₖ U₂))
      (h₁₂ : IsEncoding ((1 : CMatrix R R) ⊗ₖ (U₂ * U₁))) :
      ReplayChain p
        (D.push (ρ.encode ((1 : CMatrix R R) ⊗ₖ (U₂ * U₁)) h₁₂))
        (D.push ((ρ.encode ((1 : CMatrix R R) ⊗ₖ U₁) h₁).encode ((1 : CMatrix R R) ⊗ₖ U₂) h₂))
        0 0
  | stepAssociate {I J R : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
      [Fintype R] [DecidableEq R]
      (ρ : Density (R × I)) (D : Frame (R × I) J) {U₁ U₂ : CMatrix I I}
      (h₁ : IsEncoding ((1 : CMatrix R R) ⊗ₖ U₁))
      (h₂ : IsEncoding ((1 : CMatrix R R) ⊗ₖ U₂))
      (h₁₂ : IsEncoding ((1 : CMatrix R R) ⊗ₖ (U₂ * U₁))) :
      ReplayChain p
        (D.push ((ρ.encode ((1 : CMatrix R R) ⊗ₖ U₁) h₁).encode ((1 : CMatrix R R) ⊗ₖ U₂) h₂))
        (D.push (ρ.encode ((1 : CMatrix R R) ⊗ₖ (U₂ * U₁)) h₁₂))
        0 0
  | append {I J K : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
      [Fintype K] [DecidableEq K]
      {ρ : Density I} {σ : Density J} {τ : Density K} {c₁ c₂ : ℕ} {d₁ d₂ : ℝ}
      (a : ReplayChain p ρ σ c₁ d₁) (b : ReplayChain p σ τ c₂ d₂) :
      ReplayChain p ρ τ (c₁ + c₂) (d₁ + d₂)

/-- Soundness interpreter from typed `ReplayChain` into continuation-preserving `Block`. -/
def ReplayChain.toBlock {p : Accuracy} {I J : Type} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] {ρ : Density I} {τ : Density J} {c : ℕ} {d : ℝ}
    (ch : ReplayChain p ρ τ c d) : Block p ρ τ c d := by
  induction ch with
  | nil ρ => exact Block.id p ρ
  | stepMove ρ E => exact Block.ofMove p ρ E
  | stepHistory ρ f => exact Block.ofHistory p ρ f
  | stepField ρ E f => exact Block.ofField p ρ E f
  | stepVary ρ D d => exact Block.ofVary ρ D d
  | stepBlank ρ => exact Block.ofBlank p ρ
  | stepGate ρ A D E d run => exact Block.ofGate ρ A D E d run
  | stepDeployed ρ A d => exact Block.ofDeployed ρ A d
  | stepContact ρ A d σ E f => exact Block.ofContact ρ A d σ E f
  | stepReindex ρ e => exact Block.ofReindex p ρ e
  | stepExpand ρ D h₁ h₂ h₁₂ =>
      exact Block.ofCleanEq p (congrArg D.push (density_encode_kronecker_mul ρ h₁ h₂ h₁₂).symm)
  | stepAssociate ρ D h₁ h₂ h₁₂ =>
      exact Block.ofCleanEq p (congrArg D.push (density_encode_kronecker_mul ρ h₁ h₂ h₁₂))
  | append _ _ iha ihb => exact iha.comp ihb

/-- End-to-end soundness of `ReplayChain`: closing any typed replay derivation with any complete
terminal instrument `M` constructs an explicit `Executed.Runs` witness with exact charge `c`
and normal price `d`. -/
theorem ReplayChain.toRuns {p : Accuracy} {I J O C K : Type} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [Fintype O] [DecidableEq O] [Fintype C] [Fintype K]
    {ρ : Density I} {τ : Density J} {c : ℕ} {d : ℝ}
    (ch : ReplayChain p ρ τ c d) (M : Instrument J O C K) :
    Runs p (deliver M ((ch.toBlock.channel).apply ρ).matrix) (deliver M τ.matrix) c d :=
  ch.toBlock.closeRuns M

/-- Explicit channel-composition theorem for `ReplayChain.append`: the delivered output through
ANY continuation `M` and ANY input matrix `X : CMatrix I I` composes the Kraus channels cleanly. -/
theorem ReplayChain.append_channel_map {p : Accuracy} {I J K : Type}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]
    {ρ : Density I} {σ : Density J} {τ : Density K} {c₁ c₂ : ℕ} {d₁ d₂ : ℝ}
    (a : ReplayChain p ρ σ c₁ d₁) (b : ReplayChain p σ τ c₂ d₂) (X : CMatrix I I) :
    krausMap (a.append b).toBlock.channel.op X =
      krausMap b.toBlock.channel.op (krausMap a.toBlock.channel.op X) :=
  compKraus_map a.toBlock.channel b.toBlock.channel X

end SixBirdsBH.Closure.Smoothness.ExecutedReplay
