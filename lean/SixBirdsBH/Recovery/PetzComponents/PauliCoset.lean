import SixBirdsBH.Recovery.FormationEncoding
import SixBirdsBH.Evaporation.Formation
import SixBirdsBH.Evaporation.StabilizerCut
import SixBirdsBH.Evaporation.PauliArithmetic
import Mathlib.Tactic

noncomputable section
open scoped BigOperators Matrix Kronecker

namespace P2OriginalPauliCoset
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Prediction

variable {D F Z : Type*} [Fintype D] [DecidableEq D]
  [Fintype F] [DecidableEq F] [Fintype Z] [DecidableEq Z]

-- The formation register is identity, not a selected formation input.
def sourcePauli (p : Pauli D) (s : Z → Bool) : Pauli (ClassicalWires D F Z) :=
  p.join ((identityPauli F).join (zPauli s))

def prepared (P : CMatrix (Basis D) (Basis D)) :
    CMatrix (Basis (ClassicalWires D F Z)) (Basis (ClassicalWires D F Z)) :=
  (P ⊗ₖ ((1 : CMatrix (Basis F) (Basis F)) ⊗ₖ
    (basisState (zeroWord Z)).matrix).submatrix (sumBasisEquiv F Z) (sumBasisEquiv F Z)).submatrix
      (sumBasisEquiv D (F ⊕ Z)) (sumBasisEquiv D (F ⊕ Z))

theorem basis_projectors_sum {I : Type*} [Fintype I] [DecidableEq I] :
    (∑ i : I, (basisState i).matrix) = (1 : CMatrix I I) := by
  classical
  ext a b
  by_cases h : a = b <;>
    simp [Matrix.sum_apply, basisState, Density.pure, Matrix.vecMulVec, Matrix.one_apply, h, eq_comm]

theorem formation_basis_split (f : F → Bool) :
    (basisState (flagWord (formationFlags (Z := Z) f))).matrix =
      ((basisState (flagWord f)).matrix ⊗ₖ (basisState (zeroWord Z)).matrix).submatrix
        (sumBasisEquiv F Z) (sumBasisEquiv F Z) := by
  classical
  have hh (w : Basis (F ⊕ Z)) :
      w = flagWord (formationFlags (Z := Z) f) ↔
        (fun x => w (.inl x)) = flagWord f ∧
        (fun z => w (.inr z)) = zeroWord Z := by
    constructor
    · intro h
      subst w
      exact ⟨rfl, rfl⟩
    · rintro ⟨hf, hz⟩
      funext x
      cases x with
      | inl x => exact congrFun hf x
      | inr z => exact congrFun hz z
  ext a b
  simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, sumBasisEquiv,
    basisState, Density.pure, Matrix.vecMulVec_apply, Pi.star_apply, hh]
  split_ifs <;> simp_all

-- No state restriction: this is the actual complete hidden-formation average
-- before the scalar 1/f is supplied by uniformFamily_map.
theorem preparation_sum (P : CMatrix (Basis D) (Basis D)) :
    (∑ f : F → Bool, krausMap (diaryPreparationChannel (D := D) (Z := Z) f).op P) =
      prepared (F := F) (Z := Z) P := by
  classical
  have hs : (∑ f : F → Bool, (basisState (flagWord f)).matrix) =
      (1 : CMatrix (Basis F) (Basis F)) := by
    calc
      _ = ∑ f : F → Bool, (basisState (flagWordEquiv F f)).matrix := by
        simp only [flagWordEquiv_apply]
      _ = ∑ i : Basis F, (basisState i).matrix :=
        (flagWordEquiv F).sum_comp (fun i => (basisState i).matrix)
      _ = _ := basis_projectors_sum
  simp_rw [diaryPreparationChannel, appendBasisFamily_map, formation_basis_split]
  ext a b
  simp only [prepared, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.sum_apply]
  rw [← Finset.mul_sum, ← Finset.sum_mul]
  have he := congrArg (fun M => M
    ((sumBasisEquiv F Z) ((sumBasisEquiv D (F ⊕ Z)) a).2).1
    ((sumBasisEquiv F Z) ((sumBasisEquiv D (F ⊕ Z)) b).2).1) hs
  simp only [Matrix.sum_apply] at he
  exact congrArg (fun x : ℂ =>
    P ((sumBasisEquiv D (F ⊕ Z)) a).1 ((sumBasisEquiv D (F ⊕ Z)) b).1 *
      (x * (basisState (zeroWord Z)).matrix
        ((sumBasisEquiv F Z) ((sumBasisEquiv D (F ⊕ Z)) a).2).2
        ((sumBasisEquiv F Z) ((sumBasisEquiv D (F ⊕ Z)) b).2).2)) he

theorem sourcePauli_entry (p : Pauli D) (s : Z → Bool)
    (d e : Basis D) (f g : Basis F) (z w : Basis Z) :
    (sourcePauli (F := F) p s).matrix (Sum.elim d (Sum.elim f z))
      (Sum.elim e (Sum.elim g w)) =
      p.matrix d e * ((1 : CMatrix (Basis F) (Basis F)) f g * (zPauli s).matrix z w) := by
  have hp := congrArg (fun M => M (d, Sum.elim f z) (e, Sum.elim g w))
    (Pauli.join_matrix p ((identityPauli F).join (zPauli s)))
  have hs := congrArg (fun M => M (f, z) (g, w))
    (Pauli.join_matrix (identityPauli F) (zPauli s))
  simp only [relocate, Matrix.submatrix_apply, sumBasisEquiv, Equiv.coe_fn_symm_mk,
    Matrix.kronecker_apply] at hp hs
  change (p.join ((identityPauli F).join (zPauli s))).matrix _ _ = _
  rw [hp, hs, identityPauli_matrix]

-- The expansion uses ONLY spectator Z labels, not all formation labels.
theorem sourcePauli_sum (p : Pauli D) :
    (∑ s : Z → Bool, (sourcePauli (F := F) p s).matrix) =
      (Fintype.card (Basis Z) : ℂ) • prepared (F := F) (Z := Z) p.matrix := by
  classical
  ext a b
  obtain ⟨⟨d, f, z⟩, rfl⟩ := (physicalSeedEquiv (D := D) (F := F) (Z := Z)).symm.surjective a
  obtain ⟨⟨e, g, w⟩, rfl⟩ := (physicalSeedEquiv (D := D) (F := F) (Z := Z)).symm.surjective b
  have hz := congrArg (fun M => M z w) (zero_density_z_expansion (W := Z))
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at hz
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  dsimp only [physicalSeedEquiv, Equiv.trans, Equiv.prodCongr, Equiv.refl,
    Equiv.symm, sumBasisEquiv]
  change (∑ s : Z → Bool, (sourcePauli (F := F) p s).matrix
    (Sum.elim d (Sum.elim f z)) (Sum.elim e (Sum.elim g w))) =
      (Fintype.card (Basis Z) : ℂ) *
        (p.matrix d e * ((1 : CMatrix (Basis F) (Basis F)) f g *
          (basisState (zeroWord Z)).matrix z w))
  simp only [sourcePauli_entry]
  rw [← Finset.mul_sum, ← Finset.mul_sum, hz]
  ring

variable {n : ℕ} {order : ClassicalWires D F Z ≃ Fin n}

def evolvedPauli (S : LegalSchedule order) (t : ℕ) (p : Pauli D) (s : Z → Bool) :
    Pauli (ClassicalWires D F Z) :=
  Classical.choose ((S.cumulative_isClifford t).2 (sourcePauli (F := F) p s))

theorem evolvedPauli_conjugation (S : LegalSchedule order) (t : ℕ)
    (p : Pauli D) (s : Z → Bool) :
    S.cumulative t * (sourcePauli (F := F) p s).matrix * (S.cumulative t)ᴴ =
      (evolvedPauli S t p s).matrix :=
  Classical.choose_spec ((S.cumulative_isClifford t).2 (sourcePauli (F := F) p s))

theorem conditioned_physical_map (S : LegalSchedule order) (t : ℕ)
    (f : F → Bool) (P : CMatrix (Basis D) (Basis D)) :
    krausMap (conditionedPhysicalChannel S t f).op P =
      S.cumulative t * krausMap (diaryPreparationChannel (D := D) (Z := Z) f).op P *
        (S.cumulative t)ᴴ := by
  rw [conditionedPhysicalChannel, KrausFamily.comp_map]
  simp only [krausMap, isometryFamily, Fintype.sum_unique]

-- Actual original Φ on every diary Pauli, including non-diagonal Paulis.
theorem physical_pauli_expansion (S : LegalSchedule order) (t : ℕ) (p : Pauli D) :
    krausMap (physicalEncodingChannel S t).op p.matrix =
      ((Fintype.card (F → Bool) : ℂ)⁻¹ * (Fintype.card (Basis Z) : ℂ)⁻¹) •
        ∑ s : Z → Bool, (evolvedPauli S t p s).matrix := by
  have hz : (Fintype.card (Basis Z) : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hp : prepared (F := F) (Z := Z) p.matrix =
      (Fintype.card (Basis Z) : ℂ)⁻¹ •
        ∑ s : Z → Bool, (sourcePauli (F := F) p s).matrix := by
    rw [sourcePauli_sum, smul_smul, inv_mul_cancel₀ hz, one_smul]
  rw [physicalEncodingChannel, uniformFamily_map]
  simp_rw [conditioned_physical_map]
  rw [← Matrix.sum_mul, ← Matrix.mul_sum, preparation_sum, hp,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul, smul_smul]
  congr 1
  apply Finset.sum_congr rfl
  intro s _
  exact evolvedPauli_conjugation S t p s

def selectedCut {W : Type*} [DecidableEq W] (A : Finset W) : W ≃ (Selected A ⊕ Unselected A) where
  toFun w := if h : w ∈ A then .inl ⟨w, h⟩ else .inr ⟨w, h⟩
  invFun := Sum.elim Subtype.val Subtype.val
  left_inv w := by by_cases h : w ∈ A <;> simp [h]
  right_inv w := by
    rcases w with ⟨w, h⟩ | ⟨w, h⟩ <;> simp [h]

theorem selected_chart {W : Type*} [Fintype W] [DecidableEq W] (A : Finset W) :
    cutBasisEquiv (selectedCut A) = physicalSelectionChart A := by
  apply Equiv.ext
  intro w
  rfl

def cutPauli (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (p : Pauli D) (s : Z → Bool) :
    Pauli (Selected (accessSet (order := order) c J) ⊕ Unselected (accessSet (order := order) c J)) :=
  (evolvedPauli S c.val p s).relabel (selectedCut (accessSet (order := order) c J))

theorem source_column_partialTrace (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (p : Pauli D) (s : Z → Bool) :
    partialTraceRight (relocate (physicalSelectionChart (accessSet (order := order) c J))
      (evolvedPauli S c.val p s).matrix) =
      if (cutPauli S c J p s).rightPart.TrivialBits then
        (Fintype.card (Basis (Unselected (accessSet (order := order) c J))) : ℂ) •
          (cutPauli S c J p s).leftPart.matrix else 0 := by
  have he := pauli_cut_trace (cutPauli S c J p s)
  have hc : relocate (sumBasisEquiv _ _) (cutPauli S c J p s).matrix =
      relocate (physicalSelectionChart (accessSet (order := order) c J))
        (evolvedPauli S c.val p s).matrix := by
    rw [cutPauli, Pauli.relabel_matrix, relocate_trans]
    exact congrArg (fun e => relocate e (evolvedPauli S c.val p s).matrix)
      (selected_chart (accessSet (order := order) c J))
  rw [hc] at he
  exact he

-- Actual original N, with its unchanged full formation mixture and cut.
-- No injectivity, recovery, Xi=0, or desired singular-value premise occurs.
theorem access_pauli_expansion (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (p : Pauli D) :
    krausMap (accessEncodingChannel S c J).op p.matrix =
      ((Fintype.card (F → Bool) : ℂ)⁻¹ * (Fintype.card (Basis Z) : ℂ)⁻¹) •
        ∑ s : Z → Bool, if (cutPauli S c J p s).rightPart.TrivialBits then
          (Fintype.card (Basis (Unselected (accessSet (order := order) c J))) : ℂ) •
            (cutPauli S c J p s).leftPart.matrix else 0 := by
  rw [accessEncodingChannel_partialTrace, physical_pauli_expansion]
  change partialTraceRight (relocate (physicalSelectionChart (accessSet (order := order) c J)) _) = _
  rw [relocate_smul, relocate_sum, partialTrace_smul, partialTrace_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro s _
  exact source_column_partialTrace S c J p s

theorem source_label_iff (p q : Pauli D) (s t : Z → Bool) :
    ((sourcePauli (F := F) p s).x = (sourcePauli (F := F) q t).x ∧
      (sourcePauli (F := F) p s).z = (sourcePauli (F := F) q t).z) ↔
      p.x = q.x ∧ p.z = q.z ∧ s = t := by
  constructor
  · rintro ⟨hx, hz⟩
    exact ⟨funext (fun d => congrFun hx (.inl d)),
      funext (fun d => congrFun hz (.inl d)),
      funext (fun z => congrFun hz (.inr (.inr z)))⟩
  · rintro ⟨hx, hz, hs⟩
    constructor <;> funext w <;> rcases w with d | (f | z) <;>
      simp [sourcePauli, Pauli.join, identityPauli, zPauli, hx, hz, hs]

theorem evolvedPauli_hs_zero (S : LegalSchedule order) (t : ℕ) (p q : Pauli D)
    (s u : Z → Bool) (h : ¬ (p.x = q.x ∧ p.z = q.z ∧ s = u)) :
    Matrix.trace ((evolvedPauli S t p s).matrixᴴ * (evolvedPauli S t q u).matrix) = 0 := by
  rw [← evolvedPauli_conjugation, ← evolvedPauli_conjugation,
    encoding_hs_trace _ _ _ (S.cumulative_isClifford t).1, Pauli.hs_trace,
    if_neg (fun he => h ((source_label_iff p q s u).mp he)), mul_zero]

-- This identity retains the actual sign/phase of each accessible Pauli.
theorem supported_cut_pairing {R B : Type*} [Fintype R] [DecidableEq R]
    [Fintype B] [DecidableEq B] (p q : Pauli (R ⊕ B))
    (hp : p.rightPart.TrivialBits) (hq : q.rightPart.TrivialBits) :
    Matrix.trace (p.leftPart.matrixᴴ * q.leftPart.matrix) * Fintype.card (Basis B) =
      Matrix.trace (p.matrixᴴ * q.matrix) := by
  have he := relocate_trace (sumBasisEquiv R B) (p.matrixᴴ * q.matrix)
  rw [relocate_mul, relocate_adjoint, Pauli.split_matrix, Pauli.split_matrix,
    rightPauli_identity _ hp, rightPauli_identity _ hq, Matrix.conjTranspose_kronecker,
    ← Matrix.mul_kronecker_mul, Matrix.conjTranspose_one, Matrix.one_mul,
    Matrix.trace_kronecker, Matrix.trace_one] at he
  exact he

theorem cutPauli_hs_trace (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (p q : Pauli D) (s t : Z → Bool) :
    Matrix.trace ((cutPauli S c J p s).matrixᴴ * (cutPauli S c J q t).matrix) =
      Matrix.trace ((evolvedPauli S c.val p s).matrixᴴ * (evolvedPauli S c.val q t).matrix) := by
  rw [cutPauli, cutPauli, Pauli.relabel_matrix, Pauli.relabel_matrix,
    ← relocate_adjoint, ← relocate_mul, relocate_trace]

-- Distinct diary binary labels or distinct spectator labels cannot overlap
-- among actual surviving accessible matrix columns.
theorem surviving_columns_orthogonal (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (p q : Pauli D) (s t : Z → Bool)
    (hp : (cutPauli S c J p s).rightPart.TrivialBits)
    (hq : (cutPauli S c J q t).rightPart.TrivialBits)
    (h : ¬ (p.x = q.x ∧ p.z = q.z ∧ s = t)) :
    Matrix.trace ((cutPauli S c J p s).leftPart.matrixᴴ *
      (cutPauli S c J q t).leftPart.matrix) = 0 := by
  have he := supported_cut_pairing (cutPauli S c J p s) (cutPauli S c J q t) hp hq
  rw [cutPauli_hs_trace, evolvedPauli_hs_zero S c.val p q s t h] at he
  have hd : (Fintype.card (Basis (Unselected (accessSet (order := order) c J))) : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  exact (mul_eq_zero.mp he).resolve_right hd

theorem accessible_column_hs_self (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (p : Pauli D) (s : Z → Bool) :
    Matrix.trace ((cutPauli S c J p s).leftPart.matrixᴴ *
      (cutPauli S c J p s).leftPart.matrix) =
        (Fintype.card (Basis (Selected (accessSet (order := order) c J))) : ℂ) := by
  rw [(cutPauli S c J p s).leftPart.isometry, Matrix.trace_one]

theorem zPauli_zero_diagonal (s : Z → Bool) :
    (zPauli s).matrix (zeroWord Z) (zeroWord Z) = 1 := by
  rw [zPauli_matrix]
  change (∏ z : Z, qubitPauli false (s z) 0 0) = 1
  apply Finset.prod_eq_one
  intro z _
  cases s z <;> norm_num [qubitPauli, zMatrix]

-- The signed whole-output spectator subgroup cannot contain -I. This is
-- earned by returning to an actual +1 input diagonal, not a binary quotient.
theorem spectator_no_negative_identity (S : LegalSchedule order) (t : ℕ) (s : Z → Bool) :
    (evolvedPauli S t (identityPauli D) s).matrix ≠
      -(1 : CMatrix (Basis (ClassicalWires D F Z)) (Basis (ClassicalWires D F Z))) := by
  intro h
  let U := S.cumulative t
  let A := (sourcePauli (F := F) (identityPauli D) s).matrix
  have hu : Uᴴ * U = 1 := (S.cumulative_isClifford t).1
  have he : U * A * Uᴴ = -1 := (evolvedPauli_conjugation S t (identityPauli D) s).trans h
  have hb := congrArg (fun M => Uᴴ * M * U) he
  have hl : Uᴴ * (U * A * Uᴴ) * U = A := by
    calc
      _ = (Uᴴ * U) * A * (Uᴴ * U) := by noncomm_ring
      _ = A := by rw [hu]; simp
  have hr : Uᴴ * (-1) * U = -(1 : CMatrix (Basis (ClassicalWires D F Z)) _) := by
    calc
      _ = -(Uᴴ * U) := by noncomm_ring
      _ = -1 := by rw [hu]
  change Uᴴ * (U * A * Uᴴ) * U = Uᴴ * (-1) * U at hb
  rw [hl, hr] at hb
  let v : Basis (ClassicalWires D F Z) :=
    Sum.elim (zeroWord D) (Sum.elim (zeroWord F) (zeroWord Z))
  have hv := congrArg (fun M => M v v) hb
  change (sourcePauli (F := F) (identityPauli D) s).matrix
    (Sum.elim (zeroWord D) (Sum.elim (zeroWord F) (zeroWord Z)))
    (Sum.elim (zeroWord D) (Sum.elim (zeroWord F) (zeroWord Z))) =
      (-(1 : CMatrix (Basis (ClassicalWires D F Z)) _)) v v at hv
  rw [sourcePauli_entry, identityPauli_matrix, zPauli_zero_diagonal] at hv
  norm_num [v] at hv

end P2OriginalPauliCoset

#print axioms P2OriginalPauliCoset.sourcePauli
#print axioms P2OriginalPauliCoset.prepared
#print axioms P2OriginalPauliCoset.basis_projectors_sum
#print axioms P2OriginalPauliCoset.formation_basis_split
#print axioms P2OriginalPauliCoset.preparation_sum
#print axioms P2OriginalPauliCoset.sourcePauli_entry
#print axioms P2OriginalPauliCoset.sourcePauli_sum
#print axioms P2OriginalPauliCoset.evolvedPauli
#print axioms P2OriginalPauliCoset.evolvedPauli_conjugation
#print axioms P2OriginalPauliCoset.conditioned_physical_map
#print axioms P2OriginalPauliCoset.physical_pauli_expansion
#print axioms P2OriginalPauliCoset.selectedCut
#print axioms P2OriginalPauliCoset.selected_chart
#print axioms P2OriginalPauliCoset.cutPauli
#print axioms P2OriginalPauliCoset.source_column_partialTrace
#print axioms P2OriginalPauliCoset.access_pauli_expansion
#print axioms P2OriginalPauliCoset.source_label_iff
#print axioms P2OriginalPauliCoset.evolvedPauli_hs_zero
#print axioms P2OriginalPauliCoset.supported_cut_pairing
#print axioms P2OriginalPauliCoset.cutPauli_hs_trace
#print axioms P2OriginalPauliCoset.surviving_columns_orthogonal
#print axioms P2OriginalPauliCoset.accessible_column_hs_self
#print axioms P2OriginalPauliCoset.zPauli_zero_diagonal
#print axioms P2OriginalPauliCoset.spectator_no_negative_identity
