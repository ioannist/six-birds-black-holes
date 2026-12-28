import SixBirdsBH.Closure.Approximate.PolarReceiverAlignment
import SixBirdsBH.Closure.Approximate.PolarReceiverMetric
import SixBirdsBH.Recovery.LogicalEncoding

/-! The finite receiver's ideal-channel comparison is on the original diary
preparation, the first emitted cell and the actual remaining Hole. -/
noncomputable section
open scoped BigOperators Matrix MatrixOrder ComplexOrder Kronecker Matrix.Norms.L2Operator

namespace SixBirdsBH.Closure.Approximate.PolarReceiverChannel
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Prediction SixBirdsBH.Recovery
open SixBirdsBH.Limits.NativePurityLower SixBirdsBH.Limits.NativeWordSource
open SixBirdsBH.Replica.Scrambling NativeLaw SelectedEntropy127 SelectedReferencePurity
open SelectedReferenceDefect PolarReceiverSpectrum PolarReceiverAlignment PolarReceiverMetric

abbrev Diary := Basis (Fin 1)
abbrev FirstCell := Basis (Radiation emissionOrder 1)
abbrev Inside := Basis (Hole emissionOrder 1)

private def preparedSource {L : ℕ} (x : History emissionOrder L) :
    KrausFamily Diary (Basis (Physical (Fin 126))) (Unit × Unit) :=
  (diaryPreparationChannel (D:=Fin 1) (Z:=Fin 126) (fun i : Fin 0 => Fin.elim0 i)).comp
    (isometryFamily ((nativeSampledSchedule emissionOrder x).prefixMatrix 1)
      ((nativeSampledSchedule emissionOrder x).prefix_isometry 1))

/-- The actual prepare-and-evolve isometry, in the order B then Hole. -/
def sourceIsometry {L : ℕ} (x : History emissionOrder L) : CMatrix (FirstCell × Inside) Diary :=
  ((preparedSource x).op ((),())).submatrix
    (cutBasisEquiv (physicalCut emissionOrder 1)).symm id

theorem source_isometry {L : ℕ} (x : History emissionOrder L) :
    IsEncoding (sourceIsometry x) := by
  let M := (preparedSource x).op ((),())
  let e := (cutBasisEquiv (physicalCut emissionOrder 1)).symm
  have hM : Mᴴ*M = 1 := by
    simpa only [Fintype.sum_prod_type,Fintype.sum_unique] using (preparedSource x).complete
  change (M.submatrix e id)ᴴ * M.submatrix e id = 1
  rw [Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv _ _ _ e,hM]
  rfl

private theorem bell_weight :
    bellCoefficient Diary * star (bellCoefficient Diary) = (1/2 : ℂ) := by
  have hcard : Fintype.card Diary = 2 := by simp [Diary,Basis,Qubit]
  change bellCoefficient Diary * (starRingEnd ℂ) (bellCoefficient Diary) = _
  rw [bellCoefficient_sq,hcard]
  norm_num

private theorem bell_real : star (bellCoefficient Diary) = bellCoefficient Diary := by
  simp [bellCoefficient]

/-- Arrange normalized Choi amplitudes as rows (Ref, B) and columns Hole. -/
def choiColumns {D B H : Type*} [Fintype D] (M : CMatrix (B × H) D) : CMatrix (D × B) H :=
  fun a h => bellCoefficient D * M (a.2,h) a.1

private theorem single_kraus_bell_entry {D O : Type*} [Fintype D] [DecidableEq D] [Nonempty D]
    [Fintype O] [DecidableEq O] (C : KrausFamily D O (Unit × Unit)) (r s : D) (o p : O) :
    ((C.withReference D).apply (bellDensity D)).matrix (r,o) (s,p) =
      (bellCoefficient D * C.op ((),()) o r) * star (bellCoefficient D * C.op ((),()) p s) := by
  rw [C.withReference_entry,Fintype.sum_prod_type]
  simp only [Fintype.sum_unique]
  simp [bellDensity,Density.pure,Matrix.vecMulVec,bellKet,ite_mul,apply_ite]
  ring

private theorem single_kraus_cut_choi {D O B H : Type*} [Fintype D] [DecidableEq D] [Nonempty D]
    [Fintype O] [DecidableEq O] [Fintype B] [DecidableEq B] [Fintype H] [DecidableEq H]
    (C : KrausFamily D O (Unit × Unit)) (e : O ≃ B × H) :
    (((C.withReference D).apply (bellDensity D)).reindex
      ((Equiv.prodCongr (Equiv.refl D) e).trans (Equiv.prodAssoc _ _ _).symm)).matrix =
      IsometricCut.pureMatrix (choiColumns ((C.op ((),())).submatrix e.symm id)) := by
  ext ⟨⟨r,b⟩,h⟩ ⟨⟨s,c⟩,k⟩
  change ((C.withReference D).apply (bellDensity D)).matrix (r,e.symm (b,h)) (s,e.symm (c,k)) = _
  rw [single_kraus_bell_entry]
  simp only [IsometricCut.pureMatrix,Matrix.vecMulVec_apply,Pi.star_apply,choiColumns,
    Matrix.submatrix_apply,id_eq]

private theorem prepared_choi {L : ℕ} (x : History emissionOrder L) :
    receiverJoint x = (((preparedSource x).withReference Diary).apply (bellDensity Diary)).reindex
      ((Equiv.prodCongr (Equiv.refl Diary) (cutBasisEquiv (physicalCut emissionOrder 1))).trans
        (Equiv.prodAssoc _ _ _).symm) := by
  let C := preparedSource x
  have hC : (C.withReference Diary).apply (bellDensity Diary) =
      (physicalEvolution
        (quantumScheduleInitial (D:=Fin 1) (Z:=Fin 126) (fun i : Fin 0 => Fin.elim0 i))
        ((nativeSampledSchedule emissionOrder x).prefixMatrix 1)
        ((nativeSampledSchedule emissionOrder x).prefix_isometry 1)).reindex
      (Equiv.prodComm _ _) := by
    unfold C preparedSource
    rw [KrausFamily.comp_reference_apply,diaryPreparationChannel_choi,isometryFamily_reference]
    unfold physicalEvolution
    rw [density_reindex_encode]
    apply density_ext
    simp only [Density.encode]
    rw [physical_unitary_swap]
  change receiverJoint x = ((C.withReference Diary).apply (bellDensity Diary)).reindex _
  rw [hC,density_reindex_trans]
  rfl

theorem source_choi {L : ℕ} (x : History emissionOrder L) :
    (receiverJoint x).matrix = IsometricCut.pureMatrix (choiColumns (sourceIsometry x)) := by
  rw [sourceIsometry,prepared_choi]
  exact single_kraus_cut_choi _ _

/-- Add the Bell pair B–A while putting the unknown diary in D′ and zero
in the remaining Hole cells. This is the named comparison isometry. -/
def idealIsometry : CMatrix (FirstCell × Inside) Diary :=
  fun a r => bellCoefficient Diary * namedOutput a.2 (r,a.1)

theorem ideal_isometry : IsEncoding idealIsometry := by
  have hcard : Fintype.card FirstCell = 2 := by
    have hr := radiation_card emissionOrder 1 (by decide)
    simp [FirstCell,Basis,Qubit,hr]
  have hcol : namedOutputᴴ * namedOutput = 1 := named_output_isometry
  ext i j
  change (idealIsometryᴴ * idealIsometry) i j = (1 : CMatrix Diary Diary) i j
  have hterm (b : FirstCell) (h : Inside) :
      star (bellCoefficient Diary * namedOutput h (i,b)) *
        (bellCoefficient Diary * namedOutput h (j,b)) =
      (1/2 : ℂ) * (star (namedOutput h (i,b)) * namedOutput h (j,b)) := by
    rw [← bell_weight,star_mul]
    ring
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  change (∑ b : FirstCell, ∑ h : Inside, star (bellCoefficient Diary * namedOutput h (i,b)) *
    (bellCoefficient Diary * namedOutput h (j,b))) = _
  simp_rw [hterm,← Finset.mul_sum]
  have hb (b : FirstCell) :
      (∑ h, star (namedOutput h (i,b)) * namedOutput h (j,b)) =
        (1 : CMatrix Diary Diary) i j := by
    have h := congrArg (fun M : CMatrix (Diary × FirstCell) (Diary × FirstCell) => M (i,b) (j,b)) hcol
    simpa [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.one_apply] using h
  simp_rw [hb,Finset.sum_const,Finset.card_univ,hcard,two_nsmul]
  ring

private theorem ideal_choi :
    (choiColumns idealIsometry)ᵀ = (1/2 : ℝ) • namedOutput := by
  ext h ⟨r,b⟩
  simp only [Matrix.transpose_apply,choiColumns,idealIsometry,Matrix.smul_apply,Complex.real_smul]
  have hw := bell_weight
  rw [bell_real] at hw
  rw [← mul_assoc,hw]
  norm_num

/-- Apply the prescribed column-aligning unitary only to the actual Hole. -/
def alignedIsometry {L : ℕ} (x : History emissionOrder L) (V : Matrix.unitaryGroup Inside ℂ) :
    CMatrix (FirstCell × Inside) Diary :=
  ((1 : CMatrix FirstCell FirstCell) ⊗ₖ V.val) * sourceIsometry x

private theorem aligned_isometry {L : ℕ} (x : History emissionOrder L)
    (V : Matrix.unitaryGroup Inside ℂ) : IsEncoding (alignedIsometry x V) := by
  have hlocal : IsEncoding ((1 : CMatrix FirstCell FirstCell) ⊗ₖ V.val) :=
    local_product_isometry _ _ (by simp [IsEncoding]) V.property.1
  have hm : (sourceIsometry x)ᴴ * sourceIsometry x = 1 := source_isometry x
  change (alignedIsometry x V)ᴴ * alignedIsometry x V = 1
  simp only [alignedIsometry,Matrix.conjTranspose_mul,← Matrix.mul_assoc]
  rw [Matrix.mul_assoc (sourceIsometry x)ᴴ,hlocal,Matrix.mul_one,hm]

private theorem aligned_choi {L : ℕ} (x : History emissionOrder L)
    (V : Matrix.unitaryGroup Inside ℂ) :
    (choiColumns (alignedIsometry x V))ᵀ = V.val * (choiColumns (sourceIsometry x))ᵀ := by
  ext h ⟨r,b⟩
  simp only [Matrix.transpose_apply,choiColumns,alignedIsometry,Matrix.mul_apply,
    Fintype.sum_prod_type,Matrix.kronecker_apply,Matrix.one_apply,ite_mul,one_mul,zero_mul]
  rw [Finset.sum_eq_single b]
  · simp only [if_true]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

private theorem choi_overlap {D B H : Type*} [Fintype D] [Fintype B] [Fintype H]
    (M N : CMatrix (B × H) D) (hw : bellCoefficient D * star (bellCoefficient D) = (1/2 : ℂ)) :
    (Matrix.trace (((choiColumns N)ᵀ)ᴴ * (choiColumns M)ᵀ)).re =
      (Matrix.trace (Nᴴ*M)).re / 2 := by
  have h (r : D) (b : B) (k : H) :
      star (bellCoefficient D * N (b,k) r) * (bellCoefficient D * M (b,k) r) =
        (1/2 : ℂ) * (star (N (b,k) r) * M (b,k) r) := by
    rw [← hw,star_mul]
    ring
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
    Matrix.transpose_apply,choiColumns,Fintype.sum_prod_type]
  simp_rw [h,← Finset.mul_sum]
  norm_num [Complex.mul_re]
  ring

def entranceDefect {L : ℕ} (x : History emissionOrder L) : ℝ :=
  referenceTraceDefect emissionOrder x 1 (physicalCut emissionOrder 1) (fun i => Fin.elim0 i)

/-- The calibrated receiver, before native synthesis and field implementation,
is within half induced trace-norm distance sqrt (2*x) of the ideal for
every finite external reference. All completions of the specified polar
column action have this guarantee on the original diary isometry. -/
theorem first_cell_uniform_channel {L : ℕ} (x : History emissionOrder L)
    (hx : entranceDefect x ≤ 1/64) :
    let Z := choiColumns (sourceIsometry x)
    let Q := Zᵀ * (CFC.sqrt (receiverJoint x).marginalRight.matrixᵀ)⁻¹
    (∃ V : Matrix.unitaryGroup Inside ℂ, V.val * Q = namedOutput) ∧
    ∀ (V : Matrix.unitaryGroup Inside ℂ), V.val * Q = namedOutput →
      ∀ (R : Type*) [Fintype R] [DecidableEq R] (X : CMatrix (Diary × R) (Diary × R)),
        referenceDistance (alignedIsometry x V) idealIsometry X ≤ Real.sqrt (2*entranceDefect x) * traceNorm X ∧
          referenceDistance (alignedIsometry x V) idealIsometry X ≤ (1/4 : ℝ) * traceNorm X := by
  dsimp only
  have hc : Fintype.card Diary = 2 := by simp [Diary,Basis,Qubit]
  obtain ⟨hExists,hOverlap⟩ :=
    first_cell_alignment_given_columns x _ (source_choi x) hx
  refine ⟨hExists,?_⟩
  intro V hV R _ _ X
  have ho : (Matrix.trace (idealIsometryᴴ * alignedIsometry x V)).re / 2 =
      alignedOverlap V (choiColumns (sourceIsometry x)) := by
    rw [← choi_overlap _ _ bell_weight,ideal_choi,aligned_choi]
    rfl
  have hov := (hOverlap V hV).2
  rw [← ho] at hov
  change 1 - entranceDefect x / 2 ≤ _ at hov
  have hs : (Fintype.card Diary : ℝ) * (1 - entranceDefect x / 2) ≤
      (Matrix.trace (idealIsometryᴴ * alignedIsometry x V)).re := by
    rw [hc]
    push_cast
    linarith
  have hd := isometry_opNorm_of_overlap _ _ (aligned_isometry x V) ideal_isometry hs
  rw [hc] at hd
  change ‖alignedIsometry x V - idealIsometry‖ ≤ Real.sqrt (2*entranceDefect x) at hd
  have ht := reference_distance_le _ _ (aligned_isometry x V) ideal_isometry X
  have hX := traceNorm_nonneg_all X
  have hhalf := ht.trans (mul_le_mul_of_nonneg_right hd hX)
  have hquarter : Real.sqrt (2*entranceDefect x) ≤ 1/4 := by
    rw [Real.sqrt_le_left (by norm_num)]
    linarith
  exact ⟨hhalf,hhalf.trans (mul_le_mul_of_nonneg_right hquarter hX)⟩

#print axioms source_isometry
#print axioms source_choi
#print axioms ideal_isometry
#print axioms first_cell_uniform_channel

end SixBirdsBH.Closure.Approximate.PolarReceiverChannel
