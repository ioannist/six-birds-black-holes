import SixBirdsBH.Closure.Approximate.PolarReceiverChannel
import SixBirdsBH.Closure.Approximate.PolarReceiverScan

/-! The prescribed completion on the actual 127-qubit circuit. The calibration
reads the known source word and does not read the logical diary input. -/
noncomputable section
open scoped Matrix MatrixOrder ComplexOrder

namespace SixBirdsBH.Closure.Approximate.PolarReceiverCalibration
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Prediction
open NativeLaw SelectedEntropy127 PolarReceiverAlignment PolarReceiverSpectrum
open PolarReceiverChannel PolarReceiverScan PolarReceiverMetric SixBirdsBH.Replica.Scrambling

private def numberedColumns {P H : Type*} {p n : ℕ} (a : H ≃ Fin n) (b : P ≃ Fin p)
    (Q : CMatrix H P) : CMatrix (Fin n) (Fin p) :=
  Q.submatrix a.symm b.symm

private theorem numbered_isometry {P H : Type*} [Fintype H] [DecidableEq P]
    {p n : ℕ} (a : H ≃ Fin n) (b : P ≃ Fin p) (Q : CMatrix H P) (hQ : IsEncoding Q) :
    IsEncoding (numberedColumns a b Q) := by
  change (Q.submatrix a.symm b.symm)ᴴ * Q.submatrix a.symm b.symm = 1
  rw [Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv _ _ _ a.symm,hQ,
    Matrix.submatrix_one_equiv]

private def numberedAlignment {P H : Type*} [Fintype H] [DecidableEq H] {p n : ℕ}
    (a : H ≃ Fin n) (b : P ≃ Fin p) (Q E : CMatrix H P) : Matrix.unitaryGroup H ℂ :=
  let U := scanAlignment (numberedColumns a b Q) (numberedColumns a b E)
  ⟨relocate a.symm U.val,Matrix.mem_unitaryGroup_iff'.mpr (relocate_isometry a.symm U.val U.property.1)⟩

private theorem numbered_alignment_columns {P H : Type*} [Fintype H] [DecidableEq H] [DecidableEq P]
    {p n : ℕ} (a : H ≃ Fin n) (b : P ≃ Fin p) (Q E : CMatrix H P)
    (hp : p ≤ n) (hQ : IsEncoding Q) (hE : IsEncoding E) :
    (numberedAlignment a b Q E).val * Q = E := by
  let M := (scanAlignment (numberedColumns a b Q) (numberedColumns a b E)).val
  have hm : M * numberedColumns a b Q = numberedColumns a b E :=
    scan_alignment_columns _ _ hp (numbered_isometry a b Q hQ) (numbered_isometry a b E hE)
  have he (A : CMatrix H P) : (numberedColumns a b A).submatrix a b = A := by
    ext h i
    simp [numberedColumns]
  change M.submatrix a a * Q = E
  conv_lhs => rw [← he Q]
  rw [Matrix.submatrix_mul_equiv _ _ _ a,hm,he]

private def binaryWord : (n : ℕ) → Basis (Fin n) ≃ Fin (2^n)
  | 0 =>
      { toFun := fun _ => ⟨0,by decide⟩
        invFun := fun _ i => Fin.elim0 i
        left_inv := by intro f; funext i; exact Fin.elim0 i
        right_inv := fun j => Fin.ext (by have := j.isLt; omega) }
  | n+1 => (Fin.consEquiv (fun _ : Fin (n+1) => Qubit)).symm.trans
      ((Equiv.prodCongr (Equiv.refl Qubit) (binaryWord n)).trans
        (finProdFinEquiv.trans (finCongr (by rw [pow_succ,Nat.mul_comm]))))

/-- The order on the computational vectors uses the original emission rank
of each Hole wire, with the first bit the most significant. -/
private def holeWires : Hole emissionOrder 1 ≃ Fin 126 where
  toFun w := ⟨(emissionOrder w.val).val - 1,by have := (emissionOrder w.val).isLt; omega⟩
  invFun j := ⟨emissionOrder.symm ⟨j.val+1,by omega⟩,by simp⟩
  left_inv w := by
    apply Subtype.ext
    apply emissionOrder.injective
    simp only [Equiv.apply_symm_apply]
    apply Fin.ext
    have := w.property
    change 1 ≤ (emissionOrder w.val).val at this
    change (emissionOrder w.val).val - 1 + 1 = (emissionOrder w.val).val
    omega
  right_inv j := by
    apply Fin.ext
    simp

private def insideOrder : Inside ≃ Fin (2^126) :=
  (Equiv.arrowCongr holeWires (Equiv.refl Qubit)).trans (binaryWord 126)

private def oneWire {W : Type*} (w : W) (h : ∀ i, i = w) : Basis W ≃ Fin 2 where
  toFun f := f w
  invFun b := fun _ => b
  left_inv f := by funext i; exact congrArg f (h i).symm
  right_inv _ := rfl

private theorem firstWire_unique (w : Radiation emissionOrder 1) : w = outgoingB := by
  apply Subtype.ext
  apply emissionOrder.injective
  apply Fin.ext
  have h := w.property
  simpa [outgoingB] using (show (emissionOrder w.val).val = 0 by omega)

private def firstRefOrder : (Diary × FirstCell) ≃ Fin 4 :=
  (Equiv.prodCongr (oneWire (0 : Fin 1) (fun _ => Subsingleton.elim _ _))
    (oneWire outgoingB firstWire_unique)).trans finProdFinEquiv

/-- The polar frame to which the completion is applied, in the actual basis. -/
def sourceFrame {L : ℕ} (x : History emissionOrder L) : CMatrix Inside (Diary × FirstCell) :=
  (choiColumns (sourceIsometry x))ᵀ * (CFC.sqrt (receiverJoint x).marginalRight.matrixᵀ)⁻¹

/-- The receiver calibration is total on source words. At or below the entrance
threshold it uses both ordered Gram–Schmidt completions. Above it the
declared fallback is identity. -/
def calibratedReceiver {L : ℕ} (x : History emissionOrder L) : Matrix.unitaryGroup Inside ℂ := by
  classical
  exact if entranceDefect x ≤ 1/64 then
    numberedAlignment insideOrder firstRefOrder (sourceFrame x) namedOutput
  else 1

theorem calibrated_receiver_columns {L : ℕ} (x : History emissionOrder L)
    (hx : entranceDefect x ≤ 1/64) : (calibratedReceiver x).val * sourceFrame x = namedOutput := by
  have hQ : IsEncoding (sourceFrame x) :=
    first_cell_whitened_given_columns x _ (source_choi x) hx
  rw [calibratedReceiver,if_pos hx]
  exact numbered_alignment_columns insideOrder firstRefOrder _ _ (by decide) hQ named_output_isometry

theorem calibrated_receiver_fallback {L : ℕ} (x : History emissionOrder L)
    (hx : 1/64 < entranceDefect x) : calibratedReceiver x = 1 := by
  rw [calibratedReceiver,if_neg (not_le_of_gt hx)]

/-- The checked uniform channel estimate holds for the actual prescribed
calibration, still before native synthesis and field operation. -/
theorem calibrated_receiver_channel {L : ℕ} (x : History emissionOrder L)
    (hx : entranceDefect x ≤ 1/64)
    {R : Type*} [Fintype R] [DecidableEq R] (X : CMatrix (Diary × R) (Diary × R)) :
    referenceDistance (alignedIsometry x (calibratedReceiver x)) idealIsometry X ≤
      Real.sqrt (2*entranceDefect x) * traceNorm X ∧
    referenceDistance (alignedIsometry x (calibratedReceiver x)) idealIsometry X ≤
      (1/4 : ℝ) * traceNorm X :=
  (first_cell_uniform_channel x hx).2 (calibratedReceiver x) (calibrated_receiver_columns x hx) R X

#print axioms calibrated_receiver_columns
#print axioms calibrated_receiver_fallback
#print axioms calibrated_receiver_channel

end SixBirdsBH.Closure.Approximate.PolarReceiverCalibration
