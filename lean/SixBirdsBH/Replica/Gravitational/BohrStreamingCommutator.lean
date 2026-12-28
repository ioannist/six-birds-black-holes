import SixBirdsBH.Replica.Scrambling.NativeDensity

/-! Quantitative stability of the balanced commutator used in the
native one-qubit approximation of the streaming decoder. -/
noncomputable section
open Matrix SixBirdsBH.Replica.Scrambling
open scoped Matrix Matrix.Norms.L2Operator

namespace SixBirdsBH.Replica.Gravitational

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Matrix representative of the group commutator, in operator product order. -/
def bohrUnitaryCommutator (A B : Matrix.unitaryGroup I ℂ) : Matrix.unitaryGroup I ℂ :=
  A * B * A⁻¹ * B⁻¹

private theorem bohr_commutator_sub_one (A B : Matrix.unitaryGroup I ℂ) :
    (bohrUnitaryCommutator A B).val - 1 =
      (A.val * B.val - B.val * A.val) * A.valᴴ * B.valᴴ := by
  have ha := (Matrix.mem_unitaryGroup_iff.mp A.property)
  have hb := (Matrix.mem_unitaryGroup_iff.mp B.property)
  change A.val * A.valᴴ = 1 at ha
  change B.val * B.valᴴ = 1 at hb
  change A.val * B.val * A.valᴴ * B.valᴴ - 1 = _
  rw [sub_mul, sub_mul, show B.val * A.val * A.valᴴ * B.valᴴ = 1 by
    rw [Matrix.mul_assoc B.val A.val A.valᴴ, ha, mul_one, hb]]

private theorem bohr_commutator_center (A B : Matrix I I ℂ) :
    A * B - B * A = (A - 1) * (B - 1) - (B - 1) * (A - 1) := by
  noncomm_ring

private theorem bohr_commutator_bilinear_difference (X Y U V : Matrix I I ℂ) :
    ‖(X * Y - Y * X) - (U * V - V * U)‖ ≤
      ‖X-U‖ * (‖Y‖ + ‖V‖) + ‖Y-V‖ * (‖X‖ + ‖U‖) := by
  rw [show (X * Y - Y * X) - (U * V - V * U) =
    ((X-U) * Y - V * (X-U)) + (U * (Y-V) - (Y-V) * X) by noncomm_ring]
  refine (norm_add_le _ _).trans ?_
  have h₁ := (norm_sub_le ((X-U) * Y) (V * (X-U))).trans
    (add_le_add (Matrix.l2_opNorm_mul _ _) (Matrix.l2_opNorm_mul _ _))
  have h₂ := (norm_sub_le (U * (Y-V)) ((Y-V) * X)).trans
    (add_le_add (Matrix.l2_opNorm_mul _ _) (Matrix.l2_opNorm_mul _ _))
  exact (add_le_add h₁ h₂).trans_eq (by ring)

set_option maxHeartbeats 1000000 in
/-- Errors in two near-identity factors enter the commutator with an
extra small factor. Both inverse gates are included in the estimate. -/
theorem bohr_balanced_commutator_error (A B C D : Matrix.unitaryGroup I ℂ)
    (s ε : ℝ) (hs : 0 ≤ s) (hε : 0 ≤ ε)
    (ha : ‖A.val - 1‖ ≤ s) (hb : ‖B.val - 1‖ ≤ s)
    (hc : ‖C.val - A.val‖ ≤ ε) (hd : ‖D.val - B.val‖ ≤ ε) :
    ‖(bohrUnitaryCommutator C D).val - (bohrUnitaryCommutator A B).val‖ ≤
      (4*s + 2*ε + 4*s^2) * ε := by
  let k (X Y : Matrix I I ℂ) := X*Y - Y*X
  let p := C.valᴴ * D.valᴴ
  let q := A.valᴴ * B.valᴴ
  have unitary_bound (U : Matrix.unitaryGroup I ℂ) : ‖U.valᴴ‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_conjTranspose]
    exact matrix_unitary_norm_le_one U
  have hp : ‖p‖ ≤ 1 := (Matrix.l2_opNorm_mul _ _).trans
    (by simpa using mul_le_mul (unitary_bound C) (unitary_bound D) (norm_nonneg _) (by norm_num))
  have hpq : ‖p-q‖ ≤ 2*ε := by
    have he : p-q = (C.valᴴ - A.valᴴ) * D.valᴴ + A.valᴴ * (D.valᴴ - B.valᴴ) := by
      dsimp [p, q]; noncomm_ring
    rw [he]
    have h₁ : ‖(C.valᴴ - A.valᴴ) * D.valᴴ‖ ≤ ε := by
      refine (Matrix.l2_opNorm_mul _ _).trans
        ((mul_le_of_le_one_right (norm_nonneg _) (unitary_bound D)).trans ?_)
      rwa [← Matrix.conjTranspose_sub, Matrix.l2_opNorm_conjTranspose]
    have h₂ : ‖A.valᴴ * (D.valᴴ - B.valᴴ)‖ ≤ ε := by
      refine (Matrix.l2_opNorm_mul _ _).trans
        ((mul_le_of_le_one_left (norm_nonneg _) (unitary_bound A)).trans ?_)
      rwa [← Matrix.conjTranspose_sub, Matrix.l2_opNorm_conjTranspose]
    exact ((norm_add_le _ _).trans (add_le_add h₁ h₂)).trans_eq (by ring)
  have hk : ‖k A.val B.val‖ ≤ 2*s^2 := by
    dsimp [k]
    rw [bohr_commutator_center]
    calc
      _ ≤ ‖(A.val - 1) * (B.val - 1)‖ + ‖(B.val - 1) * (A.val - 1)‖ := norm_sub_le _ _
      _ ≤ ‖A.val - 1‖ * ‖B.val - 1‖ + ‖B.val - 1‖ * ‖A.val - 1‖ :=
        add_le_add (Matrix.l2_opNorm_mul _ _) (Matrix.l2_opNorm_mul _ _)
      _ ≤ s * s + s * s := add_le_add (mul_le_mul ha hb (norm_nonneg _) hs)
        (mul_le_mul hb ha (norm_nonneg _) hs)
      _ = 2*s^2 := by ring
  have near (X Y : Matrix I I ℂ) (hxy : ‖X-Y‖ ≤ ε) (hy : ‖Y-1‖ ≤ s) :
      ‖X-1‖ ≤ ε+s := by
    rw [show X-1 = (X-Y)+(Y-1) by abel]
    exact (norm_add_le _ _).trans (add_le_add hxy hy)
  have hC := near C.val A.val hc ha
  have hD := near D.val B.val hd hb
  have hdiff : ‖k C.val D.val - k A.val B.val‖ ≤ (4*s + 2*ε)*ε := by
    dsimp [k]
    rw [bohr_commutator_center C.val D.val, bohr_commutator_center A.val B.val]
    have h := bohr_commutator_bilinear_difference (C.val-1) (D.val-1) (A.val-1) (B.val-1)
    simp only [sub_sub_sub_cancel_right] at h
    have h₁ := mul_le_mul hc (add_le_add hD hb) (add_nonneg (norm_nonneg _) (norm_nonneg _)) hε
    have h₂ := mul_le_mul hd (add_le_add hC ha) (add_nonneg (norm_nonneg _) (norm_nonneg _)) hε
    exact (h.trans (add_le_add h₁ h₂)).trans_eq (by ring)
  rw [← sub_sub_sub_cancel_right _ _ (1 : Matrix I I ℂ),
    bohr_commutator_sub_one C D, bohr_commutator_sub_one A B]
  change ‖k C.val D.val * C.valᴴ * D.valᴴ - k A.val B.val * A.valᴴ * B.valᴴ‖ ≤ _
  rw [Matrix.mul_assoc, Matrix.mul_assoc]
  change ‖k C.val D.val * p - k A.val B.val * q‖ ≤ _
  rw [show k C.val D.val * p - k A.val B.val * q =
    (k C.val D.val - k A.val B.val)*p + k A.val B.val*(p-q) by noncomm_ring]
  have h₁ : ‖(k C.val D.val - k A.val B.val)*p‖ ≤ (4*s + 2*ε)*ε :=
    (Matrix.l2_opNorm_mul _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hp).trans hdiff)
  have h₂ : ‖k A.val B.val*(p-q)‖ ≤ 2*s^2*(2*ε) :=
    (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul hk hpq (norm_nonneg _)
      (mul_nonneg (by norm_num) (sq_nonneg _)))
  exact ((norm_add_le _ _).trans (add_le_add h₁ h₂)).trans_eq (by ring)

#print axioms bohr_balanced_commutator_error

end SixBirdsBH.Replica.Gravitational
