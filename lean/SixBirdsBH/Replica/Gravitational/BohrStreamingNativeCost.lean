import SixBirdsBH.Replica.Gravitational.BohrStreamingNativeNet
import SixBirdsBH.Replica.Gravitational.BohrStreamingGateError

/-! Total primitive, T, and serial depth bills for replacing the
uncontrolled one-qubit slots of an exact placed streaming word. -/
noncomputable section
open Matrix SixBirdsQGGR SixBirdsBH.Decoding SixBirdsBH.Evaporation
open SixBirdsBH.Limits.NativeWordSource SixBirdsBH.Replica.Scrambling
open scoped Matrix Kronecker Matrix.Norms.L2Operator

namespace SixBirdsBH.Replica.Gravitational

abbrev BohrMixedGate (W : Type) := PlacedGate W ⊕ (W × Matrix.unitaryGroup (Fin 2) ℂ)

variable {W : Type} [Fintype W] [DecidableEq W]

def bohrMixedMatrix : List (BohrMixedGate W) → CMatrix (Basis W) (Basis W)
  | [] => 1
  | .inl g :: w => bohrMixedMatrix w * g.matrix
  | .inr p :: w => bohrMixedMatrix w * singleLift p.1 p.2.val

def bohrArbitrarySlots (w : List (BohrMixedGate W)) : ℕ :=
  w.countP fun g => match g with | .inl _ => false | .inr _ => true

def bohrPlacedTCount (w : List (PlacedGate W)) : ℕ :=
  w.countP fun g => match g with | .single gate _ => gate == .t || gate == .tdg | .cx _ => false

def bohrFixedTCount (w : List (BohrMixedGate W)) : ℕ :=
  w.countP fun g => match g with
  | .inl (.single gate _) => gate == .t || gate == .tdg
  | _ => false

private theorem bohr_single_lift_unitary (q : W) (U : Matrix.unitaryGroup (Fin 2) ℂ) :
    (singleLift q U.val)ᴴ * singleLift q U.val = 1 := by
  apply relocate_isometry
  apply relocate_isometry
  exact local_product_isometry _ _ (relocate_isometry _ _ U.property.1) (by simp [IsEncoding])

private theorem bohr_product_unitary_bound (U V : CMatrix (Basis W) (Basis W))
    (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) : (U*V)ᴴ * (U*V) = 1 := by
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc Vᴴ Uᴴ, ← Matrix.mul_assoc Uᴴ U,
    hU, one_mul, hV]

private theorem bohr_mixed_isometry (w : List (BohrMixedGate W)) :
    (bohrMixedMatrix w)ᴴ * bohrMixedMatrix w = 1 := by
  induction w with
  | nil => simp [bohrMixedMatrix]
  | cons g w ih =>
    cases g with
    | inl g => exact bohr_product_unitary_bound _ _ ih g.isometry
    | inr p => exact bohr_product_unitary_bound _ _ ih (bohr_single_lift_unitary p.1 p.2)

private theorem bohr_serial_projective_error (A B C D : CMatrix (Basis W) (Basis W))
    (z w : ℂ) (hw : ‖w‖ = 1) (hA : Aᴴ * A = 1) (hD : Dᴴ * D = 1) :
    ‖A * B - (z*w) • (C * D)‖ ≤ ‖A-z • C‖ + ‖B-w • D‖ := by
  have hg (X : CMatrix (Basis W) (Basis W)) (hX : Xᴴ * X = 1) : ‖X‖ ≤ 1 :=
    matrix_unitary_norm_le_one ⟨X, Matrix.mem_unitaryGroup_iff'.mpr hX⟩
  rw [show A*B-(z*w) • (C*D) = A*(B-w • D) + (A-z • C)*(w • D) by
    rw [Matrix.mul_sub, sub_mul, Matrix.mul_smul, Matrix.mul_smul,
      Matrix.smul_mul, smul_smul, mul_comm w z]
    abel]
  have h₁ : ‖A*(B-w • D)‖ ≤ ‖B-w • D‖ := (Matrix.l2_opNorm_mul _ _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (hg A hA))
  have h₂ : ‖(A-z • C)*(w • D)‖ ≤ ‖A-z • C‖ * ‖w‖ := by
    refine (Matrix.l2_opNorm_mul _ _).trans ?_
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (norm_nonneg _) (hg D hD)) (norm_nonneg _)
  have h₃ : ‖(A-z • C)*(w • D)‖ ≤ ‖A-z • C‖ := by
    simpa only [hw, mul_one] using h₂
  exact (norm_add_le _ _).trans ((add_le_add h₁ h₃).trans_eq (add_comm _ _))

set_option maxHeartbeats 1500000 in
/-- Compile a whole exact mixed word on the static register. The primitive
count bounds serial depth and the T/TDG count bounds serial T depth. -/
theorem bohr_native_compile_mixed :
    ∃ C : ℝ, 0 < C ∧ ∀ (word : List (BohrMixedGate W)) (η : ℝ), 0 < η → η ≤ 1 →
      ∃ (out : List (PlacedGate W)) (z : ℂ), ‖z‖ = 1 ∧
        ‖placedWordMatrix out - z • bohrMixedMatrix word‖ ≤ bohrArbitrarySlots word * η ∧
        (out.length : ℝ) ≤ word.length + bohrArbitrarySlots word *
          (C*(1+Real.log (1/η))^bohrNativeExponent) ∧
        (bohrPlacedTCount out : ℝ) ≤ bohrFixedTCount word + bohrArbitrarySlots word *
          (C*(1+Real.log (1/η))^bohrNativeExponent) := by
  obtain ⟨C, hC, hcompiler⟩ := bohr_native_placed_one_qubit_cost
  refine ⟨C, hC, ?_⟩
  intro word η hη hη₁
  let cost := C*(1+Real.log (1/η))^bohrNativeExponent
  induction word with
  | nil => exact ⟨[], 1, norm_one, by simp [placedWordMatrix, bohrMixedMatrix, bohrArbitrarySlots],
      by simp [bohrArbitrarySlots], by simp [bohrPlacedTCount, bohrFixedTCount, bohrArbitrarySlots]⟩
  | cons g word ih =>
    obtain ⟨tail, z, hz, he, hl, ht⟩ := ih
    change (tail.length : ℝ) ≤ word.length + bohrArbitrarySlots word * cost at hl
    change (bohrPlacedTCount tail : ℝ) ≤ bohrFixedTCount word + bohrArbitrarySlots word * cost at ht
    cases g with
    | inl g =>
      refine ⟨g::tail, z, hz, ?_, ?_, ?_⟩
      · have hb := bohr_serial_projective_error (placedWordMatrix tail) g.matrix
          (bohrMixedMatrix word) g.matrix z 1 norm_one (placedWord_isometry tail) g.isometry
        simpa [placedWordMatrix, bohrMixedMatrix, bohrArbitrarySlots] using hb.trans (by simpa using he)
      · have hA : bohrArbitrarySlots (.inl g :: word) = bohrArbitrarySlots word := by simp [bohrArbitrarySlots]
        rw [List.length_cons, List.length_cons, Nat.cast_add, Nat.cast_add, hA]
        norm_num only [Nat.cast_one]
        change (tail.length : ℝ) + 1 ≤ word.length + 1 + bohrArbitrarySlots word * cost
        linarith
      · cases g with
        | single gate q =>
          by_cases h : gate == .t || gate == .tdg <;>
            simp [bohrPlacedTCount, bohrFixedTCount, bohrArbitrarySlots, h, Nat.cast_add, cost] at ht ⊢ <;>
            linarith
        | cx p => simpa [bohrPlacedTCount, bohrFixedTCount, bohrArbitrarySlots, cost] using ht
    | inr p =>
      obtain ⟨front, w, hw, hf, hflen⟩ := hcompiler p.1 p.2 η hη hη₁
      let raw := front.map NativeLetter.toPlaced
      have hraw : placedWordMatrix raw = nativeListMatrix front := rfl
      have hlen : (raw.length : ℝ) ≤ cost := by simpa [raw, cost] using hflen
      have hcount : (bohrPlacedTCount raw : ℝ) ≤ cost :=
        (by exact_mod_cast List.countP_le_length : (bohrPlacedTCount raw : ℝ) ≤ raw.length).trans hlen
      have hA : bohrArbitrarySlots (.inr p :: word) = bohrArbitrarySlots word + 1 := by simp [bohrArbitrarySlots]
      have hT : bohrFixedTCount (.inr p :: word) = bohrFixedTCount word := by simp [bohrFixedTCount]
      refine ⟨raw ++ tail, z*w, by rw [norm_mul, hz, hw, one_mul], ?_, ?_, ?_⟩
      · rw [placedWord_append, hraw, bohrMixedMatrix]
        refine (bohr_serial_projective_error _ _ _ _ z w hw (placedWord_isometry tail)
          (bohr_single_lift_unitary p.1 p.2)).trans ((add_le_add he hf).trans ?_)
        simp [bohrArbitrarySlots, Nat.cast_add, add_mul, add_comm]
      · rw [List.length_append, List.length_cons, hA, Nat.cast_add, Nat.cast_add, Nat.cast_add]
        norm_num only [Nat.cast_one]
        change (raw.length : ℝ) + tail.length ≤ word.length + 1 + (bohrArbitrarySlots word + 1) * cost
        linarith
      · have hsum : bohrPlacedTCount (raw++tail) = bohrPlacedTCount raw + bohrPlacedTCount tail := by
          simp only [bohrPlacedTCount, List.countP_append]
        rw [hsum, hT, hA, Nat.cast_add, Nat.cast_add]
        norm_num only [Nat.cast_one]
        change (bohrPlacedTCount raw : ℝ) + bohrPlacedTCount tail ≤
          bohrFixedTCount word + (bohrArbitrarySlots word + 1) * cost
        linarith

private theorem bohr_complex_unit_phase (z : ℂ) (hz : ‖z‖ = 1) : star z * z = 1 := by
  change (starRingEnd ℂ) z * z = 1
  rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hz]
  norm_num

/-- The phase attached to a whole compiled word cancels on the physical
channel. The same operator error controls all finite references. -/
theorem bohr_native_compile_reference_error {R : Type*} [Fintype R] [DecidableEq R]
    (word : List (BohrMixedGate W)) (out : List (PlacedGate W)) (z : ℂ)
    (hz : ‖z‖ = 1) (η : ℝ)
    (hword : ‖placedWordMatrix out - z • bohrMixedMatrix word‖ ≤ bohrArbitrarySlots word * η)
    (X : Matrix (R × Basis W) (R × Basis W) ℂ) :
    let M := (1 : Matrix R R ℂ) ⊗ₖ bohrMixedMatrix word
    let N := (1 : Matrix R R ℂ) ⊗ₖ placedWordMatrix out
    traceNorm (N * X * Nᴴ - M * X * Mᴴ) ≤ 2 * (bohrArbitrarySlots word * η) * traceNorm X := by
  let M := bohrMixedMatrix word
  let A : Matrix.unitaryGroup (Basis W) ℂ :=
    ⟨placedWordMatrix out, Matrix.mem_unitaryGroup_iff'.mpr (placedWord_isometry out)⟩
  have hphase := bohr_complex_unit_phase z hz
  let B : Matrix.unitaryGroup (Basis W) ℂ := ⟨z • M, Matrix.mem_unitaryGroup_iff'.mpr (by
    change (z • M)ᴴ * (z • M) = 1
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      hphase, one_smul, bohr_mixed_isometry])⟩
  let I : Matrix R R ℂ := 1
  have h := bohr_streaming_sequence_reference_error [(A,B)] X
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, List.sum_cons,
    List.sum_nil, mul_one, add_zero] at h
  change traceNorm ((I ⊗ₖ A.val) * X * (I ⊗ₖ A.val)ᴴ -
    (I ⊗ₖ B.val) * X * (I ⊗ₖ B.val)ᴴ) ≤ 2 * ‖A.val - B.val‖ * traceNorm X at h
  have he : (I ⊗ₖ B.val) = z • (I ⊗ₖ M) := by
    change I ⊗ₖ (z • M) = _
    rw [Matrix.kronecker_smul]
  have hcancel : (I ⊗ₖ B.val) * X * (I ⊗ₖ B.val)ᴴ = (I ⊗ₖ M) * X * (I ⊗ₖ M)ᴴ := by
    rw [he, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, mul_comm z, hphase, one_smul]
  rw [hcancel] at h
  exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hword (by norm_num))
    (traceNorm_nonneg_all X))

#print axioms bohr_mixed_isometry
#print axioms bohr_native_compile_mixed
#print axioms bohr_native_compile_reference_error

set_option maxHeartbeats 1500000 in
/-- With the common approximation allowance divided across the charged
slots, the compiled circuit satisfies the total native gate and T bills
and a uniform bound on the same referenced channel. -/
theorem bohr_native_charged_budget :
    ∃ C : ℝ, 0 < C ∧ ∀ (word : List (BohrMixedGate W)) (B A T : ℕ)
      (ε : ℝ), 0 < ε → ε ≤ 1 → word.length ≤ B → bohrArbitrarySlots word ≤ A →
      bohrFixedTCount word ≤ T →
      let ζ := ε / (32 * (max A 1 : ℝ))
      let L := C*(1+Real.log (1/ζ))^bohrNativeExponent
      ∃ (out : List (PlacedGate W)),
        (out.length : ℝ) ≤ B+A*L ∧ (bohrPlacedTCount out : ℝ) ≤ T+A*L ∧
        ∀ {R : Type} [Fintype R] [DecidableEq R] (X : Matrix (R × Basis W) (R × Basis W) ℂ),
          let M := (1 : Matrix R R ℂ) ⊗ₖ bohrMixedMatrix word
          let N := (1 : Matrix R R ℂ) ⊗ₖ placedWordMatrix out
          traceNorm (N * X * Nᴴ - M * X * Mᴴ) ≤ (ε/16)*traceNorm X := by
  obtain ⟨C, hC, hcompile⟩ := bohr_native_compile_mixed (W := W)
  refine ⟨C, hC, ?_⟩
  intro word B A T ε hε hε₁ hB hA hT ζ L
  have hA₁ : (1 : ℝ) ≤ max (A : ℝ) 1 := le_max_right _ _
  have hAmax : (A : ℝ) ≤ max (A : ℝ) 1 := le_max_left _ _
  have hζ : 0 < ζ := by
    change 0 < ε / (32 * max (A : ℝ) 1)
    positivity
  have hζ₁ : ζ ≤ 1 := by
    change ε / (32 * max (A : ℝ) 1) ≤ 1
    apply (div_le_iff₀ (by positivity)).2
    linarith
  obtain ⟨out, z, hz, he, hlen, hcount⟩ := hcompile word ζ hζ hζ₁
  have hlog := Real.log_nonneg ((one_le_div hζ).2 hζ₁)
  have hL : 0 ≤ L := by
    change 0 ≤ C*(1+Real.log (1/ζ))^bohrNativeExponent
    positivity
  have hs : (bohrArbitrarySlots word : ℝ) ≤ A := by exact_mod_cast hA
  refine ⟨out, hlen.trans (add_le_add (by exact_mod_cast hB) (mul_le_mul_of_nonneg_right hs hL)),
    hcount.trans (add_le_add (by exact_mod_cast hT) (mul_le_mul_of_nonneg_right hs hL)), ?_⟩
  intro R _ _ X
  refine (bohr_native_compile_reference_error word out z hz ζ he X).trans ?_
  have hb : (bohrArbitrarySlots word : ℝ) * ζ ≤ ε/32 := by
    change (bohrArbitrarySlots word : ℝ) * (ε / (32 * max (A : ℝ) 1)) ≤ ε / 32
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by positivity)).2
    have h := mul_le_mul_of_nonneg_right (hs.trans hAmax) hε.le
    nlinarith only [h]
  exact mul_le_mul_of_nonneg_right (by linarith) (traceNorm_nonneg_all X)

#print axioms bohr_native_charged_budget

end SixBirdsBH.Replica.Gravitational
