import SixBirdsBH.Replica.Gravitational.BohrStreamingBalance
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Five-word commutator refinement of a uniform one-qubit seed net. -/
noncomputable section
open Matrix SixBirdsBH.Replica.Scrambling
open scoped Matrix Matrix.Norms.L2Operator

namespace SixBirdsBH.Replica.Gravitational

private abbrev SUCarrier := Matrix.unitaryGroup (Fin 2) ℂ

private theorem bohr_mul_unitary_right (X : Matrix (Fin 2) (Fin 2) ℂ) (V : SUCarrier) :
    ‖X * V.val‖ ≤ ‖X‖ :=
  (Matrix.l2_opNorm_mul _ _).trans
    (mul_le_of_le_one_right (norm_nonneg _) (matrix_unitary_norm_le_one V))

private theorem bohr_det_unitary_mul (A B : SUCarrier) : (A*B : SUCarrier).val.det = A.val.det * B.val.det :=
  Matrix.det_mul _ _

private theorem bohr_det_unitary_inv (A : SUCarrier) : (A⁻¹ : SUCarrier).val.det = star A.val.det :=
  Matrix.det_conjTranspose _

private theorem bohr_word_det {L : Type*} (gate : L → SUCarrier)
    (hdet : ∀ a, (gate a).val.det = 1) (word : List L) :
    (word.map gate).prod.val.det = 1 := by
  induction word with
  | nil => simp
  | cons a word ih => simp only [List.map_cons, List.prod_cons, bohr_det_unitary_mul, hdet, ih, mul_one]

private theorem bohr_inverse_word {L : Type*} (gate : L → SUCarrier) (rev : L → L)
    (hrev : ∀ a, gate (rev a) = (gate a)⁻¹) (word : List L) :
    ((word.reverse.map rev).map gate).prod = (word.map gate).prod⁻¹ := by
  induction word with
  | nil => simp
  | cons a word ih =>
    simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil, List.prod_append,
      List.prod_cons, List.prod_nil, ih, hrev, mul_one, _root_.mul_inv_rev]

private theorem bohr_refined_unitary (U V A B C D : SUCarrier)
    (hU : bohrUnitaryCommutator A B = U*V⁻¹) (ε : ℝ) (hε : 0 ≤ ε) (he : ε ≤ 1)
    (ha : ‖A.val-1‖ ≤ Real.sqrt ε) (hb : ‖B.val-1‖ ≤ Real.sqrt ε)
    (hc : ‖C.val-A.val‖ ≤ ε) (hd : ‖D.val-B.val‖ ≤ ε) :
    ‖(bohrUnitaryCommutator C D * V : SUCarrier).val - U.val‖ ≤ 10*ε*Real.sqrt ε := by
  have hr : bohrUnitaryCommutator A B * V = U := by rw [hU, mul_assoc, inv_mul_cancel, mul_one]
  have hw : (bohrUnitaryCommutator C D * V : SUCarrier).val - U.val =
      ((bohrUnitaryCommutator C D).val - (bohrUnitaryCommutator A B).val) * V.val := by
    rw [← hr]
    exact (sub_mul _ _ _).symm
  rw [hw]
  refine (bohr_mul_unitary_right _ _).trans
    ((bohr_balanced_commutator_error A B C D (Real.sqrt ε) ε (Real.sqrt_nonneg _) hε ha hb hc hd).trans ?_)
  rw [Real.sq_sqrt hε]
  have hroot : ε ≤ Real.sqrt ε := by
    have hsq : ε^2 ≤ (Real.sqrt ε)^2 := by rw [Real.sq_sqrt hε]; nlinarith [mul_nonneg hε (sub_nonneg.mpr he)]
    nlinarith [Real.sqrt_nonneg ε]
  have h := mul_le_mul_of_nonneg_right hroot hε
  linarith

/-- Refinement of a fixed seed net. The base word and both correction
words, including their inverse words, are charged to the same budget. -/
theorem bohr_native_refine {L : Type*} (gate : L → Matrix.unitaryGroup (Fin 2) ℂ)
    (rev : L → L) (hrev : ∀ a, gate (rev a) = (gate a)⁻¹)
    (hdet : ∀ a, (gate a).val.det = 1)
    (ε : ℝ) (hε : 0 ≤ ε) (he : ε ≤ 1) (b : ℕ)
    (cover : ∀ (U : Matrix.unitaryGroup (Fin 2) ℂ), U.val.det = 1 →
      ∃ word : List L, word.length ≤ b ∧ ‖(word.map gate).prod.val - U.val‖ ≤ ε)
    (U : Matrix.unitaryGroup (Fin 2) ℂ) (hU : U.val.det = 1) :
    ∃ word : List L, word.length ≤ 5*b ∧
      ‖(word.map gate).prod.val - U.val‖ ≤ 10*ε*Real.sqrt ε := by
  obtain ⟨w, hw, hclose⟩ := cover U hU
  let V := (w.map gate).prod
  have hV : V.val.det = 1 := bohr_word_det gate hdet w
  let E := U*V⁻¹
  have hE : E.val.det = 1 := by
    change (U*V⁻¹ : SUCarrier).val.det = 1
    rw [bohr_det_unitary_mul, bohr_det_unitary_inv, hU, hV, star_one, mul_one]
  have hgap : ‖E.val - 1‖ ≤ ε := by
    have hx : E.val - 1 = (U.val - V.val) * (V⁻¹ : SUCarrier).val := by
      rw [sub_mul, ← show (V * V⁻¹ : SUCarrier).val = V.val * (V⁻¹ : SUCarrier).val from rfl]
      simp [E]
    rw [hx]
    exact (bohr_mul_unitary_right _ _).trans (by simpa only [V, norm_sub_rev] using hclose)
  obtain ⟨A, B, hA, hB, hcomm, ha, hb⟩ := bohr_one_qubit_balanced_commutator E hE
  obtain ⟨a, hla, hca⟩ := cover A hA
  obtain ⟨c, hlc, hcb⟩ := cover B hB
  let ai := a.reverse.map rev
  let ci := c.reverse.map rev
  refine ⟨a ++ c ++ ai ++ ci ++ w, ?_, ?_⟩
  · simp only [List.length_append, ai, ci, List.length_map, List.length_reverse]
    omega
  · simp only [List.map_append, List.prod_append, ai, ci, bohr_inverse_word gate rev hrev]
    exact bohr_refined_unitary U V A B _ _ hcomm ε hε he
      (ha.trans (Real.sqrt_le_sqrt hgap)) (hb.trans (Real.sqrt_le_sqrt hgap)) hca hcb

def bohrNativeRadius (n : ℕ) : ℝ := ((1/2 : ℝ) ^ ((3/2 : ℝ)^n)) / 100

private theorem bohr_radius_pos (n : ℕ) : 0 < bohrNativeRadius n := by
  unfold bohrNativeRadius
  positivity

private theorem bohr_radius_le_one (n : ℕ) : bohrNativeRadius n ≤ 1 := by
  have h : (1/2 : ℝ) ^ ((3/2 : ℝ)^n) ≤ 1 :=
    Real.rpow_le_one (by norm_num) (by norm_num) (by positivity)
  unfold bohrNativeRadius
  linarith

private theorem bohr_radius_succ (n : ℕ) :
    bohrNativeRadius (n+1) = 10 * bohrNativeRadius n * Real.sqrt (bohrNativeRadius n) := by
  let r : ℝ := (3/2 : ℝ)^n
  have hroot : Real.sqrt ((1/2 : ℝ)^r / 100) = (1/2 : ℝ)^(r*(1/2)) / 10 := by
    rw [Real.sqrt_div (by positivity), Real.sqrt_eq_rpow ((1/2 : ℝ)^r),
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1/2)]
    norm_num
  rw [bohrNativeRadius, bohrNativeRadius, pow_succ]
  change (1/2 : ℝ)^(r*(3/2))/100 = 10*((1/2 : ℝ)^r/100)*Real.sqrt ((1/2 : ℝ)^r/100)
  rw [hroot, show r*(3/2) = r+r*(1/2) by ring, Real.rpow_add (by norm_num : (0 : ℝ) < 1/2)]
  ring

/-- The exact joint schedules of word length and operator-norm tolerance. -/
theorem bohr_native_refinement_levels {L : Type*} (gate : L → Matrix.unitaryGroup (Fin 2) ℂ)
    (rev : L → L) (hrev : ∀ a, gate (rev a) = (gate a)⁻¹)
    (hdet : ∀ a, (gate a).val.det = 1) (b : ℕ)
    (cover : ∀ (U : Matrix.unitaryGroup (Fin 2) ℂ), U.val.det = 1 →
      ∃ word : List L, word.length ≤ b ∧ ‖(word.map gate).prod.val - U.val‖ ≤ 1/200)
    (n : ℕ) (U : Matrix.unitaryGroup (Fin 2) ℂ) (hU : U.val.det = 1) :
    ∃ word : List L, word.length ≤ 5^n*b ∧
      ‖(word.map gate).prod.val - U.val‖ ≤ bohrNativeRadius n := by
  induction n generalizing U with
  | zero =>
    have h : bohrNativeRadius 0 = 1/200 := by norm_num [bohrNativeRadius]
    rw [h, pow_zero, one_mul]
    exact cover U hU
  | succ n ih =>
    rw [bohr_radius_succ, pow_succ', Nat.mul_assoc]
    exact bohr_native_refine gate rev hrev hdet _ (bohr_radius_pos n).le (bohr_radius_le_one n) _ ih U hU

#print axioms bohr_native_refine
#print axioms bohr_native_refinement_levels

def bohrNativeExponent : ℝ := Real.log 5 / Real.log (3/2)

/-- Choose the recursion level for a requested tolerance, with the same
logarithmic exponent as the charged native compiler. -/
theorem bohr_native_refinement_cost {η : ℝ} (hη : 0 < η) (hη₁ : η ≤ 1) :
    ∃ n : ℕ, bohrNativeRadius n ≤ η ∧
      (5 : ℝ)^n ≤ 5 * (1 + 1/Real.log 2)^bohrNativeExponent *
        (1+Real.log (1/η))^bohrNativeExponent := by
  let t := Real.log (1/η)
  let a := Real.log (3/2 : ℝ)
  let l := Real.log 2
  have hl : 0 < l := Real.log_pos (by norm_num)
  have ha : 0 < a := Real.log_pos (by norm_num)
  have ht : 0 ≤ t := Real.log_nonneg ((one_le_div hη).2 hη₁)
  let x := max 1 (t/l)
  have hx : 1 ≤ x := le_max_left _ _
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have htx : t ≤ x*l := (div_le_iff₀ hl).1 (le_max_right _ _)
  let s := Real.log x / a
  have hs : 0 ≤ s := div_nonneg (Real.log_nonneg hx) ha.le
  let n := ⌈s⌉₊
  have hn : s ≤ n := Nat.le_ceil s
  have hn' : (n : ℝ) ≤ s+1 := (Nat.ceil_lt_add_one hs).le
  have hxn : x ≤ (3/2 : ℝ)^n := by
    rw [← Real.exp_log hx0, show (3/2 : ℝ)^n = Real.exp ((n : ℝ)*a) by
      rw [Real.exp_nat_mul]
      change (3/2 : ℝ)^n = Real.exp (Real.log (3/2))^n
      rw [Real.exp_log (by norm_num : (0 : ℝ) < 3/2)]]
    exact Real.exp_le_exp.mpr ((div_le_iff₀ ha).1 hn)
  refine ⟨n, ?_, ?_⟩
  · have hb : (1/2 : ℝ) ^ ((3/2 : ℝ)^n) ≤ η := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 1/2),
        one_div, Real.log_inv, ← Real.exp_log hη]
      apply Real.exp_le_exp.mpr
      have h := htx.trans (mul_le_mul_of_nonneg_right hxn hl.le)
      simp only [t, one_div, Real.log_inv] at h
      linarith
    unfold bohrNativeRadius
    linarith
  · let γ := bohrNativeExponent
    have h5 : 0 < Real.log 5 := Real.log_pos (by norm_num)
    have hγ : 0 ≤ γ := div_nonneg h5.le ha.le
    have hxup : x ≤ (1+1/l)*(1+t) := by
      have hi : 0 ≤ 1/l := div_nonneg zero_le_one hl.le
      apply max_le
      · nlinarith [mul_nonneg hi ht]
      · rw [div_eq_mul_inv, one_div] at *
        nlinarith
    calc
      (5 : ℝ)^n = Real.exp ((n : ℝ) * Real.log 5) := by
        rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 5)]
      _ ≤ Real.exp ((s+1) * Real.log 5) := Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right hn' h5.le)
      _ = 5 * x^γ := by
        rw [show (s+1) * Real.log 5 = Real.log 5 + Real.log x * γ by
          dsimp [s, γ, bohrNativeExponent, a]; ring,
          Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 5), Real.rpow_def_of_pos hx0]
      _ ≤ 5 * ((1+1/l)*(1+t))^γ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hx0.le hxup hγ) (by norm_num)
      _ = _ := by
        simp only [Real.mul_rpow (by positivity : 0 ≤ 1+1/l) (by linarith : 0 ≤ 1+t), mul_assoc]
        rfl

#print axioms bohr_native_refinement_cost

end SixBirdsBH.Replica.Gravitational
