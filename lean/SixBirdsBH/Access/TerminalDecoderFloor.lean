import SixBirdsBH.Evaporation.FiniteBell
import SixBirdsBH.Replica.Scrambling.MatrixTraceNorm

/-! Bell overlap in positive blocks obtained by conditioning on a private copy. -/
noncomputable section
open scoped BigOperators ComplexOrder Matrix MatrixOrder Matrix.Norms.L2Operator
open SixBirdsQGGR

namespace SixBirdsBH.Access

variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]

omit [Fintype I] [DecidableEq I] [Nonempty I] in
private theorem sqrt_sum_bound (s : Finset I) (q : I → ℝ) (hq : ∀ i, 0 ≤ q i) :
    (∑ i ∈ s, Real.sqrt (q i)) ≤ Real.sqrt ((s.card : ℝ) * ∑ i ∈ s, q i) := by
  have h := Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul s
    (f := fun _ => (1 : ℝ)) (g := q) (r := fun i => Real.sqrt (q i))
    (fun _ _ => zero_le_one) (fun i _ => hq i) (fun i _ => by simp [Real.sq_sqrt (hq i)])
  exact Real.le_sqrt_of_sq_le (by simpa using h)

omit [DecidableEq I] [Nonempty I] in
private theorem sqrt_cross_sum_bound (M L : I → ℝ) (hM : ∀ s, 0 ≤ M s) (hL : ∀ s, 0 ≤ L s) :
    (∑ s, Real.sqrt (M s) * Real.sqrt (L s)) ≤
      Real.sqrt ((∑ s, M s) * ∑ s, L s) := by
  apply Real.le_sqrt_of_sq_le
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul Finset.univ
    (fun i _ => hM i) (fun i _ => hL i)
  intro i _
  rw [mul_pow, Real.sq_sqrt (hM i), Real.sq_sqrt (hL i)]

private theorem psd_entry_re_le {J : Type*} [Fintype J] [DecidableEq J]
    {S : Matrix J J ℂ} (hS : S.PosSemidef) (i j : J) :
    (S i j).re ≤ Real.sqrt (S i i).re * Real.sqrt (S j j).re := by
  have hnonneg : 0 ≤ S := Matrix.nonneg_iff_posSemidef.mpr hS
  obtain ⟨W, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hnonneg
  let col (i : J) : EuclideanSpace ℂ J := (WithLp.equiv 2 (J → ℂ)).symm (fun k => W k i)
  have he (i j : J) : (Wᴴ * W) i j = inner ℂ (col i) (col j) := by
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, PiLp.inner_apply, col, mul_comm]
  change ((Wᴴ * W) i j).re ≤ Real.sqrt ((Wᴴ * W) i i).re * Real.sqrt ((Wᴴ * W) j j).re
  rw [he i j, he i i, he j j]
  change _ ≤ Real.sqrt (RCLike.re (inner ℂ (col i) (col i))) *
    Real.sqrt (RCLike.re (inner ℂ (col j) (col j)))
  rw [← norm_eq_sqrt_re_inner, ← norm_eq_sqrt_re_inner]
  exact (Complex.re_le_norm _).trans (norm_inner_le_norm (col i) (col j))

/-- Bell overlap in the actual basis of like reference and output labels. -/
def terminalBellOverlap (S : Matrix (I × I) (I × I) ℂ) : ℝ :=
  (Matrix.trace ((Evaporation.bellDensity I).matrix * S)).re

private theorem terminal_bell_overlap_entries (S : Matrix (I × I) (I × I) ℂ) :
    terminalBellOverlap S = ((∑ i, ∑ j, (S (i, i) (j, j)).re) : ℝ) / Fintype.card I := by
  have hb (i j : I × I) : (Evaporation.bellDensity I).matrix i j =
      if i.1 = i.2 ∧ j.1 = j.2 then (Fintype.card I : ℂ)⁻¹ else 0 := by
    by_cases hi : i.1 = i.2 <;> by_cases hj : j.1 = j.2 <;>
      simp [Evaporation.bellDensity, Density.pure, Matrix.vecMulVec_apply,
        Evaporation.bellKet, Evaporation.bellCoefficient_sq, hi, hj]
  unfold terminalBellOverlap
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Complex.re_sum, hb, Fintype.sum_prod_type]
  simp [ite_mul, apply_ite, ite_and, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.mul_re,
    ← Finset.mul_sum, div_eq_inv_mul, Finset.sum_comm (f := fun i j : I => (S (i, i) (j, j)).re)]

omit [Nonempty I] in
private theorem terminal_bell_block_bound (S : Matrix (I × I) (I × I) ℂ)
    (hS : S.PosSemidef) (q : I → ℝ)
    (hdiag : ∀ a, (S (a, a) (a, a)).re ≤ q a) :
    (∑ a, ∑ b, (S (a, a) (b, b)).re) ≤ (∑ a, Real.sqrt (q a)) ^ 2 := by
  rw [pow_two, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro a _
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun b _ => (psd_entry_re_le hS (a, a) (b, b)).trans
    (mul_le_mul (Real.sqrt_le_sqrt (hdiag a)) (Real.sqrt_le_sqrt (hdiag b))
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

def privateCopyMismatch (q : I → I → ℝ) : ℝ :=
  ∑ s, ∑ a ∈ Finset.univ.erase s, q s a

/-- The private copy bound for all positive subnormalized decoder output
blocks with the declared reference marginals. The output itself may be mixed. -/
theorem terminal_bell_private_copy_bound (S : I → Matrix (I × I) (I × I) ℂ)
    (hS : ∀ s, (S s).PosSemidef) (q : I → I → ℝ) (hq : ∀ s a, 0 ≤ q s a)
    (htotal : ∑ s, ∑ a, q s a = 1)
    (hmarginal : ∀ s a, (∑ b, S s (b, a) (b, a)).re = q s a) :
    let m := privateCopyMismatch q
    let d : ℝ := Fintype.card I
    terminalBellOverlap (∑ s, S s) ≤
      (1 + (d - 2) * m + 2 * Real.sqrt ((d - 1) * m * (1 - m))) / d := by
  dsimp only
  let d : ℝ := Fintype.card I
  let M (s : I) := q s s
  let L (s : I) := ∑ a ∈ Finset.univ.erase s, q s a
  let m := privateCopyMismatch q
  have hd : 0 < d := by
    dsimp [d]
    exact_mod_cast Fintype.card_pos (α := I)
  have hd₁ : 0 ≤ d - 1 := by
    apply sub_nonneg.mpr
    dsimp [d]
    exact_mod_cast (Fintype.card_pos (α := I) : 1 ≤ Fintype.card I)
  have hL (s : I) : 0 ≤ L s := Finset.sum_nonneg fun a _ => hq s a
  have hm : 0 ≤ m := Finset.sum_nonneg fun s _ => hL s
  have hsplit (s : I) (f : I → ℝ) :
      (∑ a, f a) = f s + ∑ a ∈ Finset.univ.erase s, f a := by
    rw [add_comm, Finset.sum_erase_add _ _ (Finset.mem_univ s)]
  have hMsum : ∑ s, M s = 1 - m := by
    have he : (∑ s, ∑ a, q s a) = ∑ s, (M s + L s) :=
      Finset.sum_congr rfl fun s _ => hsplit s (q s)
    rw [he, Finset.sum_add_distrib] at htotal
    exact eq_sub_of_add_eq htotal
  have hdiag (s a : I) : (S s (a, a) (a, a)).re ≤ q s a := by
    rw [← hmarginal s a, Complex.re_sum]
    exact Finset.single_le_sum (f := fun b => (S s (b, a) (b, a)).re)
      (fun b _ => (RCLike.nonneg_iff.mp (hS s).diag_nonneg).1) (Finset.mem_univ a)
  have hblock (s : I) :
      (∑ a, ∑ b, (S s (a, a) (b, b)).re) ≤
        (Real.sqrt (M s) + Real.sqrt ((d - 1) * L s)) ^ 2 := by
    refine (terminal_bell_block_bound (S s) (hS s) (q s) (hdiag s)).trans ?_
    have hcard : ((Finset.univ.erase s).card : ℝ) = d - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ s), Finset.card_univ, Nat.cast_sub
        (Fintype.card_pos (α := I))]
      norm_num [d]
    rw [hsplit s (fun a => Real.sqrt (q s a))]
    have hsq := sqrt_sum_bound (Finset.univ.erase s) (q s) (hq s)
    rw [hcard] at hsq
    exact pow_le_pow_left₀ (add_nonneg (Real.sqrt_nonneg _) (Finset.sum_nonneg
      fun a _ => Real.sqrt_nonneg (q s a))) (add_le_add_right hsq _) 2
  have hcross := sqrt_cross_sum_bound M (fun s => (d - 1) * L s)
    (fun s => hq s s) (fun s => mul_nonneg hd₁ (hL s))
  rw [hMsum, ← Finset.mul_sum] at hcross
  change (∑ s, Real.sqrt (M s) * Real.sqrt ((d - 1) * L s)) ≤
    Real.sqrt ((1 - m) * ((d - 1) * m)) at hcross
  rw [show (1 - m) * ((d - 1) * m) = (d - 1) * m * (1 - m) by ring] at hcross
  rw [terminal_bell_overlap_entries]
  apply (div_le_div_iff_of_pos_right hd).mpr
  simp only [Matrix.sum_apply, Complex.re_sum]
  have hexchange (a : I) :
      (∑ b, ∑ s, (S s (a, a) (b, b)).re) =
        ∑ s, ∑ b, (S s (a, a) (b, b)).re := Finset.sum_comm
  simp_rw [hexchange]
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ s, (Real.sqrt (M s) + Real.sqrt ((d - 1) * L s)) ^ 2 :=
      Finset.sum_le_sum fun s _ => hblock s
    _ = (1 - m) + (d - 1) * m +
        2 * ∑ s, Real.sqrt (M s) * Real.sqrt ((d - 1) * L s) := by
      have he (s : I) : (Real.sqrt (M s) + Real.sqrt ((d - 1) * L s)) ^ 2 =
          M s + (d - 1) * L s + 2 * (Real.sqrt (M s) * Real.sqrt ((d - 1) * L s)) := by
        rw [add_sq, Real.sq_sqrt (hq s s), Real.sq_sqrt (mul_nonneg hd₁ (hL s))]
        ring
      simp_rw [he, Finset.sum_add_distrib, ← Finset.mul_sum, hMsum]
      rfl
    _ ≤ _ := by linarith only [hcross]

/-- For two normalized states the Bell-projector gap is bounded by the
half-trace distance. Use the unitary reflection through the Bell vector. -/
theorem terminal_bell_le_halftrace (early output : Density (I × I)) :
    terminalBellOverlap early.matrix - terminalBellOverlap output.matrix ≤
      traceNorm (early.matrix - output.matrix) / 2 := by
  let P := (Evaporation.bellDensity I).matrix
  let T := P + P - 1
  let X := early.matrix - output.matrix
  have hP : P * P = P := by
    change (Matrix.vecMulVec _ _) * (Matrix.vecMulVec _ _) = Matrix.vecMulVec _ _
    rw [Matrix.vecMulVec_mul_vecMulVec]
    have hn : star (Evaporation.bellKet I) ⬝ᵥ Evaporation.bellKet I = 1 := by
      simpa [dotProduct, Pi.star_apply, mul_comm] using Evaporation.bellKet_normalized I
    rw [hn, one_smul]
  have hHerm : Pᴴ = P := (Evaporation.bellDensity I).positive.isHermitian.eq
  have hT : Tᴴ * T = 1 := by
    simp only [T, Matrix.conjTranspose_sub, Matrix.conjTranspose_add, Matrix.conjTranspose_one,
      hHerm, sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one, add_mul, mul_add, hP]
    abel
  have hU : T ∈ Matrix.unitaryGroup (I × I) ℂ := Matrix.mem_unitaryGroup_iff'.mpr hT
  have hn := Replica.Scrambling.matrix_unitary_norm_le_one ⟨T, hU⟩
  have ht := (Replica.Scrambling.trace_pair_le_traceNorm T X).trans
    (mul_le_of_le_one_left (Replica.Scrambling.traceNorm_nonneg_all X) hn)
  have htr : X.trace = 0 := by
    simp [X, Matrix.trace_sub, early.trace_one, output.trace_one]
  have he : (Matrix.trace (T * X)).re =
      2 * (terminalBellOverlap early.matrix - terminalBellOverlap output.matrix) := by
    unfold terminalBellOverlap
    change _ = 2 * ((Matrix.trace (P * early.matrix)).re - (Matrix.trace (P * output.matrix)).re)
    rw [show T * X = P * X + P * X - X by simp [T, sub_mul, add_mul]]
    rw [Matrix.trace_sub, Matrix.trace_add, htr, sub_zero]
    simp [X, mul_sub, Matrix.trace_sub, Complex.add_re, Complex.sub_re]
    ring
  rw [he] at ht
  linarith

private theorem mismatch_product_bound {m b : ℝ} (hmb : m ≤ b) (hb : b ≤ 1 / 2) :
    m * (1 - m) ≤ b * (1 - b) := by
  nlinarith only [mul_nonneg (sub_nonneg.mpr hmb)
    (show 0 ≤ 1 - m - b by linarith)]

/-- The individual floor with both calibration allowances equal to 1/64. -/
private theorem two_dimensional_floor {m : ℝ} (hmb : m ≤ 1 / 64)
    (f g e : ℝ) (hf : 63 / 64 ≤ f) (hg : g ≤ 1 / 2 + Real.sqrt (m * (1 - m)))
    (he : f - g ≤ e) : (31 - Real.sqrt 63) / 64 ≤ e ∧ 1 / 3 < e := by
  have hprod := mismatch_product_bound hmb (by norm_num)
  have hs : Real.sqrt (m * (1 - m)) ≤ Real.sqrt 63 / 64 := by
    convert Real.sqrt_le_sqrt hprod using 1
    norm_num [show (1 / 64 : ℝ) * (1 - 1 / 64) = 63 / 64 ^ 2 by norm_num,
      Real.sqrt_div, Real.sqrt_sq_eq_abs]
  have hr : Real.sqrt 63 < 29 / 3 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  constructor <;> linarith

/-- The joint floor with the two per-output allowances combined. -/
private theorem four_dimensional_floor {m : ℝ} (hmb : m ≤ 2 / 64)
    (f g e : ℝ) (hf : 62 / 64 ≤ f)
    (hg : g ≤ (1 + 2 * m + 2 * Real.sqrt (3 * m * (1 - m))) / 4)
    (he : f - g ≤ e) : (45 - Real.sqrt 93) / 64 ≤ e ∧ 1 / 2 < e := by
  have hprod := mismatch_product_bound hmb (by norm_num)
  have hs : Real.sqrt (3 * m * (1 - m)) ≤ Real.sqrt 93 / 32 := by
    have hthree : (0 : ℝ) ≤ 3 := by norm_num
    have ht : 3 * m * (1 - m) ≤ 93 / 32 ^ 2 := by
      linarith only [mul_le_mul_of_nonneg_left hprod hthree]
    convert Real.sqrt_le_sqrt ht using 1
    norm_num [Real.sqrt_div, Real.sqrt_sq_eq_abs]
  have hr : Real.sqrt 93 < 13 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  constructor <;> linarith

/-- The individual floor for two-dimensional output, on the full output state. -/
theorem terminal_two_dimensional_floor (hd : Fintype.card I = 2)
    (early output : Density (I × I)) (S : I → Matrix (I × I) (I × I) ℂ)
    (hS : ∀ s, (S s).PosSemidef) (hsum : ∑ s, S s = output.matrix)
    (q : I → I → ℝ) (hq : ∀ s a, 0 ≤ q s a) (htotal : ∑ s, ∑ a, q s a = 1)
    (hmarginal : ∀ s a, (∑ b, S s (b, a) (b, a)).re = q s a)
    (hf : 63 / 64 ≤ terminalBellOverlap early.matrix) (hm : privateCopyMismatch q ≤ 1 / 64) :
    (31 - Real.sqrt 63) / 64 ≤ traceNorm (early.matrix - output.matrix) / 2 ∧
      1 / 3 < traceNorm (early.matrix - output.matrix) / 2 := by
  have hg := terminal_bell_private_copy_bound S hS q hq htotal hmarginal
  dsimp only at hg
  rw [hsum, hd] at hg
  have hg' : terminalBellOverlap output.matrix ≤
      1 / 2 + Real.sqrt (privateCopyMismatch q * (1 - privateCopyMismatch q)) := by
    norm_num at hg
    linarith
  exact two_dimensional_floor hm _ _ _ hf hg' (terminal_bell_le_halftrace early output)

/-- The joint floor for the four-dimensional output formed by a pair of qubits. -/
theorem terminal_four_dimensional_floor (hd : Fintype.card I = 4)
    (early output : Density (I × I)) (S : I → Matrix (I × I) (I × I) ℂ)
    (hS : ∀ s, (S s).PosSemidef) (hsum : ∑ s, S s = output.matrix)
    (q : I → I → ℝ) (hq : ∀ s a, 0 ≤ q s a) (htotal : ∑ s, ∑ a, q s a = 1)
    (hmarginal : ∀ s a, (∑ b, S s (b, a) (b, a)).re = q s a)
    (hf : 62 / 64 ≤ terminalBellOverlap early.matrix) (hm : privateCopyMismatch q ≤ 2 / 64) :
    (45 - Real.sqrt 93) / 64 ≤ traceNorm (early.matrix - output.matrix) / 2 ∧
      1 / 2 < traceNorm (early.matrix - output.matrix) / 2 := by
  have hg := terminal_bell_private_copy_bound S hS q hq htotal hmarginal
  dsimp only at hg
  rw [hsum, hd] at hg
  exact four_dimensional_floor hm _ _ _ hf (by norm_num at hg; exact hg)
    (terminal_bell_le_halftrace early output)

#print axioms terminal_bell_private_copy_bound
#print axioms terminal_bell_le_halftrace
#print axioms terminal_two_dimensional_floor
#print axioms terminal_four_dimensional_floor

end SixBirdsBH.Access
