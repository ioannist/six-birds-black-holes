import SixBirdsBH.Replica.Gravitational.WallFactoryBlocks

/-! Normalized symmetric Sylvester matrix on dyadic dimension `D = 2^d`, balanced
parity-aware diagonal blocks, and unconditional partition-preserving fallback `fallbackMat`
satisfying `‖fallbackMat‖ ≤ 3` and `Core` on every occupancy table. -/
noncomputable section
namespace SixBirdsBH.Replica.Gravitational.WallFactory
open Matrix Filter MeasureTheory MeasureTheory.Measure Set Real
open scoped ENNReal Topology BigOperators ComplexConjugate Matrix.Norms.L2Operator
open SixBirdsBH.Replica.Gravitational.WallInverse
open SixBirdsBH.Replica.Gravitational.Joint
open SixBirdsBH.Replica.Scrambling
set_option maxHeartbeats 650000

/-- Unnormalized symmetric Walsh-Hadamard matrix on `Fin (2^d)`. -/
def walshNat : (d : ℕ) → Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℝ
  | 0 => Matrix.of fun _ _ => 1
  | d + 1 => Matrix.of fun i j =>
      (if 2 ^ d ≤ i.val ∧ 2 ^ d ≤ j.val then -1 else 1) *
        walshNat d ⟨i.val % 2 ^ d, Nat.mod_lt _ (by positivity)⟩
          ⟨j.val % 2 ^ d, Nat.mod_lt _ (by positivity)⟩

theorem walshNat_symm : ∀ (d : ℕ) (i j : Fin (2 ^ d)), walshNat d i j = walshNat d j i
  | 0, _, _ => rfl
  | d + 1, i, j => by
      simp only [walshNat, Matrix.of_apply, walshNat_symm d]
      congr 1
      by_cases hi : 2 ^ d ≤ i.val <;> by_cases hj : 2 ^ d ≤ j.val <;> simp [hi, hj]

theorem walshNat_sq : ∀ (d : ℕ) (i j : Fin (2 ^ d)), (walshNat d i j) ^ 2 = 1
  | 0, _, _ => by simp [walshNat]
  | d + 1, i, j => by
      simp only [walshNat, Matrix.of_apply, mul_pow, walshNat_sq d]
      split_ifs <;> norm_num

private def splitHalf (d : ℕ) : Fin 2 × Fin (2 ^ d) ≃ Fin (2 ^ (d + 1)) :=
  finProdFinEquiv.trans (finCongr (by ring))

private theorem splitHalf_val (d : ℕ) (b : Fin 2) (r : Fin (2 ^ d)) :
    (splitHalf d (b, r)).val = b.val * 2 ^ d + r.val := by
  simp [splitHalf, finProdFinEquiv, Nat.mul_comm, Nat.add_comm]

private theorem walshNat_split (d : ℕ) (bi bj : Fin 2) (ri rj : Fin (2 ^ d)) :
    walshNat (d + 1) (splitHalf d (bi, ri)) (splitHalf d (bj, rj)) =
      (if bi = 1 ∧ bj = 1 then -1 else 1) * walshNat d ri rj := by
  simp only [walshNat, Matrix.of_apply, splitHalf_val]
  have h1 : (2 ^ d ≤ bi.val * 2 ^ d + ri.val) ↔ bi = 1 := by
    fin_cases bi
    · simp [ri.isLt]
    · simp
  have h2 : (2 ^ d ≤ bj.val * 2 ^ d + rj.val) ↔ bj = 1 := by
    fin_cases bj
    · simp [rj.isLt]
    · simp
  have hm1 : ⟨(bi.val * 2 ^ d + ri.val) % 2 ^ d, Nat.mod_lt _ (by positivity)⟩ = ri := by
    apply Fin.ext; dsimp only; rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt ri.isLt]
  have hm2 : ⟨(bj.val * 2 ^ d + rj.val) % 2 ^ d, Nat.mod_lt _ (by positivity)⟩ = rj := by
    apply Fin.ext; dsimp only; rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt rj.isLt]
  simp only [h1, h2, hm1, hm2]

theorem walshNat_mul_sum : ∀ (d : ℕ) (i j : Fin (2 ^ d)),
    ∑ k : Fin (2 ^ d), walshNat d i k * walshNat d j k = if i = j then (2 ^ d : ℝ) else 0
  | 0, i, j => by
      have hij : i = j := Fin.ext (by
        have hi : i.val < 1 := i.isLt
        have hj : j.val < 1 := j.isLt
        omega)
      subst hij
      simp [walshNat]
  | d + 1, i, j => by
      obtain ⟨⟨bi, ri⟩, hri⟩ := (splitHalf d).surjective i
      obtain ⟨⟨bj, rj⟩, hrj⟩ := (splitHalf d).surjective j
      subst hri; subst hrj
      rw [← (splitHalf d).sum_comp]
      rw [Fintype.sum_prod_type]
      simp_rw [walshNat_split]
      have hfactor : ∀ bk : Fin 2, ∀ rk : Fin (2 ^ d),
          (if bi = 1 ∧ bk = 1 then (-1 : ℝ) else 1) * walshNat d ri rk *
            ((if bj = 1 ∧ bk = 1 then (-1 : ℝ) else 1) * walshNat d rj rk) =
          ((if bi = 1 ∧ bk = 1 then (-1 : ℝ) else 1) *
            (if bj = 1 ∧ bk = 1 then (-1 : ℝ) else 1)) * (walshNat d ri rk * walshNat d rj rk) := by
        intro _ _; ring
      simp_rw [hfactor, ← Finset.mul_sum, walshNat_mul_sum d ri rj, ← Finset.sum_mul]
      have hbit : ∑ bk : Fin 2, (if bi = 1 ∧ bk = 1 then (-1 : ℝ) else 1) *
          (if bj = 1 ∧ bk = 1 then (-1 : ℝ) else 1) = if bi = bj then 2 else 0 := by
        fin_cases bi <;> fin_cases bj <;> simp [Fin.sum_univ_two]; norm_num
      rw [hbit]
      by_cases hb : bi = bj <;> by_cases hr : ri = rj
      · subst hb; subst hr; simp [pow_succ']
      · have hne : splitHalf d (bi, ri) ≠ splitHalf d (bj, rj) :=
          fun h => hr (congrArg Prod.snd ((splitHalf d).injective h))
        rw [if_neg hne]; simp [hb, hr]
      · have hne : splitHalf d (bi, ri) ≠ splitHalf d (bj, rj) :=
          fun h => hb (congrArg Prod.fst ((splitHalf d).injective h))
        rw [if_neg hne]; simp [hb, hr]
      · have hne : splitHalf d (bi, ri) ≠ splitHalf d (bj, rj) :=
          fun h => hb (congrArg Prod.fst ((splitHalf d).injective h))
        rw [if_neg hne]; simp [hb, hr]

/-- Normalized symmetric Sylvester matrix `H_D` with `D = 2^d`. -/
def sylvester (d : ℕ) : Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ :=
  ((Real.sqrt ((2 ^ d : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) • (walshNat d).map Complex.ofReal

theorem sylvester_isHermitian (d : ℕ) : (sylvester d).IsHermitian := by
  ext i j
  simp only [sylvester, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.map_apply,
    smul_eq_mul, StarMul.star_mul, Complex.star_def, Complex.conj_ofReal, walshNat_symm d j i,
    mul_comm]

theorem sylvester_mem_unitary (d : ℕ) :
    sylvester d ∈ Matrix.unitaryGroup (Fin (2 ^ d)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  have hstar : star (sylvester d) = sylvester d := (sylvester_isHermitian d).eq
  change sylvester d * star (sylvester d) = 1
  rw [hstar]
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  have h2d : (0 : ℝ) < (2 ^ d : ℕ) := by positivity
  simp only [sylvester, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
  have hsum : (∑ k : Fin (2 ^ d),
      ((Real.sqrt ((2 ^ d : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) * (walshNat d i k : ℂ) *
      (((Real.sqrt ((2 ^ d : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) * (walshNat d k j : ℂ))) =
      ((Real.sqrt ((2 ^ d : ℕ) : ℝ)⁻¹ ^ 2 : ℝ) : ℂ) *
        ∑ k : Fin (2 ^ d), ((walshNat d i k * walshNat d j k : ℝ) : ℂ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [walshNat_symm d k j]
    push_cast
    ring
  rw [hsum, Real.sq_sqrt (inv_nonneg.mpr h2d.le)]
  have hm := walshNat_mul_sum d i j
  rw [← Complex.ofReal_sum (Finset.univ) (fun k => walshNat d i k * walshNat d j k), hm]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, Nat.cast_pow, Nat.cast_ofNat]
    rw [← Complex.ofReal_mul, inv_mul_cancel₀ (by positivity)]
    simp
  · simp [hij]

theorem sylvester_opNorm_le (d : ℕ) : ‖sylvester d‖ ≤ 1 :=
  l2_opNorm_unitary_le ⟨sylvester d, sylvester_mem_unitary d⟩

theorem sylvester_entry_normSq (d : ℕ) (i j : Fin (2 ^ d)) :
    Complex.normSq (sylvester d i j) = ((2 ^ d : ℕ) : ℝ)⁻¹ := by
  have h2d : (0 : ℝ) ≤ (2 ^ d : ℕ) := by positivity
  simp only [sylvester, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
    ← Complex.ofReal_mul, Complex.normSq_ofReal]
  rw [← sq, mul_pow, Real.sq_sqrt (inv_nonneg.mpr h2d), walshNat_sq d, mul_one]

/-- Parity-aware diagonal amplitudes for block size `n` at dimension `D`. -/
def balancedDiagVec (D n : ℕ) (i : Fin n) : ℝ :=
  if n ≤ 1 then 0
  else if Even n then
    if i.val < n / 2 then Real.sqrt (((n : ℝ) ^ 2 - 1) / ((D : ℝ) * n))
    else -Real.sqrt (((n : ℝ) ^ 2 - 1) / ((D : ℝ) * n))
  else
    if i.val < n / 2 then Real.sqrt (((n : ℝ) + 1) / (D : ℝ))
    else if i.val < 2 * (n / 2) then -Real.sqrt (((n : ℝ) + 1) / (D : ℝ))
    else 0

theorem balancedDiagVec_sum (D n : ℕ) : ∑ i : Fin n, balancedDiagVec D n i = 0 := by
  by_cases hn1 : n ≤ 1
  · simp [balancedDiagVec, hn1]
  · by_cases hev : Even n
    · obtain ⟨m, rfl⟩ := hev
      have hhalf : 2 * m = m + m := by omega
      let s1 : Finset (Fin (m + m)) := Finset.univ.filter (fun i => i.val < m)
      let s2 : Finset (Fin (m + m)) := Finset.univ.filter (fun i => ¬ i.val < m)
      have hc1 : s1.card = m := by
        have h : s1 = Finset.image (fun r : Fin m => ⟨r.val, by omega⟩) Finset.univ := by
          ext i
          simp only [s1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          constructor
          · intro hi; exact ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
          · rintro ⟨r, rfl⟩; exact r.isLt
        rw [h, Finset.card_image_of_injective _ (fun a b h => Fin.ext (Fin.mk.inj h)),
          Finset.card_fin]
      have hc2 : s2.card = m := by
        have h : s1.card + s2.card = m + m := by
          have hu : s1 ∪ s2 = Finset.univ := Finset.filter_union_filter_not_eq _ _
          rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter_not _ _ _), hu,
            Finset.card_univ, Fintype.card_fin]
        omega
      have hsum := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin (m + m)))
        (fun i => i.val < m) (fun i => balancedDiagVec D (m + m) i)
      have h_eq : ∑ i : Fin (m + m), balancedDiagVec D (m + m) i =
          ∑ i ∈ s1, balancedDiagVec D (m + m) i + ∑ i ∈ s2, balancedDiagVec D (m + m) i :=
        hsum.symm
      have hev2 : Even (m + m) := ⟨m, rfl⟩
      have hs1 : ∑ i ∈ s1, balancedDiagVec D (m + m) i =
          m * Real.sqrt (((((m + m : ℕ) : ℝ)) ^ 2 - 1) / ((D : ℝ) * (m + m))) := by
        have hconst : ∀ i ∈ s1, balancedDiagVec D (m + m) i =
            Real.sqrt (((((m + m : ℕ) : ℝ)) ^ 2 - 1) / ((D : ℝ) * (m + m))) := by
          intro i hi
          have hlt : i.val < (m + m) / 2 := by
            have := (Finset.mem_filter.mp hi).2; omega
          simp [balancedDiagVec, hn1, hev2, hlt]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, hc1, nsmul_eq_mul]
      have hs2 : ∑ i ∈ s2, balancedDiagVec D (m + m) i =
          -(m * Real.sqrt (((((m + m : ℕ) : ℝ)) ^ 2 - 1) / ((D : ℝ) * (m + m)))) := by
        have hconst : ∀ i ∈ s2, balancedDiagVec D (m + m) i =
            -Real.sqrt (((((m + m : ℕ) : ℝ)) ^ 2 - 1) / ((D : ℝ) * (m + m))) := by
          intro i hi
          have hnot : ¬ i.val < (m + m) / 2 := by
            have := (Finset.mem_filter.mp hi).2; omega
          simp [balancedDiagVec, hn1, hev2, hnot]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, hc2, nsmul_eq_mul]
        ring
      rw [h_eq, hs1, hs2, add_neg_cancel]
    · have hhalf : 2 * (n / 2) + 1 = n := by
        have := Nat.div_add_mod n 2
        have hm := Nat.odd_iff.mp (Nat.not_even_iff_odd.mp hev)
        omega
      let m := n / 2
      let s1 : Finset (Fin n) := Finset.univ.filter (fun i => i.val < m)
      let s2 : Finset (Fin n) := Finset.univ.filter (fun i => m ≤ i.val ∧ i.val < 2 * m)
      have hc1 : s1.card = m := by
        have h : s1 = Finset.image (fun r : Fin m => ⟨r.val, by omega⟩) Finset.univ := by
          ext i
          simp only [s1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          constructor
          · intro hi; exact ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
          · rintro ⟨r, rfl⟩; exact r.isLt
        rw [h, Finset.card_image_of_injective _ (fun a b h => Fin.ext (Fin.mk.inj h)),
          Finset.card_fin]
      have hc2 : s2.card = m := by
        have hmh : 2 * m + 1 = n := hhalf
        have h : s2 = Finset.image (fun r : Fin m => ⟨m + r.val, by have := r.isLt; omega⟩)
            Finset.univ := by
          ext i
          simp only [s2, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          constructor
          · rintro ⟨h1, h2⟩; exact ⟨⟨i.val - m, by omega⟩, Fin.ext (by dsimp only; omega)⟩
          · rintro ⟨r, rfl⟩; dsimp only; have := r.isLt; exact ⟨by omega, by omega⟩
        rw [h, Finset.card_image_of_injective _ (fun a b h => Fin.ext (by
          have := Fin.mk.inj h; omega)), Finset.card_fin]
      have hsplit : ∑ i : Fin n, balancedDiagVec D n i =
          ∑ i ∈ s1, balancedDiagVec D n i + ∑ i ∈ s2, balancedDiagVec D n i := by
        have hz : ∀ i : Fin n, ¬ (i.val < m) → ¬ (m ≤ i.val ∧ i.val < 2 * m) →
            balancedDiagVec D n i = 0 := by
          intro i h1 h2
          have h1' : ¬ i.val < n / 2 := h1
          have h2' : ¬ i.val < 2 * (n / 2) := fun h => h2 ⟨Nat.not_lt.mp h1, h⟩
          simp [balancedDiagVec, hn1, hev, h1', h2']
        rw [← Finset.sum_subset (Finset.subset_univ (s1 ∪ s2))]
        · rw [Finset.sum_union]
          rw [Finset.disjoint_filter]
          intro i _ h1 h2; omega
        · intro i _ hi
          simp only [s1, s2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
            not_or] at hi
          exact hz i hi.1 hi.2
      have hs1 : ∑ i ∈ s1, balancedDiagVec D n i =
          m * Real.sqrt (((n : ℝ) + 1) / (D : ℝ)) := by
        have hconst : ∀ i ∈ s1, balancedDiagVec D n i = Real.sqrt (((n : ℝ) + 1) / (D : ℝ)) := by
          intro i hi
          have hlt : i.val < n / 2 := (Finset.mem_filter.mp hi).2
          simp [balancedDiagVec, hn1, hev, hlt]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, hc1, nsmul_eq_mul]
      have hs2 : ∑ i ∈ s2, balancedDiagVec D n i =
          -(m * Real.sqrt (((n : ℝ) + 1) / (D : ℝ))) := by
        have hconst : ∀ i ∈ s2, balancedDiagVec D n i = -Real.sqrt (((n : ℝ) + 1) / (D : ℝ)) := by
          intro i hi
          have ⟨h1, h2⟩ := (Finset.mem_filter.mp hi).2
          have hnot : ¬ i.val < n / 2 := Nat.not_lt.mpr h1
          have hlt2 : i.val < 2 * (n / 2) := h2
          simp [balancedDiagVec, hn1, hev, hnot, hlt2]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, hc2, nsmul_eq_mul]
        ring
      rw [hsplit, hs1, hs2, add_neg_cancel]

theorem balancedDiagVec_sq_sum {D n : ℕ} (hD : 0 < D) (hn : 1 ≤ n) :
    ∑ i : Fin n, (balancedDiagVec D n i) ^ 2 = ((n : ℝ) ^ 2 - 1) / (D : ℝ) := by
  have hDr : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  by_cases hn1 : n ≤ 1
  · have : n = 1 := by omega
    subst this
    simp [balancedDiagVec]
  · have hn2 : 2 ≤ n := by omega
    have hnr : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    by_cases hev : Even n
    · have hnn : 0 ≤ ((n : ℝ) ^ 2 - 1) / ((D : ℝ) * n) :=
        div_nonneg (by nlinarith) (by positivity)
      have hsq (i : Fin n) : (balancedDiagVec D n i) ^ 2 = ((n : ℝ) ^ 2 - 1) / ((D : ℝ) * n) := by
        simp only [balancedDiagVec, hn1, ↓reduceIte, hev]
        split_ifs <;> simp [Real.sq_sqrt hnn]
      simp_rw [hsq]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hDr.ne', show (n : ℝ) ≠ 0 by positivity]
    · let m := n / 2
      have hm_eq : 2 * m + 1 = n := by
        have := Nat.div_add_mod n 2
        have hmod := Nat.odd_iff.mp (Nat.not_even_iff_odd.mp hev)
        omega
      let s := Finset.univ.filter (fun i : Fin n => i.val < 2 * m)
      have hsc : s.card = 2 * m := by
        have h : s = Finset.image (fun r : Fin (2 * m) => ⟨r.val, by omega⟩) Finset.univ := by
          ext i
          simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          constructor
          · intro hi; exact ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
          · rintro ⟨r, rfl⟩; exact r.isLt
        rw [h, Finset.card_image_of_injective _ (fun a b h => Fin.ext (Fin.mk.inj h)),
          Finset.card_fin]
      have hsum : ∑ i : Fin n, (balancedDiagVec D n i) ^ 2 =
          ∑ i ∈ s, (balancedDiagVec D n i) ^ 2 := by
        rw [← Finset.sum_subset (Finset.subset_univ s)]
        intro i _ hi
        simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        have h1 : ¬ i.val < n / 2 := by omega
        have h2 : ¬ i.val < 2 * (n / 2) := hi
        simp [balancedDiagVec, hn1, hev, h1, h2]
      have hconst : ∀ i ∈ s, (balancedDiagVec D n i) ^ 2 = ((n : ℝ) + 1) / (D : ℝ) := by
        intro i hi
        have hlt : i.val < 2 * (n / 2) := (Finset.mem_filter.mp hi).2
        have hnn : 0 ≤ ((n : ℝ) + 1) / (D : ℝ) := by positivity
        by_cases h1 : i.val < n / 2
        · simp only [balancedDiagVec, hn1, ↓reduceIte, hev, h1]
          exact Real.sq_sqrt hnn
        · simp only [balancedDiagVec, hn1, ↓reduceIte, hev, h1, hlt, neg_sq]
          exact Real.sq_sqrt hnn
      rw [hsum, Finset.sum_congr rfl hconst, Finset.sum_const, hsc, nsmul_eq_mul]
      have h2m : ((2 * m : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [show 2 * m = n - 1 by omega, Nat.cast_sub hn]
        simp
      rw [h2m]
      field_simp [hDr.ne']
      ring

theorem balancedDiagVec_abs_le_one {D n : ℕ} (hD : 0 < D) (hDeven : Even D) (hnD : n ≤ D)
    (i : Fin n) : |balancedDiagVec D n i| ≤ 1 := by
  have hDr : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  by_cases hn1 : n ≤ 1
  · simp [balancedDiagVec, hn1]
  · have hn2 : 2 ≤ n := by omega
    have hnr : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    have hnDr : (n : ℝ) ≤ D := by exact_mod_cast hnD
    by_cases hev : Even n
    · have hle : ((n : ℝ) ^ 2 - 1) / ((D : ℝ) * n) ≤ 1 := by
        rw [div_le_one (by positivity)]
        nlinarith
      have hsq : Real.sqrt (((n : ℝ) ^ 2 - 1) / ((D : ℝ) * n)) ≤ 1 :=
        (Real.sqrt_le_one).mpr hle
      simp only [balancedDiagVec, hn1, ↓reduceIte, hev]
      split_ifs
      · simpa only [abs_of_nonneg (Real.sqrt_nonneg _)] using hsq
      · simpa only [abs_neg, abs_of_nonneg (Real.sqrt_nonneg _)] using hsq
    · have hnlt : n < D := lt_of_le_of_ne hnD (fun h => hev (h ▸ hDeven))
      have hn1D : (n : ℝ) + 1 ≤ D := by exact_mod_cast hnlt
      have hle : ((n : ℝ) + 1) / (D : ℝ) ≤ 1 := (div_le_one hDr).mpr hn1D
      have hsq : Real.sqrt (((n : ℝ) + 1) / (D : ℝ)) ≤ 1 := (Real.sqrt_le_one).mpr hle
      simp only [balancedDiagVec, hn1, ↓reduceIte, hev]
      split_ifs
      · simpa only [abs_of_nonneg (Real.sqrt_nonneg _)] using hsq
      · simpa only [abs_neg, abs_of_nonneg (Real.sqrt_nonneg _)] using hsq
      · norm_num

def fallbackDiag (d : ℕ) {C : Type*} [Fintype C] [DecidableEq C] (s : Fin (2 ^ d) → C)
    (u : C) : Matrix (FibreOf s u) (FibreOf s u) ℂ :=
  Matrix.diagonal fun i =>
    ((balancedDiagVec (2 ^ d) (Fintype.card (FibreOf s u))
      (Fintype.equivFin (FibreOf s u) i) : ℝ) : ℂ)

def fallbackBlocks (d : ℕ) {C : Type*} [Fintype C] [DecidableEq C] (s : Fin (2 ^ d) → C) :
    Matrix (Σ u, FibreOf s u) (Σ u, FibreOf s u) ℂ :=
  asBlocks s (sylvester d) - pinchBlocks (asBlocks s (sylvester d)) +
    diagBlocks (fallbackDiag d s)

def fallbackMat (d : ℕ) {C : Type*} [Fintype C] [DecidableEq C] (s : Fin (2 ^ d) → C) :
    Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ :=
  unblocks s (fallbackBlocks d s)

theorem fallbackMat_opNorm_le {d : ℕ} (hd : 1 ≤ d) {C : Type*} [Fintype C] [DecidableEq C]
    (s : Fin (2 ^ d) → C) :
    ‖fallbackMat d s‖ ≤ 3 := by
  have hDeven : Even (2 ^ d) := by
    obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
    exact ⟨2 ^ m, by ring⟩
  have hDpos : 0 < 2 ^ d := by positivity
  rw [fallbackMat, l2_opNorm_unblocks]
  have h1 : ‖asBlocks s (sylvester d)‖ ≤ 1 := by
    rw [l2_opNorm_asBlocks]
    exact sylvester_opNorm_le d
  have h2 : ‖pinchBlocks (asBlocks s (sylvester d))‖ ≤ 1 :=
    (pinchBlocks_opNorm_le _).trans h1
  have h3 : ‖diagBlocks (fallbackDiag d s)‖ ≤ 1 := by
    refine diagBlocks_opNorm_le _ zero_le_one fun u => ?_
    rw [fallbackDiag, Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    have hcard : Fintype.card (FibreOf s u) ≤ 2 ^ d := by
      simpa using Fintype.card_le_of_injective (fun p : FibreOf s u => p.1) Subtype.val_injective
    simpa [Complex.norm_real, Real.norm_eq_abs] using
      balancedDiagVec_abs_le_one hDpos hDeven hcard (Fintype.equivFin (FibreOf s u) i)
  calc ‖asBlocks s (sylvester d) - pinchBlocks (asBlocks s (sylvester d)) +
          diagBlocks (fallbackDiag d s)‖
      ≤ ‖asBlocks s (sylvester d) - pinchBlocks (asBlocks s (sylvester d))‖ +
          ‖diagBlocks (fallbackDiag d s)‖ := norm_add_le _ _
    _ ≤ (‖asBlocks s (sylvester d)‖ + ‖pinchBlocks (asBlocks s (sylvester d))‖) + 1 :=
          add_le_add (norm_sub_le _ _) h3
    _ ≤ (1 + 1) + 1 := by linarith
    _ = 3 := by norm_num

theorem fallbackMat_core {d : ℕ} (hd : 1 ≤ d) {C : Type*} [Fintype C] [DecidableEq C]
    (s : Fin (2 ^ d) → C) {M : ℝ} (hM : 9 ≤ M) :
    Core (asBlocks s (fallbackMat d s)) ((2 ^ d : ℕ) : ℝ) M := by
  rw [fallbackMat, asBlocks_unblocks]
  have hDpos : (0 : ℝ) < ((2 ^ d : ℕ) : ℝ) := by positivity
  have hSyl : (asBlocks s (sylvester d)).IsHermitian :=
    isHermitian_asBlocks s (sylvester_isHermitian d)
  have hHerm : (fallbackBlocks d s).IsHermitian := by
    ext ⟨u, i⟩ ⟨v, j⟩
    simp only [fallbackBlocks, Matrix.conjTranspose_apply, Matrix.add_apply, Matrix.sub_apply,
      pinchBlocks, diagBlocks, Matrix.of_apply]
    by_cases huv : u = v
    · subst huv
      simp only [↓reduceDIte, cast_eq, fallbackDiag, Matrix.diagonal_apply, star_add, star_sub]
      by_cases hij : i = j
      · subst hij; simp
      · have hji : j ≠ i := Ne.symm hij
        simp [hij, hji]
    · have hvu : v ≠ u := Ne.symm huv
      have hS := congrArg (fun M => M ⟨u, i⟩ ⟨v, j⟩) hSyl.eq
      simp only [Matrix.conjTranspose_apply] at hS
      simp [huv, hvu, hS]
  have hdim : ∑ u : C, size (FibreOf s u) = ((2 ^ d : ℕ) : ℝ) := by
    unfold size
    exact_mod_cast card_fibreOf_sum s
  have hnorm : ‖fallbackBlocks d s‖ ^ 2 ≤ M := by
    have hn : ‖fallbackBlocks d s‖ ≤ 3 := by
      simpa [fallbackMat, l2_opNorm_unblocks] using fallbackMat_opNorm_le hd s
    have hsq : ‖fallbackBlocks d s‖ ^ 2 ≤ 3 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hn 2
    linarith
  have hcenter : ∀ v : C, (rows (fallbackBlocks d s) v v).trace = 0 := by
    intro v
    have hrow : rows (fallbackBlocks d s) v v = fallbackDiag d s v := by
      ext i j; simp [fallbackBlocks, rows, pinchBlocks, diagBlocks]
    rw [hrow, fallbackDiag, Matrix.trace_diagonal]
    have hsum : ∑ x : FibreOf s v,
        ((balancedDiagVec (2 ^ d) (Fintype.card (FibreOf s v))
          (Fintype.equivFin (FibreOf s v) x) : ℝ) : ℂ) =
        ∑ k : Fin (Fintype.card (FibreOf s v)),
          ((balancedDiagVec (2 ^ d) (Fintype.card (FibreOf s v)) k : ℝ) : ℂ) :=
      (Fintype.equivFin (FibreOf s v)).sum_comp
        (fun k => ((balancedDiagVec (2 ^ d) (Fintype.card (FibreOf s v)) k : ℝ) : ℂ))
    rw [hsum, ← Complex.ofReal_sum, balancedDiagVec_sum, Complex.ofReal_zero]
  have hmass : ∀ v, FibreOf s v → ∀ u,
      mass (rows (fallbackBlocks d s) v u) =
        (size (FibreOf s v) * size (FibreOf s u) - (if u = v then 1 else 0)) / ((2 ^ d : ℕ) : ℝ) := by
    intro v jv u
    by_cases huv : u = v
    · subst u
      have hrow : rows (fallbackBlocks d s) v v = fallbackDiag d s v := by
        ext i j; simp [fallbackBlocks, rows, pinchBlocks, diagBlocks]
      rw [hrow, fallbackDiag, if_pos rfl]
      have hgram : Joint.gram (Matrix.diagonal fun i : FibreOf s v =>
          ((balancedDiagVec (2 ^ d) (Fintype.card (FibreOf s v))
            (Fintype.equivFin (FibreOf s v) i) : ℝ) : ℂ)) =
          Matrix.diagonal fun i : FibreOf s v =>
            ((balancedDiagVec (2 ^ d) (Fintype.card (FibreOf s v))
              (Fintype.equivFin (FibreOf s v) i) ^ 2 : ℝ) : ℂ) := by
        ext i j
        simp only [Joint.gram, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
        by_cases hij : i = j
        · subst hij
          rw [Finset.sum_eq_single i]
          · simp only [↓reduceIte, Complex.star_def, Complex.conj_ofReal, sq]
            push_cast; rfl
          · intro b _ hb; simp [hb.symm]
          · intro hi; exact (hi (Finset.mem_univ _)).elim
        · rw [Finset.sum_eq_zero]
          · simp [hij]
          · intro b _
            by_cases hib : i = b
            · subst hib; simp [Ne.symm hij]
            · simp [hib]
      rw [mass, hgram, Matrix.trace_diagonal, Complex.re_sum]
      have hre : (∑ i : FibreOf s v,
          (((balancedDiagVec (2 ^ d) (Fintype.card (FibreOf s v))
            (Fintype.equivFin (FibreOf s v) i) ^ 2 : ℝ) : ℂ)).re) =
          ∑ k : Fin (Fintype.card (FibreOf s v)),
            balancedDiagVec (2 ^ d) (Fintype.card (FibreOf s v)) k ^ 2 := by
        simp only [Complex.ofReal_re]
        exact (Fintype.equivFin (FibreOf s v)).sum_comp
          (fun k => balancedDiagVec (2 ^ d) (Fintype.card (FibreOf s v)) k ^ 2)
      rw [hre, balancedDiagVec_sq_sum (by positivity) (Fintype.card_pos_iff.mpr ⟨jv⟩)]
      simp [size, sq]
    · have hvu : v ≠ u := Ne.symm huv
      have hrow : rows (fallbackBlocks d s) v u = rows (asBlocks s (sylvester d)) v u := by
        ext i j; simp [fallbackBlocks, rows, pinchBlocks, diagBlocks, hvu]
      rw [hrow, if_neg huv, sub_zero]
      simp only [mass, Joint.gram, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
        Matrix.conjTranspose_apply, Complex.re_sum]
      have hterm : ∀ i : FibreOf s v, ∀ k : FibreOf s u,
          (rows (asBlocks s (sylvester d)) v u i k *
            star (rows (asBlocks s (sylvester d)) v u i k)).re = ((2 ^ d : ℕ) : ℝ)⁻¹ := by
        intro i k
        change (rows (asBlocks s (sylvester d)) v u i k *
          (starRingEnd ℂ) (rows (asBlocks s (sylvester d)) v u i k)).re = _
        rw [Complex.mul_conj, Complex.ofReal_re]
        simpa [rows, asBlocks] using sylvester_entry_normSq d (rankEquiv s ⟨v, i⟩) (rankEquiv s ⟨u, k⟩)
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      unfold size
      rw [div_eq_mul_inv]
      ring
  exact ⟨hHerm, hdim, hDpos, hnorm, hcenter, hmass⟩

#print axioms walshNat
#print axioms walshNat_symm
#print axioms walshNat_sq
#print axioms walshNat_mul_sum
#print axioms sylvester
#print axioms sylvester_isHermitian
#print axioms sylvester_mem_unitary
#print axioms sylvester_opNorm_le
#print axioms sylvester_entry_normSq
#print axioms balancedDiagVec
#print axioms balancedDiagVec_sum
#print axioms balancedDiagVec_sq_sum
#print axioms balancedDiagVec_abs_le_one
#print axioms fallbackDiag
#print axioms fallbackBlocks
#print axioms fallbackMat
#print axioms fallbackMat_opNorm_le
#print axioms fallbackMat_core
end SixBirdsBH.Replica.Gravitational.WallFactory
