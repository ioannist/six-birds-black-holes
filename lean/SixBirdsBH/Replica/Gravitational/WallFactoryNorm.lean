import SixBirdsBH.Replica.Gravitational.WallFactoryChart

/-! Astra continuity-argument uniform Schur normalizer `‖S_{(1+C)^{-1/2}}‖ ≤ 3/2` from
`‖S_C‖ ≤ 1/8` via `2 H_t = -H_t^2 - t S_C (I + H_t)^2`, rank-1/projective Schur
operator bounds without factor `K`, and global `chartBlocks` operator ceiling. -/
noncomputable section
namespace SixBirdsBH.Replica.Gravitational.WallFactory
open Matrix Filter MeasureTheory MeasureTheory.Measure Set Real
open scoped ENNReal Topology BigOperators ComplexConjugate Matrix.Norms.L2Operator
open SixBirdsBH.Replica.Gravitational.WallInverse
open SixBirdsBH.Replica.Gravitational.Joint
open SixBirdsBH.Replica.Scrambling
set_option maxHeartbeats 650000

/-- Linear equivalence / `ContinuousLinearMap` bundling `schurMul c` in the L2 operator norm. -/
def schurMulCLM {C : Type*} [Fintype C] [DecidableEq C]
    {E : C → Type*} [∀ u, Fintype (E u)] [∀ u, DecidableEq (E u)]
    (c : C → C → ℂ) :
    Matrix (Σ u, E u) (Σ u, E u) ℂ →L[ℝ] Matrix (Σ u, E u) (Σ u, E u) ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := schurMul c
      map_add' := fun A B => by ext p q; simp [schurMul, mul_add]
      map_smul' := fun r A => by ext p q; simp [schurMul]; ring }

@[simp]
theorem schurMulCLM_apply {C : Type*} [Fintype C] [DecidableEq C]
    {E : C → Type*} [∀ u, Fintype (E u)] [∀ u, DecidableEq (E u)]
    (c : C → C → ℂ) (A : Matrix (Σ u, E u) (Σ u, E u) ℂ) :
    schurMulCLM c A = schurMul c A := rfl

theorem schurMulCLM_comp {C : Type*} [Fintype C] [DecidableEq C]
    {E : C → Type*} [∀ u, Fintype (E u)] [∀ u, DecidableEq (E u)]
    (a b : C → C → ℂ) :
    schurMulCLM a (E := E) * schurMulCLM b (E := E) = schurMulCLM (fun u v => a u v * b u v) := by
  ext1 A
  ext p q
  simp [schurMul, mul_assoc]

theorem schurMulCLM_one {C : Type*} [Fintype C] [DecidableEq C]
    {E : C → Type*} [∀ u, Fintype (E u)] [∀ u, DecidableEq (E u)] :
    schurMulCLM (E := E) (fun _ _ : C => (1 : ℂ)) = 1 := by
  ext1 A
  ext p q
  simp [schurMul]

theorem schurMulCLM_add {C : Type*} [Fintype C] [DecidableEq C]
    {E : C → Type*} [∀ u, Fintype (E u)] [∀ u, DecidableEq (E u)]
    (a b : C → C → ℂ) :
    schurMulCLM (E := E) (fun u v => a u v + b u v) = schurMulCLM a + schurMulCLM b := by
  ext1 A
  ext p q
  simp [schurMul, add_mul]

theorem schurMulCLM_smul_real {C : Type*} [Fintype C] [DecidableEq C]
    {E : C → Type*} [∀ u, Fintype (E u)] [∀ u, DecidableEq (E u)]
    (r : ℝ) (a : C → C → ℂ) :
    schurMulCLM (E := E) (fun u v => (r : ℂ) * a u v) = r • schurMulCLM a := by
  ext1 A
  ext p q
  simp [schurMul, mul_assoc]

/-- Rank-1 block Schur multiplier equals diagonal conjugation `D_f A D_g` (`K`-independent). -/
theorem schurMul_rankOne_opNorm_le {C : Type*} [Fintype C] [DecidableEq C]
    {E : C → Type*} [∀ u, Fintype (E u)] [∀ u, DecidableEq (E u)]
    (f g : C → ℂ) {Bf Bg : ℝ} (hBf : 0 ≤ Bf) (hBg : 0 ≤ Bg)
    (hf : ∀ u, ‖f u‖ ≤ Bf) (hg : ∀ v, ‖g v‖ ≤ Bg) :
    ‖schurMulCLM (E := E) (fun u v => f u * g v)‖ ≤ Bf * Bg := by
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hBf hBg) fun A => ?_
  have hmul : schurMul (fun u v => f u * g v) A =
      Matrix.diagonal (fun p : Σ u, E u => f p.1) * A *
        Matrix.diagonal (fun q : Σ u, E u => g q.1) := by
    ext p q
    simp [schurMul, Matrix.diagonal_mul, Matrix.mul_diagonal]
    ring
  have hdf : ‖(Matrix.diagonal fun p : Σ u, E u => f p.1)‖ ≤ Bf := by
    rw [Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg hBf]
    intro p; exact hf p.1
  have hdg : ‖(Matrix.diagonal fun q : Σ u, E u => g q.1)‖ ≤ Bg := by
    rw [Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg hBg]
    intro q; exact hg q.1
  rw [schurMulCLM_apply, hmul]
  calc ‖Matrix.diagonal (fun p : Σ u, E u => f p.1) * A *
          Matrix.diagonal (fun q : Σ u, E u => g q.1)‖
      ≤ ‖Matrix.diagonal (fun p : Σ u, E u => f p.1) * A‖ *
          ‖Matrix.diagonal (fun q : Σ u, E u => g q.1)‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ (‖Matrix.diagonal (fun p : Σ u, E u => f p.1)‖ * ‖A‖) *
          ‖Matrix.diagonal (fun q : Σ u, E u => g q.1)‖ :=
        mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
    _ ≤ (Bf * ‖A‖) * Bg := by
        refine mul_le_mul ?_ hdg (norm_nonneg _) (mul_nonneg hBf (norm_nonneg _))
        exact mul_le_mul_of_nonneg_right hdf (norm_nonneg _)
    _ = Bf * Bg * ‖A‖ := by ring

/-- Projective tensor norm bound on block Schur multipliers (no growing `K` factor). -/
theorem schurMul_proj_opNorm_le {C : Type*} [Fintype C] [DecidableEq C]
    {E : C → Type*} [∀ u, Fintype (E u)] [∀ u, DecidableEq (E u)]
    {R : Type*} [Fintype R] (f g : R → C → ℂ) (Bf Bg : R → ℝ)
    (hBf : ∀ r, 0 ≤ Bf r) (hBg : ∀ r, 0 ≤ Bg r)
    (hf : ∀ r u, ‖f r u‖ ≤ Bf r) (hg : ∀ r v, ‖g r v‖ ≤ Bg r) :
    ‖schurMulCLM (E := E) (fun u v => ∑ r : R, f r u * g r v)‖ ≤ ∑ r : R, Bf r * Bg r := by
  refine ContinuousLinearMap.opNorm_le_bound _
    (Finset.sum_nonneg fun r _ => mul_nonneg (hBf r) (hBg r)) fun A => ?_
  have hsum : schurMul (fun u v => ∑ r : R, f r u * g r v) A =
      ∑ r : R, schurMul (fun u v => f r u * g r v) A := by
    ext p q
    simp [schurMul, Finset.sum_mul, Matrix.sum_apply]
  rw [schurMulCLM_apply, hsum, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ => ?_)
  have hr := (schurMulCLM (E := E) (fun u v => f r u * g r v)).le_opNorm A
  have hb := schurMul_rankOne_opNorm_le (E := E) (f r) (g r) (hBf r) (hBg r) (hf r) (hg r)
  exact hr.trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _))

/-- Continuity-argument uniform Schur normalizer (Astra §4D):
`0 ≤ c` and `‖S_c‖ ≤ 1/8` imply `‖S_{(1+c)^{-1/2}}‖ ≤ 3/2`, uniformly in dimension & occupancy. -/
theorem schurMul_uniform_normalizer {C : Type*} [Fintype C] [DecidableEq C]
    {E : C → Type*} [∀ u, Fintype (E u)] [∀ u, DecidableEq (E u)]
    (c : C → C → ℝ) (hc0 : ∀ u v, 0 ≤ c u v)
    (hcNorm : ‖schurMulCLM (E := E) (fun u v => (c u v : ℂ))‖ ≤ 1 / 8) :
    ‖schurMulCLM (E := E) (fun u v => (((Real.sqrt (1 + c u v))⁻¹ : ℝ) : ℂ))‖ ≤ 3 / 2 := by
  let N : (C → C → ℂ) → ℝ := fun f => ‖schurMulCLM (E := E) f‖
  have hN_nn (f : C → C → ℂ) : 0 ≤ N f := ContinuousLinearMap.opNorm_nonneg _
  have hN_apply (f : C → C → ℂ) (A : Matrix (Σ u, E u) (Σ u, E u) ℂ) :
      ‖schurMul f A‖ ≤ N f * ‖A‖ :=
    (schurMulCLM (E := E) f).le_opNorm A
  have hN_le {f : C → C → ℂ} {b : ℝ} (hb : 0 ≤ b)
      (h : ∀ A : Matrix (Σ u, E u) (Σ u, E u) ℂ, ‖schurMul f A‖ ≤ b * ‖A‖) : N f ≤ b :=
    ContinuousLinearMap.opNorm_le_bound _ hb h
  have hN_one : N (fun _ _ => 1) ≤ 1 := hN_le zero_le_one fun A => by
    have : schurMul (fun _ _ => (1 : ℂ)) A = A := by ext p q; simp [schurMul]
    rw [this, one_mul]
  have hN_zero : N (fun _ _ => 0) = 0 :=
    le_antisymm (hN_le le_rfl fun A => by
      have : schurMul (fun _ _ => (0 : ℂ)) A = 0 := by ext p q; simp [schurMul]
      simp [this]) (hN_nn _)
  have hN_add (f g : C → C → ℂ) : N (fun u v => f u v + g u v) ≤ N f + N g :=
    hN_le (add_nonneg (hN_nn f) (hN_nn g)) fun A => by
      have hadd : schurMul (fun u v => f u v + g u v) A = schurMul f A + schurMul g A := by
        ext p q; simp [schurMul, add_mul]
      rw [hadd, add_mul]
      exact (norm_add_le _ _).trans (add_le_add (hN_apply f A) (hN_apply g A))
  have hN_sub (f g : C → C → ℂ) : N (fun u v => f u v - g u v) ≤ N f + N g :=
    hN_le (add_nonneg (hN_nn f) (hN_nn g)) fun A => by
      have hsub : schurMul (fun u v => f u v - g u v) A = schurMul f A - schurMul g A := by
        ext p q; simp [schurMul, sub_mul]
      rw [hsub, add_mul]
      exact (norm_sub_le _ _).trans (add_le_add (hN_apply f A) (hN_apply g A))
  have hN_neg (f : C → C → ℂ) : N (fun u v => -f u v) ≤ N f :=
    hN_le (hN_nn f) fun A => by
      have hn : schurMul (fun u v => -f u v) A = -(schurMul f A) := by
        ext p q; simp [schurMul]
      rw [hn, norm_neg]
      exact hN_apply f A
  have hN_smul_nonneg {r : ℝ} (hr : 0 ≤ r) (f : C → C → ℂ) :
      N (fun u v => (r : ℂ) * f u v) = r * N f := by
    refine le_antisymm ?_ ?_
    · refine hN_le (mul_nonneg hr (hN_nn f)) fun A => ?_
      have hs : schurMul (fun u v => (r : ℂ) * f u v) A = r • schurMul f A := by
        ext p q; simp [schurMul, mul_assoc]
      rw [hs, norm_smul, Real.norm_of_nonneg hr, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hN_apply f A) hr
    · by_cases hr0 : r = 0
      · subst hr0; simp [hN_nn]
      · have hrpos : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
        have hback : ∀ u v, f u v = ((r⁻¹ : ℝ) : ℂ) * ((r : ℂ) * f u v) := fun u v => by
          rw [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hr0, Complex.ofReal_one, one_mul]
        have hinv : N f ≤ r⁻¹ * N (fun u v => (r : ℂ) * f u v) := by
          refine hN_le (mul_nonneg (inv_nonneg.mpr hr) (hN_nn _)) fun A => ?_
          have hs : schurMul f A = r⁻¹ • schurMul (fun u v => (r : ℂ) * f u v) A := by
            ext p q; simp only [schurMul, Matrix.of_apply, Matrix.smul_apply]
            have := congrArg (· * A p q) (hback p.1 q.1)
            simpa [mul_assoc] using this
          rw [hs, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr), mul_assoc]
          exact mul_le_mul_of_nonneg_left (hN_apply _ A) (inv_nonneg.mpr hr)
        calc r * N f ≤ r * (r⁻¹ * N (fun u v => (r : ℂ) * f u v)) :=
              mul_le_mul_of_nonneg_left hinv hr
          _ = N (fun u v => (r : ℂ) * f u v) := by
              rw [← mul_assoc, mul_inv_cancel₀ hr0, one_mul]
  have hN_mul (f g : C → C → ℂ) : N (fun u v => f u v * g u v) ≤ N f * N g :=
    hN_le (mul_nonneg (hN_nn f) (hN_nn g)) fun A => by
      have hm : schurMul (fun u v => f u v * g u v) A = schurMul f (schurMul g A) := by
        ext p q; simp [schurMul, mul_assoc]
      rw [hm, mul_assoc]
      exact (hN_apply f _).trans (mul_le_mul_of_nonneg_left (hN_apply g A) (hN_nn f))
  let w : ℝ → C → C → ℝ := fun t u v => (Real.sqrt (1 + t * c u v))⁻¹ - 1
  let W : ℝ → C → C → ℂ := fun t u v => (w t u v : ℂ)
  have hw_cont (u₀ v₀ : C) : ContinuousOn (fun t : ℝ => w t u₀ v₀) (Set.Icc 0 1) := by
    refine ContinuousOn.sub ?_ continuousOn_const
    refine ContinuousOn.inv₀ (ContinuousOn.sqrt ?_) ?_
    · exact continuousOn_const.add (continuousOn_id.mul continuousOn_const)
    · intro t ht
      have hpos : 0 < 1 + t * c u₀ v₀ := by nlinarith [ht.1, hc0 u₀ v₀]
      exact (Real.sqrt_pos.mpr hpos).ne'
  have hN_diff (s t : ℝ) :
      |N (W s) - N (W t)| ≤ (Fintype.card C : ℝ) * ∑ u : C, ∑ v : C, |w s u v - w t u v| := by
    let B : ℝ := ∑ u : C, ∑ v : C, |w s u v - w t u v|
    have hB0 : 0 ≤ B := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hbound (u v : C) : ‖W s u v - W t u v‖ ≤ B := by
      rw [show W s u v - W t u v = ((w s u v - w t u v : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs]
      have hinner : |w s u v - w t u v| ≤ ∑ v' : C, |w s u v' - w t u v'| :=
        Finset.single_le_sum (f := fun v' : C => |w s u v' - w t u v'|)
          (fun _ _ => abs_nonneg _) (Finset.mem_univ v)
      have houter : ∑ v' : C, |w s u v' - w t u v'| ≤ B :=
        Finset.single_le_sum (f := fun u' : C => ∑ v' : C, |w s u' v' - w t u' v'|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ u)
      exact hinner.trans houter
    have hNd : N (fun u v => W s u v - W t u v) ≤ (Fintype.card C : ℝ) * B :=
      hN_le (mul_nonneg (Nat.cast_nonneg _) hB0) fun A =>
        schurMul_opNorm_le _ hB0 hbound A
    have h1 : N (W s) ≤ N (W t) + N (fun u v => W s u v - W t u v) := by
      have hadd := hN_add (W t) (fun u v => W s u v - W t u v)
      simpa [add_sub_cancel] using hadd
    have h2 : N (W t) ≤ N (W s) + N (fun u v => W s u v - W t u v) := by
      have hsub := hN_sub (W s) (fun u v => W s u v - W t u v)
      simpa [sub_sub_cancel] using hsub
    exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  have hN_cont : ContinuousOn (fun t : ℝ => N (W t)) (Set.Icc 0 1) := by
    rw [Metric.continuousOn_iff]
    intro t ht ε hε
    let g : ℝ → ℝ := fun s => (Fintype.card C : ℝ) * ∑ u : C, ∑ v : C, |w s u v - w t u v|
    have hg_cont : ContinuousOn g (Set.Icc 0 1) :=
      continuousOn_const.mul (continuousOn_finset_sum _ fun u _ =>
        continuousOn_finset_sum _ fun v _ => ((hw_cont u v).sub continuousOn_const).abs)
    have hgt : g t = 0 := by simp [g]
    obtain ⟨δ, hδ0, hδ⟩ := Metric.continuousOn_iff.mp hg_cont t ht ε hε
    refine ⟨δ, hδ0, fun s hs hst => ?_⟩
    have hgs := hδ s hs hst
    rw [Real.dist_eq, hgt, sub_zero] at hgs
    rw [Real.dist_eq]
    exact (hN_diff s t).trans_lt ((le_abs_self _).trans_lt hgs)
  have hno_half : ∀ t ∈ Set.Icc (0 : ℝ) 1, N (W t) ≠ 1 / 2 := by
    intro t ht hhalf
    have hId : (fun u v => (2 : ℂ) * W t u v) =
        fun u v => -(W t u v * W t u v) -
          (t : ℂ) * ((c u v : ℂ) * ((1 + W t u v) * (1 + W t u v))) := by
      funext u v
      have hpos : 0 < 1 + t * c u v := by nlinarith [ht.1, hc0 u v]
      have hsq : (1 + w t u v) ^ 2 * (1 + t * c u v) = 1 := by
        simp only [w, add_sub_cancel, inv_pow, Real.sq_sqrt hpos.le]
        field_simp [hpos.ne']
      have hscalar : 2 * w t u v =
          -(w t u v * w t u v) - t * (c u v * ((1 + w t u v) * (1 + w t u v))) := by
        linarith
      have hc := congrArg (Complex.ofReal : ℝ → ℂ) hscalar
      simpa [W] using hc
    have h2 : N (fun u v => (2 : ℂ) * W t u v) = 2 * N (W t) :=
      hN_smul_nonneg (by norm_num) (W t)
    have h1 : N (fun u v => -(W t u v * W t u v)) ≤ N (W t) ^ 2 := by
      rw [sq]
      exact (hN_neg _).trans (hN_mul (W t) (W t))
    have h1W : N (fun u v => 1 + W t u v) ≤ 1 + N (W t) :=
      (hN_add _ _).trans (add_le_add hN_one le_rfl)
    have hprod : N (fun u v => (1 + W t u v) * (1 + W t u v)) ≤ (1 + N (W t)) ^ 2 := by
      rw [sq]
      exact (hN_mul _ _).trans (mul_le_mul h1W h1W (hN_nn _) (by positivity))
    have h2m : N (fun u v => (t : ℂ) * ((c u v : ℂ) * ((1 + W t u v) * (1 + W t u v)))) ≤
        (1 / 8 : ℝ) * (1 + N (W t)) ^ 2 := by
      rw [hN_smul_nonneg ht.1]
      calc t * N (fun u v => (c u v : ℂ) * ((1 + W t u v) * (1 + W t u v)))
          ≤ 1 * N (fun u v => (c u v : ℂ) * ((1 + W t u v) * (1 + W t u v))) :=
            mul_le_mul_of_nonneg_right ht.2 (hN_nn _)
        _ = N (fun u v => (c u v : ℂ) * ((1 + W t u v) * (1 + W t u v))) := one_mul _
        _ ≤ N (fun u v => (c u v : ℂ)) * N (fun u v => (1 + W t u v) * (1 + W t u v)) :=
            hN_mul _ _
        _ ≤ (1 / 8 : ℝ) * (1 + N (W t)) ^ 2 :=
            mul_le_mul hcNorm hprod (hN_nn _) (by norm_num)
    have hlt : 2 * N (W t) ≤ N (W t) ^ 2 + (1 / 8 : ℝ) * (1 + N (W t)) ^ 2 := by
      rw [← h2, hId]
      exact (hN_sub _ _).trans (add_le_add h1 h2m)
    rw [hhalf] at hlt
    norm_num at hlt
  have hH0 : N (W 0) = 0 := by
    have h0eq : W 0 = fun _ _ => 0 := by funext u v; simp [W, w]
    rw [h0eq, hN_zero]
  have hH1_lt : N (W 1) < 1 / 2 := by
    by_contra hge
    have hle : 1 / 2 ≤ N (W 1) := not_lt.mp hge
    have hmem : (1 / 2 : ℝ) ∈ Set.Icc (N (W 0)) (N (W 1)) := ⟨by linarith, hle⟩
    obtain ⟨t, ht, htv⟩ := intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1) hN_cont hmem
    exact hno_half t ht htv
  have hS1 : (fun u v => (((Real.sqrt (1 + c u v))⁻¹ : ℝ) : ℂ)) =
      fun u v => 1 + W 1 u v := by
    funext u v
    simp [W, w]
  change N (fun u v => (((Real.sqrt (1 + c u v))⁻¹ : ℝ) : ℂ)) ≤ 3 / 2
  rw [hS1]
  exact (hN_add _ _).trans (by linarith [hN_one, hH1_lt])

private theorem projTang_eq_off_sub_schur {C : Type*} [Fintype C] [DecidableEq C]
    (E : C → Type*) [∀ u, Fintype (E u)] [∀ u, DecidableEq (E u)] {D : ℝ} (hD : 0 < D)
    (Q Z : Matrix (Σ u, E u) (Σ u, E u) ℂ) :
    projTang E D Q Z = (Z - pinchBlocks Z) - schurMul (projCoeff E D Q Z) Q := by
  ext p q
  by_cases hpq : p.1 = q.1
  · simp [projTang, pinchBlocks, schurMul, projCoeff, hpq]
  · have hpos : 0 < prescribedMass E D p.1 q.1 := by
      unfold prescribedMass
      rw [if_neg (Ne.symm hpq), sub_zero]
      have h1 : 0 < size (E p.1) := by unfold size; exact Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨p.2⟩)
      have h2 : 0 < size (E q.1) := by unfold size; exact Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨q.2⟩)
      exact div_pos (mul_pos h1 h2) hD
    simp [projTang, pinchBlocks, schurMul, hpq, hpos]

/-- Global operator ceiling for `chartBlocks` on ANY `Core Q D (M0^2)` and Hermitian `Z`
passing the projective `‖S_C‖ ≤ 1/8` and `‖S_a‖ ≤ A_bound`, `‖Z‖ ≤ Z_bound` admissions. -/
theorem chartBlocks_opNorm_le {C : Type*} [Fintype C] [DecidableEq C]
    (E : C → Type*) [∀ u, Fintype (E u)] [∀ u, DecidableEq (E u)] {D M₀ A_b Z_b : ℝ}
    (hM₀ : 0 ≤ M₀) (hA : 0 ≤ A_b) (hZ_nn : 0 ≤ Z_b)
    {Q Z : Matrix (Σ u, E u) (Σ u, E u) ℂ} (hQ : Core Q D (M₀ ^ 2))
    (hQnorm : ‖Q‖ ≤ M₀) (hZnorm : ‖Z‖ ≤ Z_b)
    (hAnorm : ‖schurMulCLM (E := E) (projCoeff E D Q Z)‖ ≤ A_b)
    (hCnorm : ‖schurMulCLM (E := E) (fun u v => (projCurve E D Q Z u v : ℂ))‖ ≤ 1 / 8) :
    ‖chartBlocks E D Q Z‖ ≤ (3 / 2 : ℝ) * ((1 + A_b) * M₀ + 2 * Z_b) := by
  let _ := hM₀
  let _ := hZ_nn
  have hS := schurMul_uniform_normalizer (E := E) (projCurve E D Q Z)
    (projCurve_nonneg E D Q Z) hCnorm
  have hV_norm : ‖projTang E D Q Z‖ ≤ 2 * Z_b + A_b * M₀ := by
    rw [projTang_eq_off_sub_schur E hQ.positive Q Z]
    have h1 : ‖Z - pinchBlocks Z‖ ≤ 2 * Z_b := by
      calc ‖Z - pinchBlocks Z‖ ≤ ‖Z‖ + ‖pinchBlocks Z‖ := norm_sub_le _ _
        _ ≤ Z_b + Z_b := add_le_add hZnorm ((pinchBlocks_opNorm_le Z).trans hZnorm)
        _ = 2 * Z_b := by ring
    have h2 : ‖schurMul (projCoeff E D Q Z) Q‖ ≤ A_b * M₀ := by
      rw [← schurMulCLM_apply]
      have hl := (schurMulCLM (E := E) (projCoeff E D Q Z)).le_opNorm Q
      exact hl.trans (mul_le_mul hAnorm hQnorm (norm_nonneg _) hA)
    exact (norm_sub_le _ _).trans (add_le_add h1 h2)
  have hsum_norm : ‖Q + projTang E D Q Z‖ ≤ (1 + A_b) * M₀ + 2 * Z_b := by
    calc ‖Q + projTang E D Q Z‖ ≤ ‖Q‖ + ‖projTang E D Q Z‖ := norm_add_le _ _
      _ ≤ M₀ + (2 * Z_b + A_b * M₀) := add_le_add hQnorm hV_norm
      _ = (1 + A_b) * M₀ + 2 * Z_b := by ring
  have happly : chartBlocks E D Q Z =
      schurMulCLM (E := E) (fun u v => (((Real.sqrt (1 + projCurve E D Q Z u v))⁻¹ : ℝ) : ℂ))
        (Q + projTang E D Q Z) := rfl
  rw [happly]
  have hop := (schurMulCLM (E := E)
    (fun u v => (((Real.sqrt (1 + projCurve E D Q Z u v))⁻¹ : ℝ) : ℂ))).le_opNorm (Q + projTang E D Q Z)
  exact hop.trans (mul_le_mul hS hsum_norm (norm_nonneg _) (by norm_num))

#print axioms schurMulCLM
#print axioms schurMulCLM_comp
#print axioms schurMulCLM_one
#print axioms schurMulCLM_add
#print axioms schurMulCLM_smul_real
#print axioms schurMul_rankOne_opNorm_le
#print axioms schurMul_proj_opNorm_le
#print axioms schurMul_uniform_normalizer
#print axioms chartBlocks_opNorm_le
end SixBirdsBH.Replica.Gravitational.WallFactory
