import SixBirdsBH.Replica.Gravitational.WallGramSolve
import Mathlib.Analysis.PSeries

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.WallInverse
open Filter MeasureTheory MeasureTheory.Measure Set Real
open scoped ENNReal Topology Interval
set_option maxHeartbeats 650000

open BohrThermalEmissionContinuumReturn BohrBeyEquilibrium

def covWeight (lam b₀ : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then 0
  else if b₀ ≤ lam * (k : ℝ) then bohrEmptyScalarPartition (lam * (k : ℝ)) else 0

def covDiagCoeff (H : ℝ → ℝ → ℝ) (k : ℕ) : ℝ :=
  π⁻¹ * ∫ θ in (0 : ℝ)..π, (π⁻¹ * ∫ φ in (0 : ℝ)..π,
    H θ φ * cos ((k : ℝ) * θ) * cos ((k : ℝ) * φ))

def covTerm (lam b₀ : ℝ) (H : ℝ → ℝ → ℝ) (k : ℕ) : ℝ :=
  (k : ℝ) * covWeight lam b₀ k * covDiagCoeff H k

def covFunctional (lam b₀ : ℝ) (H : ℝ → ℝ → ℝ) : ℝ :=
  ∑' k : ℕ, covTerm lam b₀ H k

def covAngle (lam : ℝ) (F : ℝ → ℝ → ℝ) (θ φ : ℝ) : ℝ :=
  F (bohrRawRadius lam * cos θ) (bohrRawRadius lam * cos φ)

def kernelMul (lam : ℝ) (F : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  bohrMehlerKernel lam x y * F x y

theorem covWeight_bounds {lam b₀ : ℝ} (hb₀ : 0 < b₀) (k : ℕ) :
    0 ≤ covWeight lam b₀ k ∧ covWeight lam b₀ k ≤ cylinderBound b₀ := by
  unfold covWeight
  split
  · refine ⟨le_rfl, ?_⟩
    unfold cylinderBound
    exact (exp_pos _).le
  split
  · rename_i hne hle
    obtain ⟨_, _, hexp, _⟩ := cylinder_log hb₀ hle
    refine ⟨?_, cylinder_bound hb₀ hle⟩
    rw [← hexp]
    exact (exp_pos _).le
  · refine ⟨le_rfl, ?_⟩
    unfold cylinderBound
    exact (exp_pos _).le

theorem basis2D_inner (p q : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q) :
    π⁻¹ * ∫ θ in (0 : ℝ)..π, (π⁻¹ * ∫ φ in (0 : ℝ)..π,
      (2 * cos ((p : ℝ) * θ) * cos ((p : ℝ) * φ)) *
      (2 * cos ((q : ℝ) * θ) * cos ((q : ℝ) * φ))) =
      if p = q then 1 else 0 := by
  have hp0 : p ≠ 0 := by omega
  have hinner (θ : ℝ) :
      π⁻¹ * ∫ φ in (0 : ℝ)..π,
        (2 * cos ((p : ℝ) * θ) * cos ((p : ℝ) * φ)) *
        (2 * cos ((q : ℝ) * θ) * cos ((q : ℝ) * φ)) =
      (4 * cos ((p : ℝ) * θ) * cos ((q : ℝ) * θ)) *
        (π⁻¹ * ∫ φ in (0 : ℝ)..π, cos ((p : ℝ) * φ) * cos ((q : ℝ) * φ)) := by
    have hrew (φ : ℝ) :
        (2 * cos ((p : ℝ) * θ) * cos ((p : ℝ) * φ)) *
        (2 * cos ((q : ℝ) * θ) * cos ((q : ℝ) * φ)) =
        (4 * cos ((p : ℝ) * θ) * cos ((q : ℝ) * θ)) * (cos ((p : ℝ) * φ) * cos ((q : ℝ) * φ)) := by
      ring
    simp_rw [hrew, intervalIntegral.integral_const_mul]
    ring
  simp_rw [hinner, cos_orthog p q]
  have hpull :
      π⁻¹ * ∫ θ in (0 : ℝ)..π,
        (4 * cos ((p : ℝ) * θ) * cos ((q : ℝ) * θ)) *
          (if p = q then (if p = 0 then (1 : ℝ) else 1 / 2) else 0) =
      4 * (if p = q then (if p = 0 then (1 : ℝ) else 1 / 2) else 0) *
        (π⁻¹ * ∫ θ in (0 : ℝ)..π, cos ((p : ℝ) * θ) * cos ((q : ℝ) * θ)) := by
    have hrew (θ : ℝ) :
        (4 * cos ((p : ℝ) * θ) * cos ((q : ℝ) * θ)) *
          (if p = q then (if p = 0 then (1 : ℝ) else 1 / 2) else 0) =
        (4 * (if p = q then (if p = 0 then (1 : ℝ) else 1 / 2) else 0)) *
          (cos ((p : ℝ) * θ) * cos ((q : ℝ) * θ)) := by ring
    simp_rw [hrew, intervalIntegral.integral_const_mul]
    ring
  rw [hpull, cos_orthog p q]
  by_cases hpq : p = q
  · subst hpq
    simp [hp0]
    norm_num
  · simp [hpq]

theorem finite_bessel_2d (G : ℝ → ℝ → ℝ) (hG : Continuous (Function.uncurry G))
    {M : ℝ} (hM : ∀ θ φ, θ ∈ Icc (0 : ℝ) π → φ ∈ Icc (0 : ℝ) π → |G θ φ| ≤ M)
    (s : Finset ℕ) (hs : ∀ k ∈ s, 1 ≤ k) :
    ∑ k ∈ s, (2 * covDiagCoeff G k) ^ 2 ≤ M ^ 2 := by
  let c (k : ℕ) := 2 * covDiagCoeff G k
  let b2 (k : ℕ) (θ φ : ℝ) := 2 * cos ((k : ℝ) * θ) * cos ((k : ℝ) * φ)
  let R (θ φ : ℝ) := G θ φ - ∑ k ∈ s, c k * b2 k θ φ
  have hR_cont : Continuous (Function.uncurry R) := by
    have heq : Function.uncurry R = fun p : ℝ × ℝ =>
        Function.uncurry G p - ∑ k ∈ s, c k * (2 * cos ((k : ℝ) * p.1) * cos ((k : ℝ) * p.2)) := by
      ext ⟨θ, φ⟩; rfl
    rw [heq]
    refine hG.sub (continuous_finset_sum s fun k _ => continuous_const.mul ?_)
    exact (continuous_const.mul (continuous_cos.comp (continuous_const.mul continuous_fst))).mul
      (continuous_cos.comp (continuous_const.mul continuous_snd))
  have hb_cont (k : ℕ) : Continuous (fun p : ℝ × ℝ => b2 k p.1 p.2) := by
    unfold b2
    exact (continuous_const.mul (continuous_cos.comp (continuous_const.mul continuous_fst))).mul
      (continuous_cos.comp (continuous_const.mul continuous_snd))
  have hR_sq_nn : 0 ≤ π⁻¹ * ∫ θ in (0 : ℝ)..π, (π⁻¹ * ∫ φ in (0 : ℝ)..π, R θ φ ^ 2) := by
    refine mul_nonneg (inv_nonneg.mpr pi_pos.le) ?_
    exact intervalIntegral.integral_nonneg pi_pos.le fun θ _ =>
      mul_nonneg (inv_nonneg.mpr pi_pos.le) (intervalIntegral.integral_nonneg pi_pos.le fun φ _ => sq_nonneg _)
  -- Helper for 2D integral linearity
  have int2_add (A B : ℝ → ℝ → ℝ)
      (hA : Continuous (Function.uncurry A)) (hB : Continuous (Function.uncurry B)) :
      (π⁻¹ * ∫ θ in (0 : ℝ)..π, (π⁻¹ * ∫ φ in (0 : ℝ)..π, A θ φ + B θ φ)) =
      (π⁻¹ * ∫ θ in (0 : ℝ)..π, (π⁻¹ * ∫ φ in (0 : ℝ)..π, A θ φ)) +
      (π⁻¹ * ∫ θ in (0 : ℝ)..π, (π⁻¹ * ∫ φ in (0 : ℝ)..π, B θ φ)) := by
    have hin (θ : ℝ) :
        π⁻¹ * ∫ φ in (0 : ℝ)..π, A θ φ + B θ φ =
        (π⁻¹ * ∫ φ in (0 : ℝ)..π, A θ φ) + (π⁻¹ * ∫ φ in (0 : ℝ)..π, B θ φ) := by
      rw [intervalIntegral.integral_add
        (Continuous.intervalIntegrable (show Continuous (fun φ => A θ φ) from
          hA.comp (continuous_const.prodMk continuous_id)) _ _)
        (Continuous.intervalIntegrable (show Continuous (fun φ => B θ φ) from
          hB.comp (continuous_const.prodMk continuous_id)) _ _)]
      ring
    simp_rw [hin]
    have hca : Continuous (fun θ => π⁻¹ * ∫ φ in (0 : ℝ)..π, A θ φ) :=
      continuous_const.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hA _ _)
    have hcb : Continuous (fun θ => π⁻¹ * ∫ φ in (0 : ℝ)..π, B θ φ) :=
      continuous_const.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hB _ _)
    rw [intervalIntegral.integral_add (hca.intervalIntegrable _ _) (hcb.intervalIntegrable _ _)]
    ring
  have int2_sub (A B : ℝ → ℝ → ℝ)
      (hA : Continuous (Function.uncurry A)) (hB : Continuous (Function.uncurry B)) :
      (π⁻¹ * ∫ θ in (0 : ℝ)..π, (π⁻¹ * ∫ φ in (0 : ℝ)..π, A θ φ - B θ φ)) =
      (π⁻¹ * ∫ θ in (0 : ℝ)..π, (π⁻¹ * ∫ φ in (0 : ℝ)..π, A θ φ)) -
      (π⁻¹ * ∫ θ in (0 : ℝ)..π, (π⁻¹ * ∫ φ in (0 : ℝ)..π, B θ φ)) := by
    have hin (θ : ℝ) :
        π⁻¹ * ∫ φ in (0 : ℝ)..π, A θ φ - B θ φ =
        (π⁻¹ * ∫ φ in (0 : ℝ)..π, A θ φ) - (π⁻¹ * ∫ φ in (0 : ℝ)..π, B θ φ) := by
      rw [intervalIntegral.integral_sub
        (Continuous.intervalIntegrable (show Continuous (fun φ => A θ φ) from
          hA.comp (continuous_const.prodMk continuous_id)) _ _)
        (Continuous.intervalIntegrable (show Continuous (fun φ => B θ φ) from
          hB.comp (continuous_const.prodMk continuous_id)) _ _)]
      ring
    simp_rw [hin]
    have hca : Continuous (fun θ => π⁻¹ * ∫ φ in (0 : ℝ)..π, A θ φ) :=
      continuous_const.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hA _ _)
    have hcb : Continuous (fun θ => π⁻¹ * ∫ φ in (0 : ℝ)..π, B θ φ) :=
      continuous_const.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hB _ _)
    rw [intervalIntegral.integral_sub (hca.intervalIntegrable _ _) (hcb.intervalIntegrable _ _)]
    ring
  have int2_sum (t : Finset ℕ) (F : ℕ → ℝ → ℝ → ℝ)
      (hF : ∀ i ∈ t, Continuous (Function.uncurry (F i))) :
      (π⁻¹ * ∫ θ in (0 : ℝ)..π, (π⁻¹ * ∫ φ in (0 : ℝ)..π, ∑ i ∈ t, F i θ φ)) =
      ∑ i ∈ t, (π⁻¹ * ∫ θ in (0 : ℝ)..π, (π⁻¹ * ∫ φ in (0 : ℝ)..π, F i θ φ)) := by
    classical
    induction t using Finset.induction with
    | empty => simp
    | @insert i t hi ih =>
      rw [Finset.sum_insert hi]
      have hsum_cont : Continuous (Function.uncurry (fun θ φ => ∑ x ∈ t, F x θ φ)) := by
        have heq : Function.uncurry (fun θ φ => ∑ x ∈ t, F x θ φ) =
            fun p : ℝ × ℝ => ∑ x ∈ t, Function.uncurry (F x) p := by
          ext ⟨θ, φ⟩; rfl
        rw [heq]
        exact continuous_finset_sum t fun x hx => hF x (Finset.mem_insert_of_mem hx)
      have hsimp : (fun θ φ => ∑ x ∈ insert i t, F x θ φ) =
          (fun θ φ => F i θ φ + ∑ x ∈ t, F x θ φ) := by
        funext θ φ; exact Finset.sum_insert hi
      have hsub_add :
          (π⁻¹ * ∫ θ in (0 : ℝ)..π, (π⁻¹ * ∫ φ in (0 : ℝ)..π, ∑ x ∈ insert i t, F x θ φ)) =
          (π⁻¹ * ∫ θ in (0 : ℝ)..π, (π⁻¹ * ∫ φ in (0 : ℝ)..π, F i θ φ + ∑ x ∈ t, F x θ φ)) := by
        simp_rw [Finset.sum_insert hi]
      rw [hsub_add, int2_add (F i) _ (hF i (Finset.mem_insert_self i t)) hsum_cont,
        ih (fun x hx => hF x (Finset.mem_insert_of_mem hx))]
  have hS_cont : Continuous (fun p : ℝ × ℝ => ∑ k ∈ s, c k * b2 k p.1 p.2) :=
    continuous_finset_sum s fun k _ => continuous_const.mul (hb_cont k)
  have hcross :
      π⁻¹ * ∫ θ in (0 : ℝ)..π, (π⁻¹ * ∫ φ in (0 : ℝ)..π,
        2 * G θ φ * (∑ k ∈ s, c k * b2 k θ φ)) =
      2 * ∑ k ∈ s, c k ^ 2 := by
    have hrew (θ φ : ℝ) :
        2 * G θ φ * (∑ k ∈ s, c k * b2 k θ φ) =
        ∑ k ∈ s, (2 * c k) * (G θ φ * b2 k θ φ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    simp_rw [hrew]
    have hcross_cont (k : ℕ) : Continuous (Function.uncurry (fun θ φ => (2 * c k) * (G θ φ * b2 k θ φ))) := by
      have heq : Function.uncurry (fun θ φ => (2 * c k) * (G θ φ * b2 k θ φ)) =
          fun p : ℝ × ℝ => (2 * c k) * (Function.uncurry G p * b2 k p.1 p.2) := by
        ext ⟨θ, φ⟩; rfl
      rw [heq]
      exact continuous_const.mul (hG.mul (hb_cont k))
    rw [int2_sum s (fun k θ φ => (2 * c k) * (G θ φ * b2 k θ φ)) (fun k _ => hcross_cont k)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hp : (π⁻¹ * ∫ θ in (0 : ℝ)..π, (π⁻¹ * ∫ φ in (0 : ℝ)..π,
        (2 * c k) * (G θ φ * b2 k θ φ))) =
        (2 * c k) * (π⁻¹ * ∫ θ in (0 : ℝ)..π, (π⁻¹ * ∫ φ in (0 : ℝ)..π, G θ φ * b2 k θ φ)) := by
      have h1 (θ : ℝ) : π⁻¹ * ∫ φ in (0 : ℝ)..π, (2 * c k) * (G θ φ * b2 k θ φ) =
          (2 * c k) * (π⁻¹ * ∫ φ in (0 : ℝ)..π, G θ φ * b2 k θ φ) := by
        rw [intervalIntegral.integral_const_mul]; ring
      simp_rw [h1, intervalIntegral.integral_const_mul]; ring
    have hc_eq : (π⁻¹ * ∫ θ in (0 : ℝ)..π, (π⁻¹ * ∫ φ in (0 : ℝ)..π, G θ φ * b2 k θ φ)) = c k := by
      have h2 (θ φ : ℝ) : G θ φ * b2 k θ φ = 2 * (G θ φ * cos ((k : ℝ) * θ) * cos ((k : ℝ) * φ)) := by
        unfold b2; ring
      simp_rw [h2, intervalIntegral.integral_const_mul]
      unfold c covDiagCoeff
      simp_rw [intervalIntegral.integral_const_mul]
      ring
    rw [hp, hc_eq]; ring
  have hnorm :
      π⁻¹ * ∫ θ in (0 : ℝ)..π, (π⁻¹ * ∫ φ in (0 : ℝ)..π, (∑ k ∈ s, c k * b2 k θ φ) ^ 2) =
      ∑ k ∈ s, c k ^ 2 := by
    have hrew (θ φ : ℝ) :
        (∑ k ∈ s, c k * b2 k θ φ) ^ 2 =
        ∑ k ∈ s, ∑ l ∈ s, (c k * c l) * (b2 k θ φ * b2 l θ φ) := by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => by ring
    simp_rw [hrew]
    rw [int2_sum s (fun k θ φ => ∑ l ∈ s, (c k * c l) * (b2 k θ φ * b2 l θ φ))
      (fun k _ => continuous_finset_sum s fun l _ => continuous_const.mul ((hb_cont k).mul (hb_cont l)))]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [int2_sum s (fun l θ φ => (c k * c l) * (b2 k θ φ * b2 l θ φ))
      (fun l _ => continuous_const.mul ((hb_cont k).mul (hb_cont l)))]
    rw [Finset.sum_eq_single k]
    · have hp :
          π⁻¹ * ∫ θ in (0 : ℝ)..π, (π⁻¹ * ∫ φ in (0 : ℝ)..π,
            (c k * c k) * (b2 k θ φ * b2 k θ φ)) =
          (c k * c k) * (π⁻¹ * ∫ θ in (0 : ℝ)..π, (π⁻¹ * ∫ φ in (0 : ℝ)..π, b2 k θ φ * b2 k θ φ)) := by
        have h1 (θ : ℝ) : π⁻¹ * ∫ φ in (0 : ℝ)..π, (c k * c k) * (b2 k θ φ * b2 k θ φ) =
            (c k * c k) * (π⁻¹ * ∫ φ in (0 : ℝ)..π, b2 k θ φ * b2 k θ φ) := by
          rw [intervalIntegral.integral_const_mul]; ring
        simp_rw [h1, intervalIntegral.integral_const_mul]; ring
      rw [hp]
      have hin := basis2D_inner k k (hs k hk) (hs k hk)
      simp only [if_true] at hin
      dsimp only [b2]
      rw [hin, mul_one, sq]
    · intro l hl hlk
      have hp :
          π⁻¹ * ∫ θ in (0 : ℝ)..π, (π⁻¹ * ∫ φ in (0 : ℝ)..π,
            (c k * c l) * (b2 k θ φ * b2 l θ φ)) =
          (c k * c l) * (π⁻¹ * ∫ θ in (0 : ℝ)..π, (π⁻¹ * ∫ φ in (0 : ℝ)..π, b2 k θ φ * b2 l θ φ)) := by
        have h1 (θ : ℝ) : π⁻¹ * ∫ φ in (0 : ℝ)..π, (c k * c l) * (b2 k θ φ * b2 l θ φ) =
            (c k * c l) * (π⁻¹ * ∫ φ in (0 : ℝ)..π, b2 k θ φ * b2 l θ φ) := by
          rw [intervalIntegral.integral_const_mul]; ring
        simp_rw [h1, intervalIntegral.integral_const_mul]; ring
      rw [hp]
      have hin := basis2D_inner k l (hs k hk) (hs l hl)
      have hne : k ≠ l := hlk.symm
      simp only [hne, if_false] at hin
      dsimp only [b2]
      rw [hin, mul_zero]
    · intro h; exact absurd hk h
  have hexp :
      π⁻¹ * ∫ θ in (0 : ℝ)..π, (π⁻¹ * ∫ φ in (0 : ℝ)..π, R θ φ ^ 2) =
      (π⁻¹ * ∫ θ in (0 : ℝ)..π, (π⁻¹ * ∫ φ in (0 : ℝ)..π, G θ φ ^ 2)) - ∑ k ∈ s, c k ^ 2 := by
    have hrew (θ φ : ℝ) :
        R θ φ ^ 2 = (G θ φ ^ 2 - 2 * G θ φ * (∑ k ∈ s, c k * b2 k θ φ)) +
          (∑ k ∈ s, c k * b2 k θ φ) ^ 2 := by
      unfold R; ring
    simp_rw [hrew]
    have h1 : Continuous (Function.uncurry
        (fun θ φ => G θ φ ^ 2 - 2 * G θ φ * ∑ k ∈ s, c k * b2 k θ φ)) := by
      have heq : Function.uncurry (fun θ φ => G θ φ ^ 2 - 2 * G θ φ * ∑ k ∈ s, c k * b2 k θ φ) =
          fun p : ℝ × ℝ => G p.1 p.2 ^ 2 - 2 * G p.1 p.2 * ∑ k ∈ s, c k * b2 k p.1 p.2 := by
        ext ⟨θ, φ⟩; rfl
      rw [heq]
      exact (hG.pow 2).sub ((continuous_const.mul hG).mul hS_cont)
    rw [int2_add (fun θ φ => G θ φ ^ 2 - 2 * G θ φ * ∑ k ∈ s, c k * b2 k θ φ)
        (fun θ φ => (∑ k ∈ s, c k * b2 k θ φ) ^ 2) h1
        (show Continuous (Function.uncurry (fun θ φ => (∑ k ∈ s, c k * b2 k θ φ) ^ 2))
          from hS_cont.pow 2),
      int2_sub (fun θ φ => G θ φ ^ 2)
        (fun θ φ => 2 * G θ φ * ∑ k ∈ s, c k * b2 k θ φ)
        (show Continuous (Function.uncurry (fun θ φ => G θ φ ^ 2)) from hG.pow 2)
        (show Continuous (Function.uncurry (fun θ φ => 2 * G θ φ * ∑ k ∈ s, c k * b2 k θ φ))
          from (continuous_const.mul hG).mul hS_cont),
      hcross, hnorm]
    ring
  have hM_bound :
      π⁻¹ * ∫ θ in (0 : ℝ)..π, (π⁻¹ * ∫ φ in (0 : ℝ)..π, G θ φ ^ 2) ≤ M ^ 2 := by
    have hMnn : 0 ≤ M := (abs_nonneg (G 0 0)).trans (hM 0 0 ⟨le_rfl, pi_pos.le⟩ ⟨le_rfl, pi_pos.le⟩)
    have hinner_le (θ : ℝ) (hθ : θ ∈ Icc (0 : ℝ) π) :
        π⁻¹ * ∫ φ in (0 : ℝ)..π, G θ φ ^ 2 ≤ M ^ 2 := by
      have hi : π⁻¹ * ∫ _φ in (0 : ℝ)..π, M ^ 2 = M ^ 2 := by
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
        field_simp [pi_ne_zero]
      rw [← hi]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr pi_pos.le)
      refine intervalIntegral.integral_mono_on pi_pos.le
        (Continuous.intervalIntegrable ((hG.pow 2).comp (continuous_const.prodMk continuous_id)) _ _)
        intervalIntegrable_const fun φ hφ => ?_
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hM θ φ hθ hφ) 2
    have hi2 : π⁻¹ * ∫ _θ in (0 : ℝ)..π, M ^ 2 = M ^ 2 := by
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      field_simp [pi_ne_zero]
    rw [← hi2]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr pi_pos.le)
    refine intervalIntegral.integral_mono_on pi_pos.le
      (Continuous.intervalIntegrable (continuous_const.mul
        (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (hG.pow 2) _ _)) _ _)
      intervalIntegrable_const fun θ hθ => hinner_le θ hθ
  linarith [hR_sq_nn, hexp, hM_bound]

theorem ibp_twice_cos (g g' g'' : ℝ → ℝ)
    (hcg : Continuous g) (hcg' : Continuous g') (hcg'' : Continuous g'')
    (hd1 : ∀ θ, HasDerivAt g (g' θ) θ) (hd2 : ∀ θ, HasDerivAt g' (g'' θ) θ)
    (hb0 : g' 0 = 0) (hbpi : g' π = 0) (k : ℕ) (hk : 1 ≤ k) :
    ∫ θ in (0 : ℝ)..π, g θ * cos ((k : ℝ) * θ) =
      -((k : ℝ) ^ 2)⁻¹ * ∫ θ in (0 : ℝ)..π, g'' θ * cos ((k : ℝ) * θ) := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
  have h1_deriv : ∀ θ ∈ uIcc (0 : ℝ) π,
      HasDerivAt (fun t => g t * (sin ((k : ℝ) * t) / (k : ℝ)))
        (g' θ * (sin ((k : ℝ) * θ) / (k : ℝ)) + g θ * cos ((k : ℝ) * θ)) θ := fun θ _ => by
    have hs := ((hasDerivAt_sin ((k : ℝ) * θ)).comp θ ((hasDerivAt_id θ).const_mul (k : ℝ))).div_const (k : ℝ)
    have hmul := (hd1 θ).mul hs
    convert hmul using 1
    simp [mul_div_cancel_right₀ _ hk_ne]
  have h1_int : IntervalIntegrable (fun θ => g' θ * (sin ((k : ℝ) * θ) / (k : ℝ)) + g θ * cos ((k : ℝ) * θ))
      volume 0 π := by
    refine Continuous.intervalIntegrable ?_ _ _
    exact (hcg'.mul ((continuous_sin.comp (continuous_const.mul continuous_id)).div_const _)).add
      (hcg.mul (continuous_cos.comp (continuous_const.mul continuous_id)))
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt h1_deriv h1_int
  simp only [mul_zero, sin_zero, zero_div, Real.sin_nat_mul_pi] at h1
  have h1' : ∫ θ in (0 : ℝ)..π, g θ * cos ((k : ℝ) * θ) =
      -(k : ℝ)⁻¹ * ∫ θ in (0 : ℝ)..π, g' θ * sin ((k : ℝ) * θ) := by
    have hsplit := intervalIntegral.integral_add
      (Continuous.intervalIntegrable (μ := volume)
        (show Continuous (fun θ => g' θ * (sin ((k : ℝ) * θ) / (k : ℝ))) from
          hcg'.mul ((continuous_sin.comp ((continuous_const (y := (k : ℝ))).mul continuous_id)).div_const (k : ℝ)))
        0 π)
      (Continuous.intervalIntegrable (μ := volume)
        (show Continuous (fun θ => g θ * cos ((k : ℝ) * θ)) from
          hcg.mul (continuous_cos.comp ((continuous_const (y := (k : ℝ))).mul continuous_id)))
        0 π)
    rw [hsplit] at h1
    have hrew : (∫ θ in (0 : ℝ)..π, g' θ * (sin ((k : ℝ) * θ) / (k : ℝ))) =
        (k : ℝ)⁻¹ * ∫ θ in (0 : ℝ)..π, g' θ * sin ((k : ℝ) * θ) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun θ _ => by ring
    rw [hrew] at h1
    linarith
  have h2_deriv : ∀ θ ∈ uIcc (0 : ℝ) π,
      HasDerivAt (fun t => g' t * (-cos ((k : ℝ) * t) / (k : ℝ)))
        (g'' θ * (-cos ((k : ℝ) * θ) / (k : ℝ)) + g' θ * sin ((k : ℝ) * θ)) θ := fun θ _ => by
    have hc := (((hasDerivAt_cos ((k : ℝ) * θ)).comp θ
      ((hasDerivAt_id θ).const_mul (k : ℝ))).neg).div_const (k : ℝ)
    have hmul := (hd2 θ).mul hc
    convert hmul using 1
    simp [mul_div_cancel_right₀ _ hk_ne]
  have h2_int : IntervalIntegrable (fun θ => g'' θ * (-cos ((k : ℝ) * θ) / (k : ℝ)) + g' θ * sin ((k : ℝ) * θ))
      volume 0 π := by
    refine Continuous.intervalIntegrable ?_ _ _
    exact (hcg''.mul (((continuous_cos.comp (continuous_const.mul continuous_id)).neg).div_const _)).add
      (hcg'.mul (continuous_sin.comp (continuous_const.mul continuous_id)))
  have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt h2_deriv h2_int
  rw [hb0, hbpi, zero_mul, zero_mul, _root_.sub_self] at h2
  have h2' : ∫ θ in (0 : ℝ)..π, g' θ * sin ((k : ℝ) * θ) =
      (k : ℝ)⁻¹ * ∫ θ in (0 : ℝ)..π, g'' θ * cos ((k : ℝ) * θ) := by
    have hsplit := intervalIntegral.integral_add
      (Continuous.intervalIntegrable (μ := volume)
        (show Continuous (fun θ => g'' θ * (-cos ((k : ℝ) * θ) / (k : ℝ))) from
          hcg''.mul (((continuous_cos.comp ((continuous_const (y := (k : ℝ))).mul continuous_id)).neg).div_const (k : ℝ)))
        0 π)
      (Continuous.intervalIntegrable (μ := volume)
        (show Continuous (fun θ => g' θ * sin ((k : ℝ) * θ)) from
          hcg'.mul (continuous_sin.comp ((continuous_const (y := (k : ℝ))).mul continuous_id)))
        0 π)
    rw [hsplit] at h2
    have hrew : (∫ θ in (0 : ℝ)..π, g'' θ * (-cos ((k : ℝ) * θ) / (k : ℝ))) =
        -(k : ℝ)⁻¹ * ∫ θ in (0 : ℝ)..π, g'' θ * cos ((k : ℝ) * θ) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun θ _ => by ring
    rw [hrew] at h2
    linarith
  rw [h1', h2']
  ring

private def covG2 (P₀ P₁ P₂ : ℝ → ℝ → ℝ) (a : ℝ) (m n : ℕ) (θ φ : ℝ) : ℝ :=
  (P₂ (a * cos θ) (a * cos φ) * (-a * sin θ) ^ 2 + P₁ (a * cos θ) (a * cos φ) * (-a * cos θ)) *
    ((cos ((m : ℝ) * θ) * cos ((n : ℝ) * φ) + cos ((n : ℝ) * θ) * cos ((m : ℝ) * φ)) / 2) +
  2 * (P₁ (a * cos θ) (a * cos φ) * (-a * sin θ)) *
    ((-(m : ℝ) * sin ((m : ℝ) * θ) * cos ((n : ℝ) * φ) -
      (n : ℝ) * sin ((n : ℝ) * θ) * cos ((m : ℝ) * φ)) / 2) +
  P₀ (a * cos θ) (a * cos φ) *
    ((-(m : ℝ) ^ 2 * cos ((m : ℝ) * θ) * cos ((n : ℝ) * φ) -
      (n : ℝ) ^ 2 * cos ((n : ℝ) * θ) * cos ((m : ℝ) * φ)) / 2)

private theorem covG2_continuous {P₀ P₁ P₂ : ℝ → ℝ → ℝ}
    (hc₀ : Continuous (Function.uncurry P₀))
    (hc₁ : Continuous (Function.uncurry P₁))
    (hc₂ : Continuous (Function.uncurry P₂))
    (a : ℝ) (m n : ℕ) : Continuous (Function.uncurry (covG2 P₀ P₁ P₂ a m n)) := by
  have ha_pair : Continuous (fun p : ℝ × ℝ => (a * cos p.1, a * cos p.2)) :=
    (continuous_const.mul (continuous_cos.comp continuous_fst)).prodMk
      (continuous_const.mul (continuous_cos.comp continuous_snd))
  have hcP₀ := hc₀.comp ha_pair
  have hcP₁ := hc₁.comp ha_pair
  have hcP₂ := hc₂.comp ha_pair
  have heq : Function.uncurry (covG2 P₀ P₁ P₂ a m n) = fun p : ℝ × ℝ =>
      (Function.uncurry P₂ (a * cos p.1, a * cos p.2) * (-a * sin p.1) ^ 2 +
        Function.uncurry P₁ (a * cos p.1, a * cos p.2) * (-a * cos p.1)) *
        ((cos ((m : ℝ) * p.1) * cos ((n : ℝ) * p.2) + cos ((n : ℝ) * p.1) * cos ((m : ℝ) * p.2)) / 2) +
      2 * (Function.uncurry P₁ (a * cos p.1, a * cos p.2) * (-a * sin p.1)) *
        ((-(m : ℝ) * sin ((m : ℝ) * p.1) * cos ((n : ℝ) * p.2) -
          (n : ℝ) * sin ((n : ℝ) * p.1) * cos ((m : ℝ) * p.2)) / 2) +
      Function.uncurry P₀ (a * cos p.1, a * cos p.2) *
        ((-(m : ℝ) ^ 2 * cos ((m : ℝ) * p.1) * cos ((n : ℝ) * p.2) -
          (n : ℝ) ^ 2 * cos ((n : ℝ) * p.1) * cos ((m : ℝ) * p.2)) / 2) := by
    ext ⟨θ, φ⟩; rfl
  rw [heq]
  refine (((hcP₂.mul ((continuous_const.mul (continuous_sin.comp continuous_fst)).pow 2)).add
    (hcP₁.mul (continuous_const.mul (continuous_cos.comp continuous_fst)))).mul ?_).add
    ((continuous_const.mul (hcP₁.mul (continuous_const.mul (continuous_sin.comp continuous_fst)))).mul ?_) |>.add
    (hcP₀.mul ?_) <;> fun_prop

private theorem cos_2d_swap (F : ℝ → ℝ → ℝ) (hF : Continuous (Function.uncurry F)) (k : ℕ) :
    (π⁻¹ * ∫ θ in (0 : ℝ)..π, (π⁻¹ * ∫ φ in (0 : ℝ)..π,
      F θ φ * cos ((k : ℝ) * θ) * cos ((k : ℝ) * φ))) =
    (π⁻¹ * ∫ φ in (0 : ℝ)..π, (π⁻¹ * ∫ θ in (0 : ℝ)..π,
      F θ φ * cos ((k : ℝ) * θ)) * cos ((k : ℝ) * φ)) := by
  have hpull_phi (θ : ℝ) :
      (π⁻¹ * ∫ φ in (0 : ℝ)..π, F θ φ * cos ((k : ℝ) * θ) * cos ((k : ℝ) * φ)) =
      π⁻¹ * ∫ φ in (0 : ℝ)..π, (F θ φ * cos ((k : ℝ) * φ)) * cos ((k : ℝ) * θ) := by
    congr 1; refine intervalIntegral.integral_congr fun φ _ => by ring
  simp_rw [hpull_phi]
  have hcont_fub : Continuous (fun p : ℝ × ℝ => F p.1 p.2 * cos ((k : ℝ) * p.2) * cos ((k : ℝ) * p.1)) :=
    (hF.mul (continuous_cos.comp (continuous_const.mul continuous_snd))).mul
      (continuous_cos.comp (continuous_const.mul continuous_fst))
  have hint_on : IntegrableOn
      (Function.uncurry (fun θ φ => F θ φ * cos ((k : ℝ) * φ) * cos ((k : ℝ) * θ)))
      (Ioc 0 π ×ˢ Ioc 0 π) :=
    (ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
      hcont_fub.continuousOn).mono_set (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have hint_prod : Integrable
      (Function.uncurry (fun θ φ => F θ φ * cos ((k : ℝ) * φ) * cos ((k : ℝ) * θ)))
      ((volume.restrict (Ioc (0 : ℝ) π)).prod (volume.restrict (Ioc (0 : ℝ) π))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact hint_on
  have hfub := MeasureTheory.integral_integral_swap hint_prod
  have hleft :
      (π⁻¹ * ∫ θ in (0 : ℝ)..π, π⁻¹ * ∫ φ in (0 : ℝ)..π, F θ φ * cos ((k : ℝ) * φ) * cos ((k : ℝ) * θ)) =
      π⁻¹ * π⁻¹ * ∫ θ, ∫ φ, F θ φ * cos ((k : ℝ) * φ) * cos ((k : ℝ) * θ)
        ∂(volume.restrict (Ioc 0 π)) ∂(volume.restrict (Ioc 0 π)) := by
    simp_rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le pi_pos.le]
    ring
  have hright :
      (π⁻¹ * ∫ φ in (0 : ℝ)..π, (π⁻¹ * ∫ θ in (0 : ℝ)..π, F θ φ * cos ((k : ℝ) * θ)) * cos ((k : ℝ) * φ)) =
      π⁻¹ * π⁻¹ * ∫ φ, ∫ θ, F θ φ * cos ((k : ℝ) * φ) * cos ((k : ℝ) * θ)
        ∂(volume.restrict (Ioc 0 π)) ∂(volume.restrict (Ioc 0 π)) := by
    have hin (φ : ℝ) :
        (π⁻¹ * ∫ θ in (0 : ℝ)..π, F θ φ * cos ((k : ℝ) * θ)) * cos ((k : ℝ) * φ) =
        π⁻¹ * ∫ θ in (0 : ℝ)..π, F θ φ * cos ((k : ℝ) * φ) * cos ((k : ℝ) * θ) := by
      rw [mul_assoc, ← intervalIntegral.integral_mul_const]
      congr 1; refine intervalIntegral.integral_congr fun θ _ => by ring
    simp_rw [hin, intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le pi_pos.le]
    ring
  rw [hleft, hright, hfub]

private theorem cov_trig_q0_deriv (m n : ℕ) (φ θ : ℝ) :
    HasDerivAt (fun t => (cos ((m : ℝ) * t) * cos ((n : ℝ) * φ) + cos ((n : ℝ) * t) * cos ((m : ℝ) * φ)) / 2)
      ((-(m : ℝ) * sin ((m : ℝ) * θ) * cos ((n : ℝ) * φ) -
        (n : ℝ) * sin ((n : ℝ) * θ) * cos ((m : ℝ) * φ)) / 2) θ := by
  have hm1 : HasDerivAt (fun t => cos ((m : ℝ) * t) * cos ((n : ℝ) * φ))
      (-(m : ℝ) * sin ((m : ℝ) * θ) * cos ((n : ℝ) * φ)) θ :=
    (((hasDerivAt_cos ((m : ℝ) * θ)).comp θ ((hasDerivAt_id θ).const_mul (m : ℝ))).mul_const _).congr_deriv
      (by ring)
  have hn1 : HasDerivAt (fun t => cos ((n : ℝ) * t) * cos ((m : ℝ) * φ))
      (-(n : ℝ) * sin ((n : ℝ) * θ) * cos ((m : ℝ) * φ)) θ :=
    (((hasDerivAt_cos ((n : ℝ) * θ)).comp θ ((hasDerivAt_id θ).const_mul (n : ℝ))).mul_const _).congr_deriv
      (by ring)
  exact ((hm1.add hn1).div_const 2).congr_deriv (by ring)

private theorem cov_trig_q1_deriv (m n : ℕ) (φ θ : ℝ) :
    HasDerivAt (fun t => (-(m : ℝ) * sin ((m : ℝ) * t) * cos ((n : ℝ) * φ) -
        (n : ℝ) * sin ((n : ℝ) * t) * cos ((m : ℝ) * φ)) / 2)
      ((-(m : ℝ) ^ 2 * cos ((m : ℝ) * θ) * cos ((n : ℝ) * φ) -
        (n : ℝ) ^ 2 * cos ((n : ℝ) * θ) * cos ((m : ℝ) * φ)) / 2) θ := by
  have hm1 : HasDerivAt (fun t => -(m : ℝ) * sin ((m : ℝ) * t) * cos ((n : ℝ) * φ))
      (-(m : ℝ) ^ 2 * cos ((m : ℝ) * θ) * cos ((n : ℝ) * φ)) θ :=
    ((((hasDerivAt_sin ((m : ℝ) * θ)).comp θ
      ((hasDerivAt_id θ).const_mul (m : ℝ))).const_mul (-(m : ℝ))).mul_const _).congr_deriv
      (by ring)
  have hn1 : HasDerivAt (fun t => (n : ℝ) * sin ((n : ℝ) * t) * cos ((m : ℝ) * φ))
      ((n : ℝ) ^ 2 * cos ((n : ℝ) * θ) * cos ((m : ℝ) * φ)) θ :=
    ((((hasDerivAt_sin ((n : ℝ) * θ)).comp θ
      ((hasDerivAt_id θ).const_mul (n : ℝ))).const_mul (n : ℝ)).mul_const _).congr_deriv
      (by ring)
  exact (hm1.sub hn1).div_const 2

private theorem cov_feature_ibp_hd2 {P₀ P₁ P₂ : ℝ → ℝ → ℝ} {a φ : ℝ}
    (hP₀_d : ∀ θ, HasDerivAt (fun t => P₀ (a * cos t) (a * cos φ)) (P₁ (a * cos θ) (a * cos φ) * (-a * sin θ)) θ)
    (hP₁_d : ∀ θ, HasDerivAt (fun t => P₁ (a * cos t) (a * cos φ)) (P₂ (a * cos θ) (a * cos φ) * (-a * sin θ)) θ)
    (m n : ℕ) (θ : ℝ) :
    HasDerivAt
      (fun t => P₁ (a * cos t) (a * cos φ) * (-a * sin t) *
          ((cos ((m : ℝ) * t) * cos ((n : ℝ) * φ) + cos ((n : ℝ) * t) * cos ((m : ℝ) * φ)) / 2) +
        P₀ (a * cos t) (a * cos φ) *
          ((-(m : ℝ) * sin ((m : ℝ) * t) * cos ((n : ℝ) * φ) -
            (n : ℝ) * sin ((n : ℝ) * t) * cos ((m : ℝ) * φ)) / 2))
      (covG2 P₀ P₁ P₂ a m n θ φ) θ := by
  have hA : HasDerivAt (fun t => P₁ (a * cos t) (a * cos φ) * (-a * sin t))
      (P₂ (a * cos θ) (a * cos φ) * (-a * sin θ) ^ 2 + P₁ (a * cos θ) (a * cos φ) * (-a * cos θ)) θ := by
    have hs : HasDerivAt (fun t => -a * sin t) (-a * cos θ) θ :=
      ((hasDerivAt_sin θ).const_mul (-a)).congr_deriv (by ring)
    exact ((hP₁_d θ).mul hs).congr_deriv (by ring)
  exact ((hA.mul (cov_trig_q0_deriv m n φ θ)).add
    ((hP₀_d θ).mul (cov_trig_q1_deriv m n φ θ))).congr_deriv (by unfold covG2; ring)

private def covG1 (P₀ P₁ : ℝ → ℝ → ℝ) (a φ : ℝ) (m n : ℕ) (θ : ℝ) : ℝ :=
  P₁ (a * cos θ) (a * cos φ) * (-a * sin θ) *
    ((cos ((m : ℝ) * θ) * cos ((n : ℝ) * φ) + cos ((n : ℝ) * θ) * cos ((m : ℝ) * φ)) / 2) +
  P₀ (a * cos θ) (a * cos φ) *
    ((-(m : ℝ) * sin ((m : ℝ) * θ) * cos ((n : ℝ) * φ) -
      (n : ℝ) * sin ((n : ℝ) * θ) * cos ((m : ℝ) * φ)) / 2)

private theorem covG1_continuous {P₀ P₁ : ℝ → ℝ → ℝ}
    (hc₀ : Continuous (Function.uncurry P₀)) (hc₁ : Continuous (Function.uncurry P₁))
    (a φ : ℝ) (m n : ℕ) : Continuous (covG1 P₀ P₁ a φ m n) := by
  have h1 : Continuous (fun t => P₁ (a * cos t) (a * cos φ)) :=
    hc₁.comp (((continuous_const (y := a)).mul continuous_cos).prodMk (continuous_const (y := a * cos φ)))
  have h2 : Continuous (fun t => P₀ (a * cos t) (a * cos φ)) :=
    hc₀.comp (((continuous_const (y := a)).mul continuous_cos).prodMk (continuous_const (y := a * cos φ)))
  have hsin : Continuous (fun t => -a * sin t) := (continuous_const (y := -a)).mul continuous_sin
  have hq0 : Continuous (fun t => (cos ((m : ℝ) * t) * cos ((n : ℝ) * φ) +
      cos ((n : ℝ) * t) * cos ((m : ℝ) * φ)) / 2) :=
    (((continuous_cos.comp ((continuous_const (y := (m : ℝ))).mul continuous_id)).mul
        (continuous_const (y := cos ((n : ℝ) * φ)))).add
      ((continuous_cos.comp ((continuous_const (y := (n : ℝ))).mul continuous_id)).mul
        (continuous_const (y := cos ((m : ℝ) * φ))))).div_const 2
  have hq1 : Continuous (fun t => (-(m : ℝ) * sin ((m : ℝ) * t) * cos ((n : ℝ) * φ) -
      (n : ℝ) * sin ((n : ℝ) * t) * cos ((m : ℝ) * φ)) / 2) :=
    ((((continuous_const (y := -(m : ℝ))).mul
        (continuous_sin.comp ((continuous_const (y := (m : ℝ))).mul continuous_id))).mul
        (continuous_const (y := cos ((n : ℝ) * φ)))).sub
      (((continuous_const (y := (n : ℝ))).mul
        (continuous_sin.comp ((continuous_const (y := (n : ℝ))).mul continuous_id))).mul
        (continuous_const (y := cos ((m : ℝ) * φ))))).div_const 2
  exact ((h1.mul hsin).mul hq0).add (h2.mul hq1)

private theorem cov_feature_ibp_1d {F₀ P₀ P₁ P₂ : ℝ → ℝ → ℝ} {a : ℝ} (m n k : ℕ)
    (hP₀_d_along : ∀ θ φ, HasDerivAt (fun z => P₀ z (a * cos φ)) (P₁ (a * cos θ) (a * cos φ)) (a * cos θ))
    (hP₁_d_along : ∀ θ φ, HasDerivAt (fun z => P₁ z (a * cos φ)) (P₂ (a * cos θ) (a * cos φ)) (a * cos θ))
    (hc₀ : Continuous (Function.uncurry P₀))
    (hc₁ : Continuous (Function.uncurry P₁))
    (hF₀_cont : Continuous (Function.uncurry F₀))
    (hG₂_cont : Continuous (Function.uncurry (covG2 P₀ P₁ P₂ a m n)))
    (hk : 1 ≤ k)
    (hmatch : ∀ θ φ, F₀ θ φ = P₀ (a * cos θ) (a * cos φ) *
      ((cos ((m : ℝ) * θ) * cos ((n : ℝ) * φ) + cos ((n : ℝ) * θ) * cos ((m : ℝ) * φ)) / 2))
    (φ : ℝ) :
    ∫ θ in (0 : ℝ)..π, F₀ θ φ * cos ((k : ℝ) * θ) =
      -((k : ℝ) ^ 2)⁻¹ * ∫ θ in (0 : ℝ)..π, covG2 P₀ P₁ P₂ a m n θ φ * cos ((k : ℝ) * θ) := by
  have hP₀_d (θ : ℝ) :
      HasDerivAt (fun t => P₀ (a * cos t) (a * cos φ))
        (P₁ (a * cos θ) (a * cos φ) * (-a * sin θ)) θ := by
    have hcos : HasDerivAt (fun t => a * cos t) (-a * sin θ) θ :=
      ((hasDerivAt_cos θ).const_mul a).congr_deriv (by ring)
    exact (hP₀_d_along θ φ).comp θ hcos
  have hP₁_d (θ : ℝ) :
      HasDerivAt (fun t => P₁ (a * cos t) (a * cos φ))
        (P₂ (a * cos θ) (a * cos φ) * (-a * sin θ)) θ := by
    have hcos : HasDerivAt (fun t => a * cos t) (-a * sin θ) θ :=
      ((hasDerivAt_cos θ).const_mul a).congr_deriv (by ring)
    exact (hP₁_d_along θ φ).comp θ hcos
  have hd1 : ∀ θ, HasDerivAt (fun t => F₀ t φ) (covG1 P₀ P₁ a φ m n θ) θ := fun θ => by
    have heq_g : (fun t => F₀ t φ) = fun t => P₀ (a * cos t) (a * cos φ) *
        ((cos ((m : ℝ) * t) * cos ((n : ℝ) * φ) + cos ((n : ℝ) * t) * cos ((m : ℝ) * φ)) / 2) :=
      funext (fun t => hmatch t φ)
    rw [heq_g]
    exact ((hP₀_d θ).mul (cov_trig_q0_deriv m n φ θ)).congr_deriv (by unfold covG1; ring)
  have hd2 : ∀ θ, HasDerivAt (covG1 P₀ P₁ a φ m n) (covG2 P₀ P₁ P₂ a m n θ φ) θ :=
    fun θ => cov_feature_ibp_hd2 (a := a) (φ := φ) hP₀_d hP₁_d m n θ
  have hcg : Continuous (fun t => F₀ t φ) := by
    have heq : (fun t => F₀ t φ) = fun x => Function.uncurry F₀ (id x, φ) := by ext t; rfl
    rw [heq]
    exact hF₀_cont.comp (continuous_id.prodMk (continuous_const (y := φ)))
  have hcg' : Continuous (covG1 P₀ P₁ a φ m n) := covG1_continuous hc₀ hc₁ a φ m n
  have hcg'' : Continuous (fun t => covG2 P₀ P₁ P₂ a m n t φ) := by
    have heq : (fun t => covG2 P₀ P₁ P₂ a m n t φ) =
        fun x => Function.uncurry (covG2 P₀ P₁ P₂ a m n) (id x, φ) := by ext t; rfl
    rw [heq]
    exact hG₂_cont.comp (continuous_id.prodMk (continuous_const (y := φ)))
  have hb0 : covG1 P₀ P₁ a φ m n 0 = 0 := by
    unfold covG1
    simp only [Real.sin_zero, mul_zero, zero_mul, _root_.sub_self, zero_div, add_zero]
  have hbpi : covG1 P₀ P₁ a φ m n π = 0 := by
    unfold covG1
    simp only [Real.sin_pi, mul_zero, zero_mul, Real.sin_nat_mul_pi, _root_.sub_self, zero_div, add_zero]
  exact ibp_twice_cos (fun t => F₀ t φ) (covG1 P₀ P₁ a φ m n) (fun t => covG2 P₀ P₁ P₂ a m n t φ)
    hcg hcg' hcg'' hd1 hd2 hb0 hbpi k hk

private theorem cov_feature_ibp_helper {F₀ P₀ P₁ P₂ : ℝ → ℝ → ℝ} {a : ℝ} (m n k : ℕ)
    (hP₀_d_along : ∀ θ φ, HasDerivAt (fun z => P₀ z (a * cos φ)) (P₁ (a * cos θ) (a * cos φ)) (a * cos θ))
    (hP₁_d_along : ∀ θ φ, HasDerivAt (fun z => P₁ z (a * cos φ)) (P₂ (a * cos θ) (a * cos φ)) (a * cos θ))
    (hc₀ : Continuous (Function.uncurry P₀))
    (hc₁ : Continuous (Function.uncurry P₁))
    (hc₂ : Continuous (Function.uncurry P₂))
    (hk : 1 ≤ k)
    (hmatch : ∀ θ φ, F₀ θ φ = P₀ (a * cos θ) (a * cos φ) *
      ((cos ((m : ℝ) * θ) * cos ((n : ℝ) * φ) + cos ((n : ℝ) * θ) * cos ((m : ℝ) * φ)) / 2)) :
    covDiagCoeff F₀ k = -((k : ℝ) ^ 2)⁻¹ * covDiagCoeff (covG2 P₀ P₁ P₂ a m n) k := by
  have hG₂_cont : Continuous (Function.uncurry (covG2 P₀ P₁ P₂ a m n)) :=
    covG2_continuous hc₀ hc₁ hc₂ a m n
  have hF₀_cont : Continuous (Function.uncurry F₀) := by
    have heq : Function.uncurry F₀ = fun p : ℝ × ℝ =>
        Function.uncurry P₀ (a * cos p.1, a * cos p.2) *
          ((cos ((m : ℝ) * p.1) * cos ((n : ℝ) * p.2) + cos ((n : ℝ) * p.1) * cos ((m : ℝ) * p.2)) / 2) := by
      ext ⟨θ, φ⟩; exact hmatch θ φ
    rw [heq]
    have ha_pair : Continuous (fun p : ℝ × ℝ => (a * cos p.1, a * cos p.2)) :=
      (continuous_const.mul (continuous_cos.comp continuous_fst)).prodMk
        (continuous_const.mul (continuous_cos.comp continuous_snd))
    exact (hc₀.comp ha_pair).mul
      (((continuous_cos.comp (continuous_const.mul continuous_fst)).mul
          (continuous_cos.comp (continuous_const.mul continuous_snd))).add
        ((continuous_cos.comp (continuous_const.mul continuous_fst)).mul
          (continuous_cos.comp (continuous_const.mul continuous_snd))) |>.div_const 2)
  have hinner_ibp := cov_feature_ibp_1d m n k hP₀_d_along hP₁_d_along hc₀ hc₁ hF₀_cont hG₂_cont hk hmatch
  rw [covDiagCoeff, covDiagCoeff, cos_2d_swap F₀ hF₀_cont k,
    cos_2d_swap (covG2 P₀ P₁ P₂ a m n) hG₂_cont k]
  have hsub (φ : ℝ) :
      (π⁻¹ * ∫ θ in (0 : ℝ)..π, F₀ θ φ * cos ((k : ℝ) * θ)) * cos ((k : ℝ) * φ) =
      -((k : ℝ) ^ 2)⁻¹ * ((π⁻¹ * ∫ θ in (0 : ℝ)..π, covG2 P₀ P₁ P₂ a m n θ φ * cos ((k : ℝ) * θ)) *
        cos ((k : ℝ) * φ)) := by
    rw [hinner_ibp φ]; ring
  simp_rw [hsub, intervalIntegral.integral_const_mul]
  ring

theorem cov_feature_bound {lam b₀ : ℝ} (hl : 0 < lam) (hb₀ : 0 < b₀) :
    ∃ C_cov : ℝ, 0 ≤ C_cov ∧ ∀ (j : ℕ) (α : SymPair j),
      Summable (covTerm lam b₀ (covAngle lam (kernelMul lam (symFeature lam α)))) ∧
      |covFunctional lam b₀ (covAngle lam (kernelMul lam (symFeature lam α)))| ≤
        C_cov * ((j + 1 : ℕ) : ℝ) ^ 2 := by
  let a := bohrRawRadius lam
  have ha := radius_pos hl
  have hle_w : a ≤ window lam := ((band_inside hl).trans (window_large hl)).le
  let P₀ : ℝ → ℝ → ℝ := patchK lam (window lam)
  let P₁ : ℝ → ℝ → ℝ := dx P₀
  let P₂ : ℝ → ℝ → ℝ := dx P₁
  have hP₀ : ContDiff ℝ 2 (Function.uncurry P₀) := patch_smooth hl
  have hP₁ : ContDiff ℝ 1 (Function.uncurry P₁) := dx_smooth (n := 1) hP₀
  have hP₂ : ContDiff ℝ 0 (Function.uncurry P₂) := dx_smooth (n := 0) hP₁
  have hc₀ : Continuous (Function.uncurry P₀) := hP₀.continuous
  have hc₁ : Continuous (Function.uncurry P₁) := hP₁.continuous
  have hc₂ : Continuous (Function.uncurry P₂) := hP₂.continuous
  have hP₀_d_along : ∀ θ φ, HasDerivAt (fun z => P₀ z (a * cos φ)) (P₁ (a * cos θ) (a * cos φ)) (a * cos θ) := by
    intro θ φ
    have hx_d := along_x (hP₀.of_le (by norm_num)) (a * cos θ) (a * cos φ)
    have hdx : fderiv ℝ (Function.uncurry P₀) (a * cos θ, a * cos φ) (1, 0) = P₁ (a * cos θ) (a * cos φ) := by
      simpa only [P₁, dx] using hx_d.deriv.symm
    rw [hdx] at hx_d
    exact hx_d
  have hP₁_d_along : ∀ θ φ, HasDerivAt (fun z => P₁ z (a * cos φ)) (P₂ (a * cos θ) (a * cos φ)) (a * cos θ) := by
    intro θ φ
    have hx_d := along_x hP₁ (a * cos θ) (a * cos φ)
    have hdx : fderiv ℝ (Function.uncurry P₁) (a * cos θ, a * cos φ) (1, 0) = P₂ (a * cos θ) (a * cos φ) := by
      simpa only [P₂, dx] using hx_d.deriv.symm
    rw [hdx] at hx_d
    exact hx_d
  have hcomp : IsCompact (Icc (-a) a ×ˢ Icc (-a) a) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨B₀, hB₀⟩ := hcomp.exists_bound_of_continuousOn hc₀.continuousOn
  obtain ⟨B₁, hB₁⟩ := hcomp.exists_bound_of_continuousOn hc₁.continuousOn
  obtain ⟨B₂, hB₂⟩ := hcomp.exists_bound_of_continuousOn hc₂.continuousOn
  let M_ang : ℝ := (|B₂| * a ^ 2 + |B₁| * a) + 2 * (|B₁| * a) + |B₀|
  have hM_ang : 0 ≤ M_ang := by unfold M_ang; positivity
  have h_sum_inv_sq : Summable (fun k : ℕ => ((k : ℝ) ^ 2)⁻¹) :=
    Real.summable_nat_pow_inv.mpr (by norm_num)
  let S₂ := ∑' k : ℕ, ((k : ℝ) ^ 2)⁻¹
  have hS₂_nn : 0 ≤ S₂ := tsum_nonneg fun k => by positivity
  let C_cov := cylinderBound b₀ * √S₂ * (M_ang / 2)
  have hC_cov_nn : 0 ≤ C_cov := by
    have hcb : 0 ≤ cylinderBound b₀ := by unfold cylinderBound; positivity
    unfold C_cov; positivity
  refine ⟨C_cov, hC_cov_nn, fun j α => ?_⟩
  let m : ℕ := α.1.1.val
  let n : ℕ := α.1.2.val
  have hm_le : m ≤ j := Nat.lt_succ_iff.mp α.1.1.isLt
  have hn_le : n ≤ j := Nat.lt_succ_iff.mp α.1.2.isLt
  let N : ℝ := ((j + 1 : ℕ) : ℝ)
  have hN_nn : 0 ≤ N := by positivity
  let G₂ : ℝ → ℝ → ℝ := covG2 P₀ P₁ P₂ a m n
  have hG₂_cont : Continuous (Function.uncurry G₂) := covG2_continuous hc₀ hc₁ hc₂ a m n
  have hG₂_bound (θ φ : ℝ) (_hθ : θ ∈ Icc (0 : ℝ) π) (_hφ : φ ∈ Icc (0 : ℝ) π) :
      |G₂ θ φ| ≤ M_ang * N ^ 2 := by
    have hx_mem : (a * cos θ, a * cos φ) ∈ Icc (-a) a ×ˢ Icc (-a) a := by
      refine ⟨abs_le.mp ?_, abs_le.mp ?_⟩ <;>
        exact (abs_mul a _).trans_le (by rw [abs_of_pos ha]; exact mul_le_of_le_one_right ha.le (abs_cos_le_one _))
    have hb0 : |P₀ (a * cos θ) (a * cos φ)| ≤ |B₀| := by
      have := hB₀ _ hx_mem
      rw [Real.norm_eq_abs] at this
      exact (this.trans (le_abs_self _))
    have hb1 : |P₁ (a * cos θ) (a * cos φ)| ≤ |B₁| := by
      have := hB₁ _ hx_mem
      rw [Real.norm_eq_abs] at this
      exact (this.trans (le_abs_self _))
    have hb2 : |P₂ (a * cos θ) (a * cos φ)| ≤ |B₂| := by
      have := hB₂ _ hx_mem
      rw [Real.norm_eq_abs] at this
      exact (this.trans (le_abs_self _))
    have hq0 : |(cos ((m : ℝ) * θ) * cos ((n : ℝ) * φ) + cos ((n : ℝ) * θ) * cos ((m : ℝ) * φ)) / 2| ≤ 1 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      refine (div_le_one (by norm_num : (0 : ℝ) < 2)).mpr ?_
      have h1 : |cos ((m : ℝ) * θ) * cos ((n : ℝ) * φ)| ≤ 1 := by
        rw [abs_mul]; exact mul_le_one₀ (abs_cos_le_one _) (abs_nonneg _) (abs_cos_le_one _)
      have h2 : |cos ((n : ℝ) * θ) * cos ((m : ℝ) * φ)| ≤ 1 := by
        rw [abs_mul]; exact mul_le_one₀ (abs_cos_le_one _) (abs_nonneg _) (abs_cos_le_one _)
      exact (abs_add_le _ _).trans (by linarith)
    have hq1 : |(-(m : ℝ) * sin ((m : ℝ) * θ) * cos ((n : ℝ) * φ) -
        (n : ℝ) * sin ((n : ℝ) * θ) * cos ((m : ℝ) * φ)) / 2| ≤ N := by
      have hmN : (m : ℝ) ≤ N := by unfold N; exact_mod_cast Nat.le_succ_of_le hm_le
      have hnN : (n : ℝ) ≤ N := by unfold N; exact_mod_cast Nat.le_succ_of_le hn_le
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      refine (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr ?_
      have h1 : |-(m : ℝ) * sin ((m : ℝ) * θ) * cos ((n : ℝ) * φ)| ≤ N := by
        rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (Nat.cast_nonneg m)]
        exact (mul_le_mul (mul_le_of_le_one_right (Nat.cast_nonneg _) (abs_sin_le_one _))
          (abs_cos_le_one _) (abs_nonneg _) (Nat.cast_nonneg _)).trans (by linarith)
      have h2 : |(n : ℝ) * sin ((n : ℝ) * θ) * cos ((m : ℝ) * φ)| ≤ N := by
        rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
        exact (mul_le_mul (mul_le_of_le_one_right (Nat.cast_nonneg _) (abs_sin_le_one _))
          (abs_cos_le_one _) (abs_nonneg _) (Nat.cast_nonneg _)).trans (by linarith)
      exact (abs_sub _ _).trans (by linarith)
    have hq2 : |(-(m : ℝ) ^ 2 * cos ((m : ℝ) * θ) * cos ((n : ℝ) * φ) -
        (n : ℝ) ^ 2 * cos ((n : ℝ) * θ) * cos ((m : ℝ) * φ)) / 2| ≤ N ^ 2 := by
      have hmN : (m : ℝ) ≤ N := by unfold N; exact_mod_cast Nat.le_succ_of_le hm_le
      have hnN : (n : ℝ) ≤ N := by unfold N; exact_mod_cast Nat.le_succ_of_le hn_le
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      refine (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr ?_
      have h1 : |-(m : ℝ) ^ 2 * cos ((m : ℝ) * θ) * cos ((n : ℝ) * φ)| ≤ N ^ 2 := by
        rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (sq_nonneg (m : ℝ))]
        refine (mul_le_mul (mul_le_of_le_one_right (sq_nonneg _) (abs_cos_le_one _))
          (abs_cos_le_one _) (abs_nonneg _) (sq_nonneg _)).trans ?_
        nlinarith [Nat.cast_nonneg (α := ℝ) m]
      have h2 : |(n : ℝ) ^ 2 * cos ((n : ℝ) * θ) * cos ((m : ℝ) * φ)| ≤ N ^ 2 := by
        rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (n : ℝ))]
        refine (mul_le_mul (mul_le_of_le_one_right (sq_nonneg _) (abs_cos_le_one _))
          (abs_cos_le_one _) (abs_nonneg _) (sq_nonneg _)).trans ?_
        nlinarith [Nat.cast_nonneg (α := ℝ) n]
      exact (abs_sub _ _).trans (by linarith)
    have hsa1 : |-a * sin θ| ≤ a := by
      rw [abs_mul, abs_neg, abs_of_pos ha]
      exact mul_le_of_le_one_right ha.le (abs_sin_le_one θ)
    have hsa : |(-a * sin θ) ^ 2| ≤ a ^ 2 := by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) hsa1 2
    have hca1 : |-a * cos θ| ≤ a := by
      rw [abs_mul, abs_neg, abs_of_pos ha]
      exact mul_le_of_le_one_right ha.le (abs_cos_le_one θ)
    have hN1 : 1 ≤ N := by unfold N; exact_mod_cast Nat.succ_pos j
    have hN12 : 1 ≤ N ^ 2 := by nlinarith
    have hN1_2 : N ≤ N ^ 2 := by nlinarith
    have ht1 : |(P₂ (a * cos θ) (a * cos φ) * (-a * sin θ) ^ 2 + P₁ (a * cos θ) (a * cos φ) * (-a * cos θ)) *
        ((cos ((m : ℝ) * θ) * cos ((n : ℝ) * φ) + cos ((n : ℝ) * θ) * cos ((m : ℝ) * φ)) / 2)| ≤
        (|B₂| * a ^ 2 + |B₁| * a) * N ^ 2 := by
      rw [abs_mul]
      have hfst : |P₂ (a * cos θ) (a * cos φ) * (-a * sin θ) ^ 2 + P₁ (a * cos θ) (a * cos φ) * (-a * cos θ)| ≤
          |B₂| * a ^ 2 + |B₁| * a :=
        (abs_add_le _ _).trans (add_le_add
          (by rw [abs_mul]; exact mul_le_mul hb2 hsa (abs_nonneg _) (abs_nonneg _))
          (by rw [abs_mul]; exact mul_le_mul hb1 hca1 (abs_nonneg _) (abs_nonneg _)))
      exact (mul_le_mul hfst hq0 (abs_nonneg _) (by positivity)).trans
        (by nlinarith [show 0 ≤ |B₂| * a ^ 2 + |B₁| * a by positivity])
    have ht2 : |2 * (P₁ (a * cos θ) (a * cos φ) * (-a * sin θ)) *
        ((-(m : ℝ) * sin ((m : ℝ) * θ) * cos ((n : ℝ) * φ) -
          (n : ℝ) * sin ((n : ℝ) * θ) * cos ((m : ℝ) * φ)) / 2)| ≤
        (2 * (|B₁| * a)) * N ^ 2 := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hfst : |P₁ (a * cos θ) (a * cos φ) * (-a * sin θ)| ≤ |B₁| * a := by
        rw [abs_mul]; exact mul_le_mul hb1 hsa1 (abs_nonneg _) (abs_nonneg _)
      exact (mul_le_mul (mul_le_mul_of_nonneg_left hfst (by norm_num)) hq1 (abs_nonneg _) (by positivity)).trans
        (by nlinarith [show 0 ≤ |B₁| * a by positivity])
    have ht3 : |P₀ (a * cos θ) (a * cos φ) *
        ((-(m : ℝ) ^ 2 * cos ((m : ℝ) * θ) * cos ((n : ℝ) * φ) -
          (n : ℝ) ^ 2 * cos ((n : ℝ) * θ) * cos ((m : ℝ) * φ)) / 2)| ≤
        |B₀| * N ^ 2 := by
      rw [abs_mul]
      exact mul_le_mul hb0 hq2 (abs_nonneg _) (abs_nonneg _)
    calc |G₂ θ φ|
        ≤ |(P₂ (a * cos θ) (a * cos φ) * (-a * sin θ) ^ 2 + P₁ (a * cos θ) (a * cos φ) * (-a * cos θ)) *
            ((cos ((m : ℝ) * θ) * cos ((n : ℝ) * φ) + cos ((n : ℝ) * θ) * cos ((m : ℝ) * φ)) / 2)| +
          |2 * (P₁ (a * cos θ) (a * cos φ) * (-a * sin θ)) *
            ((-(m : ℝ) * sin ((m : ℝ) * θ) * cos ((n : ℝ) * φ) -
              (n : ℝ) * sin ((n : ℝ) * θ) * cos ((m : ℝ) * φ)) / 2)| +
          |P₀ (a * cos θ) (a * cos φ) *
            ((-(m : ℝ) ^ 2 * cos ((m : ℝ) * θ) * cos ((n : ℝ) * φ) -
              (n : ℝ) ^ 2 * cos ((n : ℝ) * θ) * cos ((m : ℝ) * φ)) / 2)| := by
          unfold G₂
          exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ M_ang * N ^ 2 := by unfold M_ang; linarith [ht1, ht2, ht3]
  -- Now prove IBP relation for covDiagCoeff
  have hibp (k : ℕ) (hk : 1 ≤ k) :
      covDiagCoeff (covAngle lam (kernelMul lam (symFeature lam α))) k =
      -((k : ℝ) ^ 2)⁻¹ * covDiagCoeff G₂ k := by
    have hmatch (θ φ : ℝ) :
        covAngle lam (kernelMul lam (symFeature lam α)) θ φ =
        P₀ (a * cos θ) (a * cos φ) *
          ((cos ((m : ℝ) * θ) * cos ((n : ℝ) * φ) + cos ((n : ℝ) * θ) * cos ((m : ℝ) * φ)) / 2) := by
      unfold covAngle kernelMul
      have hx : |a * cos θ| ≤ window lam :=
        ((abs_mul a _).trans_le (by rw [abs_of_pos ha]; exact mul_le_of_le_one_right ha.le (abs_cos_le_one θ))).trans hle_w
      have hy : |a * cos φ| ≤ window lam :=
        ((abs_mul a _).trans_le (by rw [abs_of_pos ha]; exact mul_le_of_le_one_right ha.le (abs_cos_le_one φ))).trans hle_w
      rw [← patch_matches hl hx hy, symFeature_cos hl α θ φ]
    exact cov_feature_ibp_helper m n k hP₀_d_along hP₁_d_along hc₀ hc₁ hc₂ hk hmatch
  -- Now bound finite sums of |covTerm ...|
  have hfin_bound (s : Finset ℕ) :
      ∑ k ∈ s, |covTerm lam b₀ (covAngle lam (kernelMul lam (symFeature lam α))) k| ≤
        C_cov * N ^ 2 := by
    let s₁ := s.filter (fun k => 1 ≤ k)
    have hsplit : ∑ k ∈ s, |covTerm lam b₀ (covAngle lam (kernelMul lam (symFeature lam α))) k| =
        ∑ k ∈ s₁, |covTerm lam b₀ (covAngle lam (kernelMul lam (symFeature lam α))) k| := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun k hk hk1 => ?_
      have hk0 : k = 0 := by
        have hnot : ¬ (1 ≤ k) := fun hle => hk1 (Finset.mem_filter.mpr ⟨hk, hle⟩)
        exact Nat.lt_one_iff.mp (Nat.lt_of_not_ge hnot)
      subst hk0
      simp [covTerm]
    rw [hsplit]
    have hterm_le (k : ℕ) (hk : k ∈ s₁) :
        |covTerm lam b₀ (covAngle lam (kernelMul lam (symFeature lam α))) k| ≤
          cylinderBound b₀ * 2⁻¹ * ((k : ℝ)⁻¹ * |2 * covDiagCoeff G₂ k|) := by
      have hk1 : 1 ≤ k := (Finset.mem_filter.mp hk).2
      have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk1
      have hwb := covWeight_bounds (lam := lam) hb₀ k
      rw [covTerm, abs_mul, abs_mul, abs_of_pos hk_pos, abs_of_nonneg hwb.1, hibp k hk1,
        abs_mul, abs_neg, abs_inv, abs_of_pos (sq_pos_of_pos hk_pos)]
      have heq : (k : ℝ) * cylinderBound b₀ * (((k : ℝ) ^ 2)⁻¹ * |covDiagCoeff G₂ k|) =
          cylinderBound b₀ * 2⁻¹ * ((k : ℝ)⁻¹ * |2 * covDiagCoeff G₂ k|) := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        field_simp [hk_pos.ne']
      calc (k : ℝ) * covWeight lam b₀ k * (((k : ℝ) ^ 2)⁻¹ * |covDiagCoeff G₂ k|)
          ≤ (k : ℝ) * cylinderBound b₀ * (((k : ℝ) ^ 2)⁻¹ * |covDiagCoeff G₂ k|) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hwb.2 hk_pos.le) (by positivity)
        _ = cylinderBound b₀ * 2⁻¹ * ((k : ℝ)⁻¹ * |2 * covDiagCoeff G₂ k|) := heq
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq s₁ (fun k => (k : ℝ)⁻¹)
      (fun k => |2 * covDiagCoeff G₂ k|)
    have hinv_le : ∑ k ∈ s₁, ((k : ℝ)⁻¹) ^ 2 ≤ S₂ := by
      have h1 : ∀ k ∈ s₁, ((k : ℝ)⁻¹) ^ 2 = ((k : ℝ) ^ 2)⁻¹ := fun k _ => by ring
      rw [Finset.sum_congr rfl h1]
      exact Summable.sum_le_tsum s₁ (fun _ _ => by positivity) h_sum_inv_sq
    have hbessel : ∑ k ∈ s₁, |2 * covDiagCoeff G₂ k| ^ 2 ≤ (M_ang * N ^ 2) ^ 2 := by
      simp_rw [sq_abs]
      exact finite_bessel_2d G₂ hG₂_cont hG₂_bound s₁ fun k hk => (Finset.mem_filter.mp hk).2
    have hsq_sum : (∑ k ∈ s₁, (k : ℝ)⁻¹ * |2 * covDiagCoeff G₂ k|) ^ 2 ≤
        S₂ * (M_ang * N ^ 2) ^ 2 :=
      hcs.trans (mul_le_mul hinv_le hbessel (Finset.sum_nonneg fun _ _ => sq_nonneg _) hS₂_nn)
    have hsum_le : ∑ k ∈ s₁, (k : ℝ)⁻¹ * |2 * covDiagCoeff G₂ k| ≤ √S₂ * (M_ang * N ^ 2) := by
      have hsqrt := Real.sqrt_le_sqrt hsq_sum
      rw [Real.sqrt_sq (Finset.sum_nonneg fun _ _ => by positivity),
        Real.sqrt_mul hS₂_nn, Real.sqrt_sq (by positivity)] at hsqrt
      exact hsqrt
    calc ∑ k ∈ s₁, |covTerm lam b₀ (covAngle lam (kernelMul lam (symFeature lam α))) k|
        ≤ ∑ k ∈ s₁, cylinderBound b₀ * 2⁻¹ * ((k : ℝ)⁻¹ * |2 * covDiagCoeff G₂ k|) :=
          Finset.sum_le_sum hterm_le
      _ = cylinderBound b₀ * 2⁻¹ * ∑ k ∈ s₁, (k : ℝ)⁻¹ * |2 * covDiagCoeff G₂ k| :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ cylinderBound b₀ * 2⁻¹ * (√S₂ * (M_ang * N ^ 2)) :=
          mul_le_mul_of_nonneg_left hsum_le (by
            have hcb := (covWeight_bounds (lam := lam) hb₀ 0).2
            simp only [covWeight, ↓reduceIte] at hcb
            positivity)
      _ = C_cov * N ^ 2 := by unfold C_cov; ring
  have hs_abs : Summable (fun k => |covTerm lam b₀ (covAngle lam (kernelMul lam (symFeature lam α))) k|) :=
    summable_of_sum_le (fun _ => abs_nonneg _) hfin_bound
  have hs : Summable (covTerm lam b₀ (covAngle lam (kernelMul lam (symFeature lam α)))) :=
    Summable.of_abs hs_abs
  refine ⟨hs, ?_⟩
  rw [covFunctional]
  calc |∑' k, covTerm lam b₀ (covAngle lam (kernelMul lam (symFeature lam α))) k|
      ≤ ∑' k, |covTerm lam b₀ (covAngle lam (kernelMul lam (symFeature lam α))) k| := by
        rw [← Real.norm_eq_abs]
        exact norm_tsum_le_tsum_norm hs_abs
    _ ≤ C_cov * N ^ 2 := Real.tsum_le_of_sum_le (fun _ => abs_nonneg _) hfin_bound

#print axioms covWeight
#print axioms covDiagCoeff
#print axioms covTerm
#print axioms covFunctional
#print axioms covAngle
#print axioms kernelMul
#print axioms covWeight_bounds
#print axioms basis2D_inner
#print axioms finite_bessel_2d
#print axioms ibp_twice_cos
#print axioms cov_feature_bound
end SixBirdsBH.Replica.Gravitational.WallInverse