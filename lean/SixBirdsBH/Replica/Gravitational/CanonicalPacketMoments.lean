import SixBirdsBH.Replica.Gravitational.CanonicalPacketFrame
import SixBirdsBH.Replica.Gravitational.EulerRayJets
import Mathlib.Algebra.Order.Chebyshev

/-! The transfer from two real packet Laplace bounds to the two eighth-moment
inputs of the canonical receiver. -/
noncomputable section
open MeasureTheory

namespace SixBirdsBH.Replica.Gravitational.CanonicalPacketMoments

open EulerRayJets
open EulerGaussianReceiver CanonicalPacketFrame
local instance : MeasurableSpace Physical := borel _

private theorem eighth_le_two_exponentials {ρ : ℝ} (hρ : 0 < ρ) (x : ℝ) :
    |x|^8 ≤ ((8 : ℕ).factorial : ℝ)/ρ^8 * (Real.exp (ρ*x) + Real.exp (-ρ*x)) := by
  have hp := Real.pow_div_factorial_le_exp (x := ρ*|x|) (show 0 ≤ ρ*|x| by positivity) 8
  rw [mul_pow, div_le_iff₀ (by positivity : 0 < ((8 : ℕ).factorial : ℝ))] at hp
  have h : |x|^8 ≤ Real.exp (ρ*|x|)*((8 : ℕ).factorial : ℝ)/ρ^8 :=
    (le_div_iff₀ (pow_pos hρ 8)).mpr (by simpa only [mul_comm (ρ^8)] using hp)
  apply h.trans
  rw [show Real.exp (ρ*|x|)*((8 : ℕ).factorial : ℝ)/ρ^8 =
      ((8 : ℕ).factorial : ℝ)/ρ^8 * Real.exp (ρ*|x|) by ring]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
    exact le_add_of_nonneg_right (Real.exp_nonneg _)
  · rw [abs_of_nonpos hx, mul_neg, neg_mul]
    exact le_add_of_nonneg_left (Real.exp_nonneg _)

private theorem abs_pow_eight (x : ℝ) : |x|^8 = x^8 :=
  (show Even (8 : ℕ) by decide).pow_abs x

/-- A fixed real tilt radius suffices for the centered eighth moment. The
normalization shift is paid on the same weights that enter the receiver. -/
theorem packet_eighth_from_centered_laplace {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (r : Ω → R) (hr : ∀ i, Measurable (fun ω => r ω i))
    {κ ρ B U : ℝ} (hκ : 0 < κ) (hρ : 0 < ρ)
    (hmean : ∀ i, |κ*((∫ ω, r ω i ∂μ)-1)| ≤ U)
    (hi : ∀ i, ∀ s ∈ ({-1,1} : Set ℝ),
      Integrable (fun ω => Real.exp (s*ρ*κ*(r ω i-∫ ω', r ω' i ∂μ))) μ)
    (hmgf : ∀ i, ∀ s ∈ ({-1,1} : Set ℝ),
      (∫ ω, Real.exp (s*ρ*κ*(r ω i-∫ ω', r ω' i ∂μ)) ∂μ) ≤ Real.exp B) :
    let M₈ := (8 : ℝ)^8 * (((8 : ℕ).factorial : ℝ)/ρ^8) * (2*Real.exp (B+ρ*U))
    Integrable (fun ω => radius (r ω-1)^8) μ ∧
      (∫ ω, radius (r ω-1)^8 ∂μ) ≤ M₈ * κ^(-8 : ℤ) ∧
    Integrable (fun ω => ∑ i, (r ω i-1)^8) μ ∧
      (∫ ω, ∑ i, (r ω i-1)^8 ∂μ) ≤ M₈ * κ^(-8 : ℤ) := by
  let Δ (ω : Ω) (i : Row) := r ω i-1
  let K := ((8 : ℕ).factorial : ℝ)/ρ^8
  let M := K*(2*Real.exp (B+ρ*U))
  have hΔ (i : Row) : Measurable (fun ω => Δ ω i) := (hr i).sub_const 1
  have hExp (i : Row) (s : ℝ) (hs : s ∈ ({-1,1} : Set ℝ)) :
      Integrable (fun ω => Real.exp (s*ρ*κ*Δ ω i)) μ ∧
      (∫ ω, Real.exp (s*ρ*κ*Δ ω i) ∂μ) ≤ Real.exp (B+ρ*U) := by
    let c := ∫ ω, r ω i ∂μ
    have hc : s*ρ*κ*(c-1) ≤ ρ*U := by
      have h := hmean i
      change |κ*(c-1)| ≤ U at h
      have h₀ : s * (κ*(c-1)) ≤ U := by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
        rcases hs with rfl | rfl
        · rw [neg_one_mul]
          exact (neg_le_abs _).trans h
        · rw [one_mul]
          exact (le_abs_self _).trans h
      convert mul_le_mul_of_nonneg_left h₀ hρ.le using 1
      ring
    have he (ω : Ω) : Real.exp (s*ρ*κ*Δ ω i) =
        Real.exp (s*ρ*κ*(c-1))*Real.exp (s*ρ*κ*(r ω i-c)) := by
      rw [← Real.exp_add]
      congr 1
      dsimp [Δ]
      ring
    simp_rw [he]
    refine ⟨(hi i s hs).const_mul _, ?_⟩
    rw [integral_const_mul, Real.exp_add, mul_comm (Real.exp B)]
    exact (mul_le_mul_of_nonneg_left (hmgf i s hs) (Real.exp_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hc) (Real.exp_nonneg _))
  have hCoord (i : Row) : Integrable (fun ω => (Δ ω i)^8) μ ∧
      (∫ ω, (Δ ω i)^8 ∂μ) ≤ M*κ^(-8 : ℤ) := by
    have hpos := hExp i 1 (by simp)
    have hneg := hExp i (-1) (by simp)
    simp only [one_mul, neg_one_mul] at hpos hneg
    have hDominates (ω : Ω) : (Δ ω i)^8 ≤
        (K*κ^(-8 : ℤ))*(Real.exp (ρ*κ*Δ ω i)+Real.exp (-(ρ*κ*Δ ω i))) := by
      have h := eighth_le_two_exponentials hρ (κ*Δ ω i)
      rw [abs_pow_eight, mul_pow] at h
      calc
        _ ≤ K*(Real.exp (ρ*(κ*Δ ω i))+Real.exp (-ρ*(κ*Δ ω i)))/κ^8 :=
          (le_div_iff₀ (pow_pos hκ 8)).mpr (by simpa only [K,mul_comm (κ^8)] using h)
        _ = _ := by
          rw [← mul_assoc ρ κ (Δ ω i), zpow_neg, zpow_ofNat, div_eq_mul_inv]
          rw [show -ρ*(κ*Δ ω i) = -(ρ*κ*Δ ω i) by rw [neg_mul,mul_assoc]]
          ac_rfl
    have hneg' : Integrable (fun ω => Real.exp (-(ρ*κ*Δ ω i))) μ := by
      simpa only [neg_mul] using hneg.1
    have hUpper := (hpos.1.add hneg').const_mul (K*κ^(-8 : ℤ))
    have hI : Integrable (fun ω => (Δ ω i)^8) μ := hUpper.mono'
      ((hΔ i).pow_const 8).aestronglyMeasurable (ae_of_all _ fun ω => by
        rw [Real.norm_of_nonneg (by positivity)]
        exact hDominates ω)
    refine ⟨hI,(integral_mono hI hUpper hDominates).trans ?_⟩
    rw [integral_const_mul]
    change K*κ^(-8 : ℤ)*(∫ ω, Real.exp (ρ*κ*Δ ω i) + Real.exp (-(ρ*κ*Δ ω i)) ∂μ) ≤ _
    rw [integral_add hpos.1 hneg']
    have hn' : (∫ ω, Real.exp (-(ρ*κ*Δ ω i)) ∂μ) ≤ Real.exp (B+ρ*U) := by
      simpa only [neg_mul] using hneg.2
    have hh := mul_le_mul_of_nonneg_left (add_le_add hpos.2 hn')
      (show 0 ≤ K*κ^(-8 : ℤ) by unfold K; positivity)
    convert hh using 1
    unfold M
    ring
  have hS : Integrable (fun ω => ∑ i, (Δ ω i)^8) μ :=
    integrable_finset_sum _ (fun i _ => (hCoord i).1)
  have hJ (ω : Ω) : radius (Δ ω)^8 ≤ (8 : ℝ)^7 * ∑ i, (Δ ω i)^8 := by
    simpa [radius,abs_pow_eight] using
      (pow_sum_le_card_mul_sum_pow (s:=Finset.univ) (f:=fun i => |Δ ω i|)
        (fun i _ => abs_nonneg _) 7)
  have hRad : Integrable (fun ω => radius (Δ ω)^8) μ := (hS.const_mul _).mono'
    ((Finset.measurable_sum _ fun i _ => (hΔ i).abs).pow_const 8).aestronglyMeasurable
    (ae_of_all _ fun ω => by rw [Real.norm_of_nonneg (by positivity)]; exact hJ ω)
  have hBoundS : (∫ ω, ∑ i, (Δ ω i)^8 ∂μ) ≤ 8*M*κ^(-8 : ℤ) := by
    rw [integral_finset_sum _ (fun i _ => (hCoord i).1)]
    calc
      _ ≤ ∑ _i : Row, M*κ^(-8 : ℤ) := Finset.sum_le_sum (fun i _ => (hCoord i).2)
      _ = _ := by simp [nsmul_eq_mul]; ring
  change Integrable (fun ω => radius (Δ ω)^8) μ ∧ _ ∧
    Integrable (fun ω => ∑ i, (Δ ω i)^8) μ ∧ _
  refine ⟨hRad,?_,hS,?_⟩
  · refine (integral_mono hRad (hS.const_mul _) hJ).trans ?_
    rw [integral_const_mul]
    convert mul_le_mul_of_nonneg_left hBoundS (by positivity : 0 ≤ (8 : ℝ)^7) using 1
    unfold M K
    ring
  · refine hBoundS.trans ?_
    have hconst : (8 : ℝ)*M ≤ 8^8*M := by
      exact mul_le_mul_of_nonneg_right (by norm_num) (by unfold M K; positivity)
    convert mul_le_mul_of_nonneg_right hconst (zpow_nonneg hκ.le _) using 1
    unfold M K
    ring

/-- This version of the OWN receiver consumes the normalized weights of the
canonical spectrum directly. The same incoming law supplies the Laplace
bounds and the three low-order tensors. -/
theorem canonical_euler_from_packet_laplace {g T ρ : ℝ}
    (hg : 0 < g) (hT : 20*g < T) (hρ : 0 < ρ) (Φ : Physical → ℝ)
    (hm : Measurable Φ) (hb : ∀ X, |Φ X| ≤ 1) (m : R) (S : Row → Row → ℝ)
    (B U c1 c2 c3 : ℝ) (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) (hc3 : 0 ≤ c3) :
    let N := numerator g T Φ
    let D := denominator g T
    ∃ K C : ℝ, ∀ κ ≥ K, ∀ (μ : Measure Spectrum) [IsProbabilityMeasure μ],
      let r (w : Spectrum) := weights (N := 8) κ w
      let Δ (w : Spectrum) := r w-1
      (∀ i, |κ*((∫ w, r w i ∂μ)-1)| ≤ U) →
      (∀ i, ∀ s ∈ ({-1,1} : Set ℝ),
        Integrable (fun w => Real.exp (s*ρ*κ*(r w i-∫ v, r v i ∂μ))) μ) →
      (∀ i, ∀ s ∈ ({-1,1} : Set ℝ),
        (∫ w, Real.exp (s*ρ*κ*(r w i-∫ v, r v i ∂μ)) ∂μ) ≤ Real.exp B) →
      (∀ i, |(∫ w, Δ w i ∂μ) - κ^(-2:ℤ)*m i| ≤ c1*κ^(-4:ℤ)) →
      (∀ i j, |(∫ w, (Δ w i - ∫ z, Δ z i ∂μ)*(Δ w j - ∫ z, Δ z j ∂μ) ∂μ)
        - κ^(-2:ℤ)*S i j| ≤ c2*κ^(-4:ℤ)) →
      (∀ i j k, |∫ w, (Δ w i - ∫ z, Δ z i ∂μ)*(Δ w j - ∫ z, Δ z j ∂μ)*
        (Δ w k - ∫ z, Δ z k ∂μ) ∂μ| ≤ c3*κ^(-4:ℤ)) →
      D 1 / 2 ≤ ∫ w, D (r w) ∂μ ∧
      |(∫ w, N (r w) ∂μ)/(∫ w, D (r w) ∂μ) - N 1 / D 1 -
        κ^(-2:ℤ)*eulerCoefficient N D m S| ≤ C * κ^(-4:ℤ) := by
  intro N D
  let M₈ := (8 : ℝ)^8 * (((8 : ℕ).factorial : ℝ)/ρ^8) * (2*Real.exp (B+ρ*U))
  have hM₈ : 0 ≤ M₈ := by unfold M₈; positivity
  obtain ⟨K,C,hreturn⟩ := physical_euler_return (W := Spectrum) hg hT Φ hm hb m S M₈ c1 c2 c3 hM₈ hc1 hc2 hc3
  refine ⟨max 1 K,C,?_⟩
  intro κ hκ μ _ r Δ hMean hInt hMgf h1 h2 h3
  have hκp : 0 < κ := zero_lt_one.trans_le ((le_max_left 1 K).trans hκ)
  have hr (i : Row) : Measurable (fun w => r w i) := weights_measurable κ i
  have hΔ : Measurable Δ := measurable_pi_lambda _ fun i => (hr i).sub_const 1
  obtain ⟨hRad,h8,_,_⟩ := packet_eighth_from_centered_laplace μ r hr hκp hρ hMean hInt hMgf
  have hre (w : Spectrum) : (1 : R)+Δ w = r w := by
    ext i
    simp [Δ]
  simpa only [hre] using hreturn κ ((le_max_right 1 K).trans hκ) μ Δ hΔ hRad h8 h1 h2 h3

#print axioms packet_eighth_from_centered_laplace
#print axioms canonical_euler_from_packet_laplace

end SixBirdsBH.Replica.Gravitational.CanonicalPacketMoments
