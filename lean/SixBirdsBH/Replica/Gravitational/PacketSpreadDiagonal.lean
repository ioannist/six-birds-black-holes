import SixBirdsBH.Replica.Gravitational.PacketSpreadScale
import SixBirdsBH.Replica.Gravitational.PacketSpreadSource

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.PacketSpread
open Matrix MeasureTheory Set Filter
open scoped ENNReal Topology Matrix BigOperators
set_option maxHeartbeats 1300000

open CanonicalPacketFrame EulerRayJets

variable {κ : ℝ} {μ : Measure Spectrum} [IsProbabilityMeasure μ] {i : Row} {d : ℕ → Gas}

theorem scalar_inputs (hk : 1 ≤ κ) (h : Weak d i μ (fun w => packet w i))
    {c₁ c₂ m S : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) :
    let r (w : Spectrum) := weights κ w i
    let Δ (w : Spectrum) := r w-1
    |(∫ w, Δ w ∂μ) - κ^(-2:ℤ)*m| ≤ c₁*κ^(-4:ℤ) →
    |(∫ w, (Δ w - ∫ z, Δ z ∂μ)*(Δ w - ∫ z, Δ z ∂μ) ∂μ)
      - κ^(-2:ℤ)*S| ≤ c₂*κ^(-4:ℤ) →
    |κ*((∫ w, r w ∂μ)-1)| ≤ |m| + c₁ ∧
    ∀ s ∈ ({-1,1} : Set ℝ),
      Integrable (fun w => Real.exp (s*radius*κ*(r w-∫ v, r v ∂μ))) μ ∧
      (∫ w, Real.exp (s*radius*κ*(r w-∫ v, r v ∂μ)) ∂μ) ≤
        Real.exp (radius^2*(|S|+c₂)) := by
  intro r Δ h1 h2
  have hk0 := zero_lt_one.trans_le hk
  have hi : Integrable r μ := by
    unfold r
    simp_rw [packet_down κ]
    exact h.mean.const_mul _
  have hav : (∫ w, Δ w ∂μ) = (∫ w, r w ∂μ)-1 := by
    rw [show Δ = fun w => r w-1 from rfl,integral_sub hi (integrable_const _),
      integral_const,probReal_univ,one_smul]
  constructor
  · rw [← hav]
    exact price hk hc₁ hk0.le (by nlinarith) h1

  intro s hs
  have he (w) : centered μ (fun y => packet y i) w = κ*(r w - ∫ v, r v ∂μ) := by
    unfold centered r
    simp_rw [packet_scale hk0]
    rw [integral_const_mul,mul_sub]
  have hv : var μ (fun y => packet y i) ≤ |S|+c₂ := by
    have hh (w) : (centered μ (fun y => packet y i) w)^2 =
        κ^2*((Δ w - ∫ z, Δ z ∂μ)*(Δ w - ∫ z, Δ z ∂μ)) := by
      rw [he,hav]
      unfold Δ
      ring
    unfold var
    simp_rw [hh]
    rw [integral_const_mul]
    exact (le_abs_self _).trans (price hk hc₂ (sq_nonneg _) le_rfl h2)
  have he' (w) : s*radius*κ*(r w-∫ v, r v ∂μ) =
      s*radius*centered μ (fun y => packet y i) w := by rw [he,mul_assoc]
  simp_rw [he']
  obtain ⟨hit,hb⟩ := h.tilt (radius_ok hs)
  refine ⟨hit,hb.trans (Real.exp_le_exp.mpr ?_)⟩
  have hs2 : s^2=1 := by simp only [mem_insert_iff,mem_singleton_iff] at hs; rcases hs with rfl|rfl <;> norm_num
  rw [mul_pow,hs2,one_mul]
  exact mul_le_mul_of_nonneg_left hv (sq_nonneg _)

#print axioms scalar_inputs
end SixBirdsBH.Replica.Gravitational.PacketSpread
