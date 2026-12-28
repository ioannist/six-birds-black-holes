import SixBirdsBH.Replica.Gravitational.SoftClockWinding

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.SoftClock
open Matrix Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Matrix BigOperators Matrix.Norms.L2Operator
set_option maxHeartbeats 1500000

open Real

variable {l b₀ : ℝ} {D : ℕ}

def envelope (l b₀ : ℝ) :=
  l * √(partitionCost b₀) / scale l * imageCost b₀ * l * inverseCost l
def rate (l b₀ : ℝ) (n : ℕ) :=
  envelope l b₀ * (n+1:ℝ) * exp (-(3*l/2)*(n+1:ℝ))

theorem envelope_nn (h : 0 < l) (hb₀ : 0 < b₀) : 0 ≤ envelope l b₀ := by
  have := scale_pos h
  have := imageCost_nn hb₀
  have := inverse_nn l
  unfold envelope
  positivity

theorem prices (h : 0 < l) (hb₀ : 0 < b₀) (n : ℕ) :
    0 ≤ rate l b₀ n ∧
    rate l b₀ n ≤ envelope l b₀ * (n+1:ℝ) * exp (-(3*l/2)*(n+1:ℝ)) := by
  have := envelope_nn h hb₀
  exact ⟨by unfold rate; positivity,le_rfl⟩

theorem winding_price (h : 0 < l) (hb₀ : 0 < b₀) (n : ℕ) (z : Fin D → ℝ)
    (hz : ∀ i, |z i / bohrRawRadius l| ≤ 1) (A : Matrix (Fin D) (Fin D) ℂ) :
    ‖bohrWindingSchur (winding l b₀ n z) A‖ ≤ rate l b₀ n * ‖A‖ := by
  let b := lengthAt l n
  let k := fun i => effective l (z i)
  let Z := bohrWindingSchur (fun i j => reciprocal l (z i) (z j)) A
  have he : bohrWindingSchur (winding l b₀ n z) A =
      (prefactor l b₀ b : ℂ) • bohrWindingSchur (fun i j => kernel b (images b) (k i) (k j)) Z := by
    ext i j
    simp only [winding,k,b,Z,bohrWindingSchur,smul_apply,smul_eq_mul,clip_eq h (hz _),
      Complex.ofReal_mul,mul_assoc]
  rw [he,norm_smul,Complex.norm_real,Real.norm_eq_abs]

  by_cases hb : b₀ ≤ b
  · have hb' := hb₀.trans_le hb
    have hu := kernel_schur hb'.le (images_meas hb')
      (fun d _ => (image_prices hb₀ hb d).2) k Z
    have he' := mul_le_mul_of_nonneg_left (inverse_schur h z hz A)
      (show 0 ≤ imageCost b₀ * exp (-2*b) * b by
        have := imageCost_nn hb₀
        positivity)
    have hm := mul_le_mul (prefactor_bound h hb₀ hb) (hu.trans he') (norm_nonneg _)
      (by have := scale_pos h; positivity)
    refine hm.trans_eq ?_
    have hexp : exp (-(3*l/2)*(n+1:ℝ)) = exp (b/2) * exp (-2*b) := by
      rw [← exp_add]
      unfold b lengthAt
      congr 1
      ring
    rw [rate,envelope,hexp]
    unfold b lengthAt
    ring
  · rw [prefactor,if_neg hb,abs_zero,zero_mul]
    exact mul_nonneg (prices h hb₀ n).1 (norm_nonneg _)

#print axioms envelope_nn
#print axioms prices
#print axioms winding_price
end SixBirdsBH.Replica.Gravitational.SoftClock
