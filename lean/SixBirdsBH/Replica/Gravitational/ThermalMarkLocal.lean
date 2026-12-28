import SixBirdsBH.Replica.Gravitational.ThermalMarkOrdered

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.ThermalMark
open SixBirdsBH.Access.ThermalCoolingHeralded SixBirdsQGGR SixBirdsBH.Replica.Scrambling Filter MeasureTheory Real
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology InnerProductSpace Kronecker ENNReal NNReal
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1300000
open scoped ComplexConjugate
variable {μ t T δ ε : ℝ} {D n : ℕ}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

namespace Ordered
variable {κ : ℝ} {c : Cell H} (o : Ordered κ μ c) {x y : H}
include o

theorem birth (hs : Cheap μ) (h : Level κ μ 1) (hm : 0 < μ) (D : ℕ) :
    c.Birth D ((D+1)*2*rate μ) := by
  intro i hi u hu
  have hp := rate_pos μ
  by_cases hn : i = 0
  · subst i
    rw [o.first _ hu,sub_self,norm_zero]
    positivity
  have hv := (o.fresh i (Nat.pos_of_ne_zero hn) u hu).bound (by positivity)
    (show 0 ≤ 2*(rate μ)^2 by positivity) (fun _ hz => fresh_price hm hs h hz)
  refine le_of_sq_le_sq (hv.trans ?_) (by positivity)
  have he : (((i+1:ℕ):ℝ)) ≤ ((D:ℝ)+1) := by push_cast;gcongr
  have hd : (2:ℝ)*((i+1:ℕ):ℝ) ≤ ((D+1)*2:ℝ)^2 := by nlinarith [Nat.cast_nonneg (α := ℝ) D]
  nlinarith [mul_le_mul_of_nonneg_right hd (sq_nonneg (rate μ*‖u‖))]
end Ordered

namespace Cell
variable {κ : ℝ} (f : ℝ → Cell H)
theorem ready (hk : 0 < κ) (ho : ∀ᶠ μ in atTop, Nonempty (Ordered κ μ (f μ))) :
    (path f).Ready := by
  apply path_ready
  · intro d ε he
    have ht : Tendsto (fun μ => (d:ℝ)*(4*rate μ)) atTop (𝓝 0) := by
      simpa using (rate_zero.const_mul 4).const_mul (d:ℝ)
    filter_upwards [ho,cheap,level hk zero_lt_one,level hk (half_pos he),
      ht.eventually (gt_mem_nhds (half_pos he))] with μ ⟨o⟩ hh h₁ h₂ h₃
    intro i hi u hu
    apply (o.shift hh h₁ (half_pos he).le h₂ hu).trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    change (d:ℝ)*(4*rate μ) < ε/2 at h₃
    linarith [mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi : (i:ℝ) ≤ d)
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) (rate_pos μ).le)]
  · intro d ε he
    have ht : Tendsto (fun μ => ((d:ℝ)+1)*2*rate μ) atTop (𝓝 0) := by
      simpa using rate_zero.const_mul (((d:ℝ)+1)*2)
    filter_upwards [ho,cheap,level hk zero_lt_one,eventually_gt_atTop (0:ℝ),
      ht.eventually (gt_mem_nhds he)] with μ ⟨o⟩ hh h₁ h₂ h₃
    intro i hi u hu
    exact (o.birth hh h₁ h₂ d i hi u hu).trans (mul_le_mul_of_nonneg_right
      (le_of_lt h₃) (norm_nonneg _))
end Cell

#print axioms Ordered.birth
#print axioms Cell.ready
end SixBirdsBH.Replica.Gravitational.ThermalMark
