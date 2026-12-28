import SixBirdsBH.Singularity.MatchedSourcePowers

noncomputable section
namespace SixBirdsBH.Singularity.MatchedSource
open scoped Matrix BigOperators Topology
open MatchedHistory MatchedHistoryCoframeAndStock Filter Set
set_option maxHeartbeats 1300000

namespace Ingress
namespace Size
variable {s : Size} {ρ B H u i o m χ M T : ℝ}

/-- The inner derivative comes from the positive stock rate,
the outer from the differentiated Weyl expansion. -/
structure Rates (s : Size) (ρ B H i o m χ : ℝ) : Prop where
  lapse : 0 < B
  debit : B⁻¹-1 ≤ s.L/(ρ*ρ^s.k)
  incoming : H ∈ Icc 0 s.Q
  inner : H+s.σ*H/ρ^s.k ≤ i
  weyl : 0 < H → H+s.ν/ρ-s.L/ρ^2 ≤ o
  off : H = 0 → 0 ≤ o
  chi : χ ∈ Icc 0 1
  glued : m = (1-χ)*i+χ*o

namespace Rates
variable (q : Rates s ρ B H i o m χ)
include q

theorem cost : H/B ≤ H + H*s.L/(ρ*ρ^s.k) := by
  have hc := mul_le_mul_of_nonneg_left q.debit q.incoming.1
  simp only [div_eq_mul_inv] at hc ⊢
  linarith only [hc]

theorem inside (h : s.Ready ρ) : H/B ≤ i := by
  have hp : 0 < ρ := by linarith [h.1]
  have hk := Real.rpow_pos_of_pos hp s.k
  refine q.cost.trans ((add_le_add le_rfl ?_).trans q.inner)
  field_simp
  linarith only [mul_le_mul_of_nonneg_left h.2.1 q.incoming.1]

theorem outside (h : s.Ready ρ) : H/B ≤ o := by
  rcases q.incoming.1.eq_or_lt with hz|hh
  · simpa only [hz.symm,zero_div] using q.off hz.symm
  have hp : 0 < ρ := by linarith [h.1]
  have hk := Real.rpow_pos_of_pos hp s.k
  have hl : s.L/ρ^2 ≤ s.ν/(2*ρ) := by
    field_simp
    linarith only [h.2.2.1]
  have hq : H*s.L/(ρ*ρ^s.k) ≤ s.ν/(2*ρ) := by
    field_simp
    linarith only [h.2.2.2.1,mul_le_mul_of_nonneg_right q.incoming.2 s.bound.le]
  rw [show s.ν/(2*ρ) = s.ν/ρ/2 by ring] at hl hq
  linarith only [q.cost,hl,hq,q.weyl hh]

theorem paid (h : s.Ready ρ) : H ≤ B*m := by
  rw [mul_comm,← div_le_iff₀ q.lapse,q.glued]
  have hl := mul_le_mul_of_nonneg_left (q.inside h) (sub_nonneg.mpr q.chi.2)
  have hr := mul_le_mul_of_nonneg_left (q.outside h) q.chi.1
  linarith only [hl,hr]

end Rates
end Size
end Ingress

#print axioms Ingress.Size.Rates.cost
#print axioms Ingress.Size.Rates.inside
#print axioms Ingress.Size.Rates.outside
#print axioms Ingress.Size.Rates.paid
end SixBirdsBH.Singularity.MatchedSource
