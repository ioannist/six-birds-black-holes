import SixBirdsBH.Singularity.FormationStock

noncomputable section
namespace SixBirdsBH.Singularity.Formation
open scoped NNReal Topology
open Filter Set
set_option maxHeartbeats 1300000

namespace Plant
namespace Stock
variable {p : Plant} {c K t r d : ℝ} (s : Stock p)
def Ready (f : Family p) (c K : ℝ) : Prop :=
  0 < c ∧ c < K ∧ (p.b : ℝ)*c*6 < s.d₂-s.d₁ ∧
  Budget s.d₂ (2*p.L^2) p.L p.l p.b p.total (1/4) p.stock f.J c K p.a

include s
theorem interval (f : Family p) (h : s.Ready f c K) (hd : d ∈ p.trials c K) :
    d ∈ Icc (0:ℝ) 1 := by
  rcases hd with hd|hd
  · exact ⟨(mul_pos h.1 h.2.2.2.1).le.trans hd.1,
      hd.2.trans (h.2.2.2.2.1.trans (by norm_num))⟩
  · exact (show d = 1 from hd).symm ▸ right_mem_Icc.mpr zero_le_one

def setting (b : Blend p) (f : Family p) (g : Front p) (h : s.Ready f c K) :
    Setting p c K := by
  have H := h
  obtain ⟨hc,ho,hs,ha,hk,hd,hl,hr,hu,hv,_,_⟩ := h
  refine ⟨s.d₁,s.d₂,1/4,2*p.L^2,ha,hc,ho,hk,hd,s.low,s.lapse,s.width,hs,hl,
    s.past,hr,hu,s.profile,s.exactBand,s.constant,s.settled,?_,?_,?_,?_,?_,hv⟩
  · exact fun _ ht _ hρ =>
      (s.charges b f g ha (right_mem_Icc.mpr (show (0:ℝ) ≤ 1 by norm_num)) ht hρ).1
  · exact fun _ hδ _ ht _ hρ => (s.charges b f g ha (s.interval f H hδ) ht hρ).2.1
  · intro δ hδ t ht r hρ hh
    have hr' := hρ.1
    have hb := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr' hh 2) hr'
    linarith only [hb,(s.charges b f g ha (s.interval f H hδ) ht hρ).2.2.1]
  · intro δ hδ t ht r hρ _ hh
    have hr' := hρ.1
    have hb := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr' hh 2) hr'
    linarith only [hb,(s.charges b f g ha (s.interval f H hδ) ht hρ).2.2.1,hr']
  · intro δ hδ t ht r hρ hh
    linarith only [s.tiny,hh,(b.limits hρ.1).2.2.1,
      (s.charges b f g ha (s.interval f H hδ) ht hρ).2.2.2]

end Stock
end Plant

#print axioms Plant.Stock.interval
#print axioms Plant.Stock.setting
end SixBirdsBH.Singularity.Formation
