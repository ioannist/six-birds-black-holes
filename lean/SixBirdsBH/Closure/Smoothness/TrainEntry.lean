import SixBirdsBH.Closure.Smoothness.TrainSpacing
import SixBirdsBH.Closure.Smoothness.TrainScale

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.CompactReader
open Filter Set Real Matrix
open scoped Topology BigOperators
set_option maxHeartbeats 1200000

namespace Grid
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {A l u r δ c K : ℝ} (g : Grid A l u r δ)

/-- Bounds from the stationary packet inner product, one per pair.
The zero Fourier difference is charged to the diagonal alone. -/
def Entries (v : g.Keys → E) (c K : ℝ) :=
  ∀ i j, |inner ℝ (v i) (v j)| ≤
    (if j = i then 5/4 else 0)+g.side c K i j + K*δ^2

theorem row (v : g.Keys → E) (h : g.Entries v c K) (hc : 0 ≤ c) (hk : 0 ≤ K) (i : g.Keys) :
    (∑ j, |inner ℝ (v i) (v j)|) ≤
      5/4 + (c*zeta+K*((u+1)*r)) + K*((A+1)*(u+1))*δ := by
  refine le_trans (Finset.sum_le_sum (s:=Finset.univ) (fun j _ => h i j)) ?_
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib]
  apply add_le_add
  · apply add_le_add _ (g.side_cost hc hk i)
    simp
  · rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    linarith [mul_le_mul_of_nonneg_right g.size.2 (mul_nonneg hk g.pitch.le)]

theorem installed {A l u : ℝ} (hc : 0 ≤ c) (hz : c*zeta ≤ 1/4) (hk : 0 ≤ K) :
    ∀ᶠ a : ℝ in 𝓝[>] 0,
    ∀ (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
      (g : Grid A l u (radius a) (CompactReader.pitch a)) (v : g.Keys → V), g.Entries v c K → Gram v := by
  have h : Tendsto radius (𝓝[>] 0) (𝓝 0) := by
    have ht := (Real.continuous_rpow_const
      (by norm_num [FourDReadouts.k13GammaTr] : 0 ≤ FourDReadouts.k13GammaTr)).continuousAt
      (x:=(0:ℝ))
    have h' := ht.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
    simpa only [radius,Real.zero_rpow
      (by norm_num [FourDReadouts.k13GammaTr] : FourDReadouts.k13GammaTr ≠ 0)] using h'
  have he := ((h.const_mul (u+1)).const_mul K).add
    (CompactReader.small.const_mul (K*((A+1)*(u+1))))
  simp only [mul_zero,add_zero] at he
  filter_upwards [he.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))] with a ha
  intro V _ _ g v hv i
  exact (g.row v hv hc hk i).trans (by linarith)

end Grid

#print axioms Grid.row
#print axioms Grid.installed
end SixBirdsBH.Closure.Smoothness.CompactReader
