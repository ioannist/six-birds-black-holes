import SixBirdsBH.Singularity.RetirementShield
import SixBirdsBH.Singularity.RetirementBondi
import SixBirdsBH.Singularity.MatchedHistoryAssembly

noncomputable section
namespace SixBirdsBH.Singularity.Retirement
open scoped Topology
open Filter Set MeasureTheory
set_option maxHeartbeats 1100000

open MatchedHistory MatchedHistoryCoframeAndStock
namespace Frozen
variable (p : Frozen) {r : ℝ}
theorem ricci :
    ∀ᶠ r in atTop, ∀ R > r, ∀ χ loss : ℝ → ℝ,
      ∀ M > 0, ∀ D C Cr : ℝ, ∀ w : Clock, ∀ u ≤ w.early, ∀ δ ≥ (0:ℝ),
        let N := p.shield R χ loss
        let K := warpedRicRR r D (N r) (deriv N r) C Cr
        K = 2*deriv N r/(r*N r) ∧ 0 < K ∧ 0 < K/M^2 ∧
        Tendsto (fun u₁ => ∫ t in u₁..u, w.ε/t^2) atBot (𝓝 (w.ε/(-u))) ∧
        0 < w.ε/(2*w.U+δ)^2 ∧ w.ε/(2*w.U+δ)^2 ≤ w.ε/(4*w.U^2) ∧
        w.ε/(4*w.U^2) < w.ε/w.U^2 ∧ w.ε/w.U^2 < w.ε/(w.U/4)^2 := by
  filter_upwards [p.shared,p.slope_bound] with r hr hs
  intro R hR χ loss M hM D C Cr w u hu δ hδ N K
  obtain ⟨hp,hn,_,hv⟩ := hr R hR χ loss
  have hw : u < 0 := by unfold Clock.early at hu; linarith [w.start]
  have h := matched_stock_collar_positive_ricci_and_early_schedule
    r M D (N r) (deriv N r) C Cr (p.mass r) hp hM hn
    p.a p.charge p.k (2*p.k) p.lapse p.charge_pos (by linarith [p.small.1])
    hs.2.2.2 (hs.2.2.1.trans_eq hv.symm)
    w.ε u w.U δ w.loss hw w.start hδ
  exact ⟨h.1.2.2.2.2.1,h.2.1.2.2.1,h.2.1.2.2.2,h.2.2.1.2,
    h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1,h.2.2.2.2.2.2.1⟩

end Frozen

#print axioms Frozen.ricci
end SixBirdsBH.Singularity.Retirement
