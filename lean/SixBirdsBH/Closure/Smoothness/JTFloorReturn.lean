import SixBirdsBH.Closure.Smoothness.JTFloorCoefficient
import SixBirdsBH.Closure.Smoothness.JTFixedMember

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.JTCollector
open scoped Matrix Kronecker Matrix.Norms.L2Operator InnerProductSpace
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Replica.Scrambling
open SixBirdsBH.Access SixBirdsBH.Recovery
open Filter
open scoped Topology
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1300000
variable {F R J : Type} [Fintype F] [DecidableEq F] [Fintype R] [DecidableEq R]
    [Fintype J] [DecidableEq J] {n m : ℕ} {d η τ t r : ℝ}
open ProtectedSlots OccupiedNativeInlet OccupiedBank OccupiedContact
open OccupiedRecordReturn ProtectedRecovery CompletedFlaggedBell
open NormalRecordPrices NormalRecordExtension NormalRecordRestriction
open SixBirdsBH.Closure.Approximate.SelectedEarlyEstimate
open ProtectedChartReturn HeldDiary
variable {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
open PhysicalRealizationGeometry
open Real
namespace Floor

open FinitePlan Retirement

/-- At fixed species count, start with the actual Green/weighted
CAR estimate and the reference solution's native comparison.
W is its native G-weighted energy and E its unweighted energy. -/
theorem apply_source {j : ℕ} {C ℓ H β v t E W X J z κ Δ V Φ : ℝ}
    (hκ : 0 < κ) (ht : t ∈ Set.Ioo (-π/2) (π/2))
    (hl : 0 < ℓ) (he : ℓ < π) (hv : 0 < v)
    (hb : (j:ℝ) = β*(24*π)) (hc : C = β*c₀ ℓ) (hC : 0 < C)
    (bound : H ≤ ns j C ℓ + (3/400)*j)
    (ham : H = C*z^2+C*v^2+J^2/(4*C)+π*β*v+X+v*E)
    (native : 0 ≤ W+alpha t*E)
    (estimate : κ * (β + (C*v+β*(integral t-alpha t*π)-4*π^2*β*alpha t/(span t+ℓ*v)
        -alpha t/v*X+W)/cos t - Δ/2 - V) ≤ Φ) :
    κ*((j/(24*π))*coefficient t ℓ v-Δ/2-V) ≤ Φ := by
  have hp := Real.cos_pos_of_mem_Ioo (x:=t) ⟨by linarith [ht.1],ht.2⟩
  have hh := source hb hc hC bound ham hv hp (W:=W)
  have heq : (j:ℝ)/(24*π) = β := (div_eq_iff (by positivity)).mpr hb
  rw [heq]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ hκ.le) estimate
  linarith only [hh,div_nonneg native hp.le]

/-- Same design as one_choice, now with no free sign or numerical
coefficient to supply. Each evaluation takes the field estimates at
its actual position on the same global solution. -/
theorem continuation (P : Rules) (n : ℕ) (N : ℝ)
    (a δ K M p R : (ℕ → ℕ) → ℝ)
    (hd : ∀ s, 0 < δ s) (hp : ∀ s, 0 < p s)
    (threshold change vacuum : (ℕ → ℕ) → ℝ → ℝ) :
    ∃ (s : ℕ → ℕ) (L : ℝ) (j : ℕ),
      Fits P s n (JTCollector.margin N) ∧
      (∑ i ∈ Finset.range n, FinitePlan.cost P s i) < signal N / 16 ∧
      Safe L (a s) (min (δ s) (JTCollector.margin N/16)) (K s) (M s) (p s) (R s) ∧
      threshold s L < (j:ℝ) ∧ 0 < j ∧
      240*Real.pi*(change s L/2+vacuum s L) < (j:ℝ) ∧
      ∀ κ Φ t ℓ v β C H E W X J z : ℝ, 0 < κ → t ∈ Set.Ioo (-π/2) (π/2) →
        0 < ℓ → ℓ < π → 0 < v → (j:ℝ) = β*(24*π) → C = β*c₀ ℓ → 0 < C →
        H ≤ ns j C ℓ + (3/400)*j →
        H = C*z^2+C*v^2+J^2/(4*C)+π*β*v+X+v*E →
        0 ≤ W+alpha t*E →
        κ*(β + (C*v+β*(integral t-alpha t*π)-4*π^2*β*alpha t/(span t+ℓ*v)
            -alpha t/v*X+W)/cos t - change s L/2 - vacuum s L) ≤ Φ → 0 < Φ := by
  obtain ⟨s,L,j,hs,hm,hl,hr,hj,hb,accept⟩ :=
    one_choice P n N a δ K M p R hd hp threshold change vacuum
  refine ⟨s,L,j,hs,hm,hl,hr,hj,hb,?_⟩
  intro κ Φ t ℓ v β C H E W X J z hκ ht hℓ he hv hβ hC hc bound ham native estimate
  exact accept κ (coefficient t ℓ v) Φ hκ (margin ht hℓ he.le hv).le
    (apply_source hκ ht hℓ he hv hβ hC hc bound ham native estimate)

end Floor

#print axioms Floor.apply_source
#print axioms Floor.continuation
end SixBirdsBH.Closure.Smoothness.JTCollector
