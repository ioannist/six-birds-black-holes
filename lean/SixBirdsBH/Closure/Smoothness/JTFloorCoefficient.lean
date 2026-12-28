import SixBirdsBH.Closure.Smoothness.JTFloorWire
import SixBirdsBH.Closure.Smoothness.JTFloorGreen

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

/-- The selected coefficient on the actual slice. The finite
expression includes the whole wire cost and its exact NS energy. -/
def coefficient (s ℓ v : ℝ) :=
  1 + (integral s + wire ℓ v (alpha s) (span s))/cos s

theorem margin {s ℓ v : ℝ} (h : s ∈ Set.Ioo (-π/2) (π/2))
    (hl : 0 < ℓ) (he : ℓ ≤ π) (hv : 0 < v) :
    (1:ℝ)/10 < coefficient s ℓ v := by
  obtain ⟨_,_,hu,hq,_,_,hh,hc,_⟩ := chart h
  obtain ⟨hs,hi⟩ := exact_green h
  obtain ⟨hw,hf⟩ := uniform hu.le hq.le hh
  have hp : 0 < cos s := by rw [hc]; positivity
  have ha : 0 < alpha s := by unfold alpha; positivity
  have hb : alpha s ≤ 1/2 := by unfold alpha; nlinarith [Real.cos_le_one s]
  have hz : π^2 * alpha s ≤ (1+alpha s)*span s^2 := by
    rw [hs]; exact size hu.le hq.le hh ha.le hb
  have hd := normalized hl he hv (by linarith : 0 < span s) ha hz
  refine lt_of_lt_of_le hf ?_
  unfold coefficient
  have heq : -1 + radial (U s) (Q s) - π^2*loss*(U s*Q s)/S (U s) (Q s) =
      1 + (integral s + -(π^2*alpha s / span s)*loss)/cos s := by
    rw [hi,← hs,show U s * Q s = cos s / 2 by linarith]
    unfold alpha
    field_simp
    <;> ring
  rw [heq]
  exact add_le_add le_rfl (div_le_div_of_nonneg_right (add_le_add le_rfl hd) hp.le)

/-- Use the actual signed Hamiltonian bound before any coarsening. -/
def ns (N C ℓ : ℝ) := -C-N*π*ℓ/(6*(π+ℓ)^2)

theorem ns_charge {N C ℓ H β : ℝ} (hb : N = β*(24*π)) (hc : C = β*c₀ ℓ)
    (bound : H ≤ ns N C ℓ + (3/400)*N) : H ≤ -β*rate ℓ := by
  refine bound.trans_eq ?_
  rw [hb,hc,rate,ns,← div_div]
  ring

/-- After applying the chiral inequality to the true covariance,
this rearrangement adds a E_native, without erasing any native
term. The two mechanical energies discarded here are positive. -/
theorem source {N C ℓ H β v s E W X J z : ℝ}
    (hb : N = β*(24*π)) (hc : C = β*c₀ ℓ) (hC : 0 < C)
    (bound : H ≤ ns N C ℓ + (3/400)*N)
    (ham : H = C*z^2+C*v^2+J^2/(4*C)+π*β*v+X+v*E)
    (hv : 0 < v) (hs : 0 < cos s) :
    β * coefficient s ℓ v + (W+alpha s*E)/cos s ≤
      β + (C*v+β*(integral s-alpha s*π)-4*π^2*β*alpha s/(span s+ℓ*v)
        -alpha s/v*X+W)/cos s := by
  have hh : X ≤ -β*rate ℓ - C*v^2 - π*β*v - v*E := by
    linarith [ns_charge hb hc bound,mul_nonneg hC.le (sq_nonneg z),
      (by positivity : 0 ≤ J^2/(4*C))]
  refine le_trans (b:=β + (C*v+β*(integral s-alpha s*π)-4*π^2*β*alpha s/(span s+ℓ*v)
      -alpha s/v*(-β*rate ℓ-C*v^2-π*β*v-v*E)+W)/cos s) (le_of_eq ?_) ?_
  · rw [coefficient,wire,hc]
    have hz : alpha s/v*(-β*rate ℓ-β*c₀ ℓ*v^2-π*β*v-v*E) =
        -(alpha s*β*rate ℓ/v)-alpha s*β*c₀ ℓ*v-alpha s*π*β-alpha s*E := by
      field_simp
      <;> ring
    rw [hz]
    ring
  · have ha : 0 ≤ alpha s/v := by unfold alpha; positivity
    exact add_le_add le_rfl (div_le_div_of_nonneg_right (by
      linarith [mul_le_mul_of_nonneg_left hh ha]) hs.le)

end Floor

#print axioms Floor.coefficient
#print axioms Floor.margin
#print axioms Floor.ns
#print axioms Floor.ns_charge
#print axioms Floor.source
end SixBirdsBH.Closure.Smoothness.JTCollector
