import SixBirdsBH.Replica.Gravitational.FullLeadOnePhoton

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.FullLead
open SixBirdsQGGR SixBirdsBH.Replica.Scrambling Filter Set
open scoped Matrix Matrix.Norms.L2Operator Topology InnerProductSpace
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1300000
variable {Λ I R E G : Type} [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    {l : Filter Λ}

open MeasureTheory FourierTransform SchwartzMap
open scoped SchwartzMap Real ComplexConjugate ContDiff

namespace Flow
variable {d : Gap} (p : Flow d E G)
variable (o : p.Sector)

def send (b : Bool) (r : ℝ) (z : Wave) :=
  if hr : 0 < r then p.leg none (o.photon b (lift d hr z)) else (0:E)

def observed (b : Bool) (T : ℝ) (z : Wave) (r : ℝ) :=
  ⟪p.send o b r z,p.V r T 0 (p.vac (some b))⟫_ℂ

theorem signal_dist (b : Bool) (T : ℝ) (z w : Wave) {r : ℝ} (hr : 0 < r) :
    dist (p.observed o b T z r) (p.observed o b T w r) ≤ dist z w := by
  rw [dist_eq_norm,observed,observed,← inner_sub_left]
  refine (norm_inner_le_norm _ _).trans ?_
  rw [LinearIsometryEquiv.norm_map,p.vac_norm,mul_one,send,send,dif_pos hr,dif_pos hr,
    ← map_sub,LinearIsometry.norm_map,← map_sub,LinearIsometry.norm_map,← dist_eq_norm]
  exact lift_dist d hr z w

theorem wave_return (h : p.Field) (b : Bool) {T : ℝ} (hT : 0 ≤ T) (z : Wave) :
    Tendsto (p.observed o b T z) (𝓝[>] (0:ℝ)) (𝓝 ⟪z,packet d T⟫_ℂ) := by
  have hh : DenseRange (fun w : 𝓢(ℝ,ℂ) => w.toLp 2 volume) :=
    SchwartzMap.denseRange_toLpCLM ENNReal.ofNat_ne_top
  have hn : ‖packet d T‖ ≤ 1 := by
    refine le_of_sq_le_sq ?_ (by norm_num)
    rw [packet_mass d T hT]
    linarith [Real.exp_pos (-d.decay*T)]
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨w,hw⟩ := hh.exists_dist_lt z (show 0 < ε/3 by positivity)
  change dist z (w.toLp 2 volume) < ε/3 at hw
  have hl := Metric.tendsto_nhds.mp (p.detects h b T w) (ε/3) (by positivity)
  filter_upwards [self_mem_nhdsWithin,hl] with r hr hwr
  change 0 < r at hr
  have ha : p.observed o b T (w.toLp 2 volume) r = p.detection b T w r := by
    rw [observed,send,dif_pos hr,p.detected o b hT hr]
  have hb := p.signal_dist o b T z (w.toLp 2 volume) hr
  rw [ha] at hb
  have hc : dist ⟪w.toLp 2 volume,packet d T⟫_ℂ ⟪z,packet d T⟫_ℂ < ε/3 := by
    rw [dist_comm,dist_eq_norm,← inner_sub_left]
    rw [dist_eq_norm] at hw
    exact (norm_inner_le_norm _ _).trans_lt
      ((mul_le_of_le_one_right (norm_nonneg _) hn).trans_lt hw)
  refine (dist_triangle _ (p.detection b T w r) _).trans_lt ?_
  refine (add_le_add hb (dist_triangle _ ⟪w.toLp 2 volume,packet d T⟫_ℂ _)).trans_lt ?_
  linarith
end Flow

#print axioms Flow.signal_dist
#print axioms Flow.wave_return
end SixBirdsBH.Replica.Gravitational.FullLead
