import SixBirdsBH.Singularity.MatchedSourceRadialCompactness

noncomputable section
namespace SixBirdsBH.Singularity.MatchedSource
open scoped Matrix BigOperators Topology
open MatchedHistory MatchedHistoryCoframeAndStock Filter Set
set_option maxHeartbeats 1300000

namespace Weyl
namespace Radial
open Calendar Ingress.Size

def Dominates (p : Calendar) (N : ℝ) :=
  ∀ v ∈ p.clock, |p.a v| ≤ N ∧ |p.c v| ≤ N ∧ |p.b v| ≤ N ∧
    |p.d v| ≤ N ∧ |p.H v| ≤ N ∧ |p.ν v| ≤ N

theorem support (p : Calendar) (w : Seed) (h : ℝ → ℝ) (hh : Continuous h) {N : ℝ}
    (hn : w.bound ≤ N) (ht : Dominates p N) :
    ∀ᶠ ρ in atTop, ∀ q : Point p ρ, ∀ χ ∈ Icc (0:ℝ) 1,
      1/2 ≤ 1-2*q.mixed w h χ q.v/ρ := by
  obtain ⟨V,hV,hu⟩ := amounts N
  have hc : Continuous (remaining p w h) := by
    have hg : Continuous (fun t => w.U*p.H t+h t/16) :=
      (continuous_const.mul p.cont).add (hh.div_const 16)
    exact continuous_const.sub (continuous_iff_continuousAt.mpr fun x =>
      (p.primitive hg x).continuousAt)
  obtain ⟨M,hM⟩ := (show IsCompact p.clock from isCompact_Icc).bddAbove_image hc.abs.continuousOn
  let L := max V (w.M+N+M*w.d)
  filter_upwards [eventually_ge_atTop (4*L)] with ρ hρ
  intro q χ hχ
  have hr := zero_lt_one.trans_le q.positive
  have ho : q.outer w q.v ≤ L := by
    rw [point_actual]
    exact (hu _ (q.chart w hn ht)).trans (le_max_left _ _)
  have he : |remaining p w h q.v| ≤ M := hM (mem_image_of_mem _ q.date)
  have hp := Real.one_le_rpow q.positive w.slow.1.le
  have hd := div_le_self w.tail.le hp
  have h₀ : p.prim p.H q.v ≤ N := by
    have hj := (ht q.v q.date).1
    rw [Calendar.a,Calendar.prim,intervalIntegral.integral_neg,abs_neg] at hj
    exact (le_abs_self _).trans hj
  have hg : remaining p w h q.v*(w.M-w.d/ρ^w.k)+p.prim p.H q.v+
      (1-remaining p w h q.v)*w.M ≤ L := by
    have hu := mul_le_mul he hd (div_nonneg w.tail.le (by positivity)) ((abs_nonneg _).trans he)
    have hz := mul_le_mul_of_nonneg_right (neg_le_abs (remaining p w h q.v))
      (show 0 ≤ w.d/ρ^w.k from div_nonneg w.tail.le (by positivity))
    exact le_trans (by linarith only [hu,hz,h₀]) (le_max_right V (w.M+N+M*w.d))
  have hl : q.mixed w h χ q.v ≤ L := by
    unfold Point.mixed Ingress.Size.join
    linarith only [mul_le_mul_of_nonneg_left hg (sub_nonneg.mpr hχ.2),
      mul_le_mul_of_nonneg_left ho hχ.1]
  rw [le_sub_comm,div_le_iff₀ hr]
  linarith

end Radial
end Weyl

#print axioms Weyl.Radial.support
end SixBirdsBH.Singularity.MatchedSource
