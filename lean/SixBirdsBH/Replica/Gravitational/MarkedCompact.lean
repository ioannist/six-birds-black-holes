import SixBirdsBH.Replica.Gravitational.MarkedSource

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.MarkedLimit
open Matrix Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Matrix BigOperators Matrix.Norms.L2Operator
set_option maxHeartbeats 480000
open SoftClock TwinRecord HardRecord BohrSpectralQuantiles BohrBeyEquilibrium BohrThermalEmissionContinuumReturn BohrBeyRigidity
variable {l a C β lo hi Φ M K L q g Ω T F S : ℝ} {D : ℕ}
variable {W : Type*} [MeasurableSpace W]

open SourceLimit
variable {n : ℕ → ℕ} {δ ε η r : ℝ} {k m : ℕ}
variable {H : Type*} [MetricSpace H] [CompactSpace H]
variable {h : 0 < l} {ha : 0 < a} {R : ∀ d, Reference d}

def price (h : 0 < l) := (limitPrice l + 1)^2 + ‖nativeK h‖

theorem err_change {p : ℕ × Sample} (hb : ‖Bp h ha (R p.1) p.2‖ ≤ limitPrice l + 1)
    {u v : SquareTest l} (hr : 0 ≤ r) (ht : ‖u-v‖ ≤ r) (i : Fin p.1) :
    |err h ha R p u i - err h ha R p v i| ≤ price h * r := by
  let B := Bp h ha (R p.1) p.2
  let x := live h a p.1 p.2
  have he (z) : |u z - v z| ≤ r := ((u-v).norm_coe_le_norm z).trans ht
  have hu := weight_change B B (fun j => u (x i,x j)) (fun j => v (x i,x j)) i
    (M := ‖u‖) (fun _ => u.norm_coe_le_norm _) (fun _ => he _)
  rw [sub_self,norm_zero,zero_mul,zero_mul,zero_add] at hu
  unfold err SourceLimit.residual
  rw [sub_sub_sub_comm,price,add_mul]
  exact (abs_sub _ _).trans (add_le_add (hu.trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hb 2) hr))
      (K_change h u v (x i) hr (fun _ => he _)))

/-- The same error column controls a whole compact family. No draw-dependent
choice of a test in the mean-square limit, and no maximum over the D slots. -/
theorem compact_tests (bey : BeyTheorem24) (ha : 0 < a) (hn : Tendsto n atTop atTop)
    (hr : DeterministicRows h R n) {U : Set (SquareTest l)} (hU : IsCompact U) (hε : 0 < ε) :
    ∀ᶠ p in physicalDraws h ha n, ∃ E : Fin p.1 → ℝ, (∀ i, 0 ≤ E i) ∧ countMean E ≤ ε ∧
      ∀ u ∈ U, ∀ i, |err h ha R p u i| ≤ E i := by
  classical
  have hc : Continuous (fun r : ℝ => price h * r) := continuous_const.mul continuous_id
  have hl := hc.continuousWithinAt (x := 0) (s := Ioi 0)
  have he : ∀ᶠ r in 𝓝[>] (0:ℝ), price h * r < ε/2 :=
    hl.eventually_lt_const (by simpa using half_pos hε)
  have hp : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r := self_mem_nhdsWithin
  obtain ⟨r,hpos,hb⟩ := (hp.and he).exists
  obtain ⟨S,_,hs,hsu⟩ := finite_cover_balls_of_compact hU hpos
  have ht : Tendsto (fun p => ∑ v ∈ hs.toFinset, countMean (fun i => |err h ha R p v i|))
      (physicalDraws h ha n) (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using
      (tendsto_finset_sum hs.toFinset (fun v _ => one_test bey ha hn hr v))
  filter_upwards [limits bey h ha hn R,ht.eventually_lt_const (half_pos hε)] with p hx hu
  refine ⟨fun i => price h * r + ∑ v ∈ hs.toFinset, |err h ha R p v i|,
    fun _ => by unfold price; positivity,?_,?_⟩
  · rw [add_avg,const_avg (by have := hx.1; omega),avg_sum hs.toFinset
      (fun v i => |err h ha R p v i|)]
    linarith
  intro u hmem i
  have hus := hsu hmem
  simp only [mem_iUnion,Metric.mem_ball] at hus
  obtain ⟨v,hv,hd⟩ := hus
  rw [dist_eq_norm] at hd
  have hvb := Finset.single_le_sum (f := fun z => |err h ha R p z i|)
    (fun z _ => abs_nonneg _) (hs.mem_toFinset.mpr hv)
  exact (sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub _ _).trans
    (err_change hx.2.1 hpos.le hd.le i))).trans (add_le_add le_rfl hvb)

#print axioms err_change
#print axioms compact_tests
end SixBirdsBH.Replica.Gravitational.MarkedLimit
