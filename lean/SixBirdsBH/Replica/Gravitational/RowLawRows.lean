import SixBirdsBH.Replica.Gravitational.RowLawResidual
import SixBirdsBH.Replica.Gravitational.FrozenSlices

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.Pinch
open Filter MeasureTheory
open scoped BigOperators Topology
set_option maxHeartbeats 620000


open SixBirdsBH.Evaporation Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.L2Operator
open SoftClock TwinRecord HardRecord BohrSpectralQuantiles Fermion Quenched
open SourceLimit hiding X
open Polynomial
variable {N P : ℕ → ℕ} {F : ∀ i, Fin 2 → Mat (N i)} {D : ℕ} {l : ℝ} {x : Alg} {p y : ℝ[X]}
variable (h : 0 < l) (H : Frozen N P (mixed l) F)

open Set

include h in
theorem all_rows (u : SquareTest l) :
    Tendsto (fun j => squaredAverage (bareResidual h (slot H j) u)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hc : Continuous (fun r : ℝ => 2 * (rowPrice h * r)^2) := by fun_prop
  have hl := hc.continuousWithinAt (x := 0) (s := Ioi 0)
  have he : ∀ᶠ r in 𝓝[>] (0:ℝ), 2 * (rowPrice h * r)^2 < ε/2 :=
    hl.eventually_lt_const (by simpa using half_pos hε)
  have hp : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r := self_mem_nhdsWithin
  obtain ⟨r,hr,hb⟩ := (hp.and he).exists
  have hp : 0 < r/2 := half_pos hr
  obtain ⟨S,hS⟩ := finite_slices u hp
  choose p hpoly using fun f : SingleTest l => approx f hp
  have hs : Tendsto (fun j => ∑ f ∈ S, squaredAverage (bareResidual h (slot H j) (endpoint (probe l (p f)))))
      atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using
      (tendsto_finset_sum S (fun f _ => polynomial_row h H (p f)))
  filter_upwards [hs.eventually_lt_const (show 0 < ε/4 by positivity)] with j hj
  rw [dist_zero_right,Real.norm_of_nonneg (by unfold squaredAverage; positivity)]
  have hu := net_squares S (bareResidual h (slot H j) u)
    (fun f => bareResidual h (slot H j) (endpoint (probe l (p f)))) (M := rowPrice h * r) (fun i => by
      obtain ⟨f,hf,ht⟩ := hS (Sslot h (slot H j) i)
      refine ⟨f,hf,slice_bound h _ _ i (probe l (p f)) (le_of_lt hr) (fun y => ?_)⟩
      have hy : |f y - probe l (p f) y| ≤ r/2 :=
        ((f - probe l (p f)).norm_coe_le_norm y).trans (hpoly f).le
      exact (abs_sub_le _ (f y) _).trans ((add_le_add (ht y) hy).trans (by linarith)))
  exact hu.trans_lt (by linarith)

#print axioms all_rows
end SixBirdsBH.Replica.Gravitational.Pinch
