import SixBirdsBH.Limits.EarlyClassical.Return
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.LiminfLimsup

/-! UNCHECKED until focused receipt. The quantitative ORIGINAL finite-law
lower bound implies the stated even-size liminf. No coupling between sizes,
exact distribution, implemented sampler or coherent conclusion is asserted. -/
noncomputable section
open scoped Topology
namespace SixBirdsBH.Limits.EarlyClassical
open Filter

theorem reciprocal_even_size_tendsto :
    Tendsto (fun j : ℕ=>1/(2 : ℝ)^(2*(j+2))) atTop (𝓝 0) := by
  have hi : Tendsto (fun j : ℕ=>2*(j+2)) atTop atTop :=
    tendsto_atTop_mono (fun j=>by dsimp; omega) tendsto_id
  have hp := (tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ)<2 by norm_num)).comp hi
  simpa only [one_div] using tendsto_inv_atTop_zero.comp hp

/-- Every fixed-order original even-size m=1,k=0 family. Each size uses its
own actual sampled-once product law; no cross-size independence is needed. -/
theorem original_early_classical_liminf
    (Z : ℕ→Type*) [∀j,Fintype (Z j)] [∀j,DecidableEq (Z j)]
    (order : ∀j,EarlyWires (Z j)≃Fin ((2*(j+2)-1)+1))
    (d : ∀j,Unit→Bool) (f : ∀j,Fin 0→Bool) :
    (1/9 : ℝ)≤liminf (fun j=>earlyClassicalProbability (order j) (d j) (f j)) atTop := by
  let p : ℕ→ℝ := fun j=>earlyClassicalProbability (order j) (d j) (f j)
  have hlow (j : ℕ) : 1/9-1/(2 : ℝ)^(2*(j+2))≤p j :=
    original_early_classical_explicit_error (order j) (j+2) (by omega) (by omega) (d j) (f j)
  have hb : IsBoundedUnder (· ≥ ·) atTop p :=
    isBoundedUnder_of_eventually_ge (u:=p) (a:=0)
      (Eventually.of_forall (fun j : ℕ=>show 0≤p j from eventMass_nonneg _ _))
  have ha : IsBoundedUnder (· ≤ ·) atTop p :=
    isBoundedUnder_of_eventually_le (u:=p) (a:=1)
      (Eventually.of_forall (fun j : ℕ=>show p j≤1 from eventMass_le_one _ _))
  apply (le_liminf_iff' ha.isCoboundedUnder_ge hb).2
  intro a ha'
  have ht : Tendsto (fun j : ℕ=>(1/9 : ℝ)-1/(2 : ℝ)^(2*(j+2))) atTop (𝓝 (1/9)) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub reciprocal_even_size_tendsto
  exact (ht.eventually (eventually_gt_nhds ha')).mono (fun j hj=>hj.le.trans (hlow j))

#print axioms reciprocal_even_size_tendsto
#print axioms original_early_classical_liminf
end SixBirdsBH.Limits.EarlyClassical
