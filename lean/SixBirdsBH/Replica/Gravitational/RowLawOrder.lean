import SixBirdsBH.Replica.Gravitational.RowLawMean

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
open BohrThermalEmissionContinuumReturn BohrBeyEquilibrium Set

theorem old_law (f : SingleTest l) :
    Tendsto (fun j => empirical h (slot H j) f) atTop
      (𝓝 (∫ x, f x ∂law l)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨p,hp⟩ := approx f (show 0 < ε/3 by positivity)
  filter_upwards [Metric.tendsto_nhds.mp (old_moment h H p) (ε/3) (by positivity)] with j hj
  refine (dist_triangle _ (empirical h (slot H j) (probe l p)) _).trans_lt ?_
  have hi := law_cost h f (probe l p)
  rw [dist_comm] at hi
  have he := dist_triangle (empirical h (slot H j) (probe l p))
    (∫ x, probe l p x ∂law l) (∫ x, f x ∂law l)
  linarith [mean_cost h (slot H j) f (probe l p)]

theorem ordered_law (s : Sizes N P l) :
    OrderedLaw h (fun j => Quenched.dim (N j)) (oldGrid l (whole H)) := by
  refine ⟨fun _ => reference_unit h _,Quenched.ordered s H,fun f hf => ?_⟩
  let g : SingleTest l := ⟨fun x => f x.val,hf.comp continuous_subtype_val⟩
  have ht := old_law h H g
  rw [← mass_identity h g] at ht
  have hh : (∫ x, g (point h x) ∂(qLaw h : Measure ℝ)) = ∫ x, f x ∂(qLaw h : Measure ℝ) := by
    refine integral_congr_ae ?_
    filter_upwards [supported h] with x hx
    dsimp only [g,ContinuousMap.coe_mk]
    rw [point,projIcc_of_mem _ (abs_le.mp hx)]
  rw [hh] at ht
  refine ht.congr (fun j => ?_)
  dsimp only [oldGrid,empirical]
  rw [physical s]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  dsimp only [g,ContinuousMap.coe_mk,Sslot]
  rw [point_eq h (reference_unit h _)]

#print axioms old_law
#print axioms ordered_law
end SixBirdsBH.Replica.Gravitational.Pinch
