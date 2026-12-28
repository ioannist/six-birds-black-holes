import SixBirdsBH.Replica.Gravitational.WallOrbitCylinder

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.WallInverse
open Filter MeasureTheory MeasureTheory.Measure Set Real
open scoped ENNReal Topology Interval
set_option maxHeartbeats 650000

open BohrThermalEmissionContinuumReturn BohrBeyEquilibrium
variable {lam : ℝ} {f g : ℝ → ℝ}

open BohrSpectralQuantiles
variable {D : ℕ} {a b C K : ℝ} (hl : 0 < lam) (hd : 0 < D)

variable {X : Fin D → ℝ}

variable {V v : ℝ → ℝ}

open BohrBeyRigidity

variable (bey : BeyTheorem24)


variable {b₀ : ℝ} (hb₀ : 0 < b₀) (m : ℕ)

variable {P Q : ℕ → ℝ} {R T : ℝ}

open Metric
variable {B L : ℝ} (hB : 0 < B) (hL : 0 ≤ L) {e : ℕ → ℝ}


variable {S U : Type} [MetricSpace S] [MeasurableSpace S] [BorelSpace S]
  [MetricSpace U] [MeasurableSpace U] [BorelSpace U]



def surfaceDet (e : ℕ → ℝ) := exp (∑' i, cylinderLog (e i))
def packingConstant (B : ℝ) :=
  cylinderPrice B * (2*Funnel.collarPrice B)*exp (-B)

theorem det_meas : Measurable surfaceDet :=
  (countable_measurable_sum (fun i (e : ℕ → ℝ) => cylinderLog (e i))
    (fun i => cylinder_meas.comp (measurable_pi_apply i))).exp

include hB in
theorem packing_pos : 0 < packingConstant B :=
  mul_pos (mul_pos (cylinder_positive hB) (mul_pos (by norm_num)
    (Funnel.collarPrice_pos hB))) (exp_pos _)

namespace Funnel
variable (q : Funnel S U B L e) (he : ∀ i, B ≤ e i)

include hB hL q he

theorem log_sum :
    Summable (fun i => cylinderLog (e i)) ∧
    ∑' i, cylinderLog (e i) ≤ packingConstant B*(1+L) := by
  obtain ⟨hs,hp⟩ := q.orbit_weight hB hL he
  have hn (i : ℕ) := (cylinder_log hB (he i)).1
  have hc (i : ℕ) := (cylinder_log hB (he i)).2.1
  have hb := hs.mul_left (cylinderPrice B)
  have ht := hb.of_nonneg_of_le hn hc
  refine ⟨ht,(ht.tsum_le_tsum hc hb).trans ?_⟩
  rw [tsum_mul_left]
  refine (mul_le_mul_of_nonneg_left hp (cylinder_positive hB).le).trans_eq ?_
  unfold packingConstant;ring

theorem det_product :
    surfaceDet e = ∏' i, bohrEmptyScalarPartition (e i) := by
  have hz (i : ℕ) := (cylinder_log hB (he i)).2.2.1
  have hp (i : ℕ) : 0 < bohrEmptyScalarPartition (e i) := (exp_pos _).trans_eq (hz i)
  have hl (i : ℕ) : cylinderLog (e i) = log (bohrEmptyScalarPartition (e i)) :=
    by rw [←hz i,log_exp]
  have hs := (q.log_sum hB hL he).1
  unfold surfaceDet
  simp_rw [hl] at hs ⊢
  exact rexp_tsum_eq_tprod hp hs

theorem det_bound :
    0 < surfaceDet e ∧ surfaceDet e ≤ exp (packingConstant B*(1+L)) :=
  ⟨exp_pos _,exp_le_exp.mpr (q.log_sum hB hL he).2⟩

end Funnel

#print axioms surfaceDet
#print axioms packingConstant
#print axioms det_meas
#print axioms packing_pos
#print axioms Funnel.log_sum
#print axioms Funnel.det_product
#print axioms Funnel.det_bound
end SixBirdsBH.Replica.Gravitational.WallInverse
