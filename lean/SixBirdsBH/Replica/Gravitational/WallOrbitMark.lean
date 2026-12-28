import SixBirdsBH.Replica.Gravitational.WallOrbitProduct
import Mathlib.Probability.Kernel.MeasurableIntegral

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


open ProbabilityTheory
variable (κ : Kernel ℝ (ℕ → ℝ)) [IsMarkovKernel κ]


def marked (B L : ℝ) (e : ℕ → ℝ) : Prop :=
  ∃ (S U : Type) (_ : MetricSpace S) (_ : MetricSpace U)
    (_ : MeasurableSpace S) (_ : MeasurableSpace U),
      BorelSpace S ∧ BorelSpace U ∧ Nonempty (Funnel S U B L e)

def geometric (B : ℝ) :=
  ∀ L, B ≤ L → ∀ᵐ e ∂κ L, (∀ i, B ≤ e i) → marked B L e

def regulated (B : ℝ) := {e : ℕ → ℝ | ∀ i, B ≤ e i}
def contribution (B : ℝ) := (regulated B).indicator surfaceDet
def wpVolume (L : ℝ) := (L^2+4*π^2)/48
def lengthProfile (B L : ℝ) := (Ici B).indicator
    (fun u => u * (wpVolume u * ∫ e, contribution B e ∂κ u)) L

theorem regulated_meas (B : ℝ) : MeasurableSet (regulated B) := by
  simp only [regulated,Set.setOf_forall]
  exact MeasurableSet.iInter fun i => measurableSet_le measurable_const (measurable_pi_apply i)

theorem contribution_meas (B : ℝ) : Measurable (contribution B) :=
  det_meas.indicator (regulated_meas B)

theorem length_meas (B : ℝ) : Measurable (lengthProfile κ B) := by
  have hc : Measurable (fun u => ∫ e, contribution B e ∂κ u) :=
    ((contribution_meas B).stronglyMeasurable.integral_kernel).measurable
  exact (measurable_id.mul ((show Measurable wpVolume by unfold wpVolume;fun_prop).mul hc)).indicator
    measurableSet_Ici

include hB hL in
theorem marked_det (he : ∀ i, B ≤ e i) (h : marked B L e) :
    surfaceDet e = (∏' i, bohrEmptyScalarPartition (e i)) ∧
    0 < surfaceDet e ∧ surfaceDet e ≤ exp (packingConstant B*(1+L)) := by
  obtain ⟨S,U,hS,hU,mS,mU,bS,bU,⟨q⟩⟩ := h
  exact ⟨q.det_product hB hL he,q.det_bound hB hL he⟩

include hB in
theorem contribution_bound (hk : geometric κ B) (hL : B ≤ L) :
    ∀ᵐ e ∂κ L, ‖contribution B e‖ ≤ exp (packingConstant B*(1+L)) := by
  filter_upwards [hk L hL] with e he
  rw [Real.norm_eq_abs,contribution]
  by_cases hu : e ∈ regulated B
  · rw [indicator_of_mem hu]
    obtain ⟨_,hn,hp⟩ := marked_det hB (hB.le.trans hL) hu (he hu)
    rwa [abs_of_pos hn]
  rw [indicator_of_notMem hu,abs_zero]
  exact (exp_pos _).le

#print axioms marked
#print axioms geometric
#print axioms regulated
#print axioms contribution
#print axioms wpVolume
#print axioms lengthProfile
#print axioms regulated_meas
#print axioms contribution_meas
#print axioms length_meas
#print axioms marked_det
#print axioms contribution_bound
end SixBirdsBH.Replica.Gravitational.WallInverse
