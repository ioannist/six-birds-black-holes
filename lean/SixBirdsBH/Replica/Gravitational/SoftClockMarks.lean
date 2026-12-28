import SixBirdsBH.Replica.Gravitational.SoftClockDisintegrate

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.SoftClock
open Matrix Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Matrix BigOperators Matrix.Norms.L2Operator
set_option maxHeartbeats 1500000

open SixBirdsQGGR SixBirdsBH.Decoding SixBirdsBH.Evaporation SixBirdsBH.Recovery
open SixBirdsBH.Limits.NativeWordSource SixBirdsBH.Replica.Scrambling


open ProbabilityTheory

/-- The diagonal vector and the *entire* joint array. The latter is
indexed either by mode pairs or by the D² requested field evaluations,
with unused positions padded. -/
abbrev Marks := (ℕ → ℝ) × (ℕ × ℕ → ℝ)
abbrev Sample := (ℕ → ℝ) × Marks

def readRaw (D : ℕ) (w : Sample) : ListOf D := fun i => w.1 i
def ηAt {D : ℕ} (i : Fin D) (w : Sample) := w.2.1 i
def coeff (ij : ℕ × ℕ) (w : Sample) := w.2.2 ij
def field {D : ℕ} (w : Sample) (i j : Fin D) := coeff (i.val,j.val) w

variable {D : ℕ}
def pack (p : ListOf D × Marks) : Sample :=
  (fun i => if h : i < D then p.1 ⟨i,h⟩ else 0,p.2)

theorem read_meas (D : ℕ) : Measurable (readRaw D) :=
  measurable_pi_lambda _ fun i => (measurable_pi_apply i.val).comp measurable_fst
theorem η_meas (i : Fin D) : Measurable (ηAt i) :=
  (measurable_pi_apply i.val).comp (measurable_fst.comp measurable_snd)
theorem coeff_meas (p : ℕ × ℕ) : Measurable (coeff p) :=
  (measurable_pi_apply p).comp (measurable_snd.comp measurable_snd)

theorem pack_meas : Measurable (pack (D := D)) := by
  refine Measurable.prodMk (measurable_pi_lambda _ fun i => ?_) measurable_snd
  by_cases h : i < D
  · simp only [dif_pos h]
    exact (measurable_pi_apply (⟨i,h⟩ : Fin D)).comp measurable_fst
  · simp only [dif_neg h]
    exact measurable_const

theorem pack_eq (x : ListOf D) (m : Marks) :
    readRaw D (pack (x,m)) = x ∧ (pack (x,m)).2 = m := by
  refine ⟨?_,rfl⟩
  funext i
  simp [pack,readRaw]

def oldLaw (l : ℝ) (K : Kernel (ListOf D) Marks) : Measure Sample :=
  ((wallLaw l D).compProd K).map pack

theorem old_marginal {l : ℝ} (h : 0 < l) (hD : 2 ≤ D)
    (K : Kernel (ListOf D) Marks) [IsMarkovKernel K] :
    IsProbabilityMeasure (oldLaw l K) ∧ (oldLaw l K).map (readRaw D) = wallLaw l D := by
  haveI := wall_prob h hD
  unfold oldLaw
  refine ⟨Measure.isProbabilityMeasure_map pack_meas.aemeasurable,?_⟩
  rw [Measure.map_map (read_meas D) pack_meas,
    show (readRaw D ∘ pack) = (Prod.fst : ListOf D × Marks → _) from
      funext fun p => (pack_eq p.1 p.2).1]
  exact Measure.fst_compProd _ _

theorem independent {l : ℝ} (h : 0 < l) (hD : 2 ≤ D)
    (ν : Measure Marks) [IsProbabilityMeasure ν] :
    oldLaw l (Kernel.const (ListOf D) ν) = ((wallLaw l D).prod ν).map pack := by
  haveI := wall_prob h hD
  unfold oldLaw
  rw [Measure.compProd_const]

#print axioms read_meas
#print axioms η_meas
#print axioms coeff_meas
#print axioms pack_meas
#print axioms pack_eq
#print axioms old_marginal
#print axioms independent
end SixBirdsBH.Replica.Gravitational.SoftClock
