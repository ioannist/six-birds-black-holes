import SixBirdsBH.Replica.Gravitational.SoftClockIsonormal
import SixBirdsBH.Replica.Gravitational.SoftClockPairGram

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.SoftClock
open Matrix Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Matrix BigOperators Matrix.Norms.L2Operator
set_option maxHeartbeats 240000

open ProbabilityTheory
variable {l a : ℝ} {D : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

abbrev Seeds (D : ℕ) := ListOf D × (Pair D → ℝ)
abbrev Trial (D : ℕ) := ListOf D × Seeds D

def noises (D : ℕ) : Measure (Seeds D) := (iid (Fin D)).prod (iid (Pair D))
def prior (l : ℝ) (D : ℕ) : Measure (Trial D) := (wallLaw l D).prod (noises D)
instance noises_prob (D : ℕ) : IsProbabilityMeasure (noises D) := by unfold noises; infer_instance

/-- Two independent vectors of standard normals. The square roots of the
two Gram matrices supply the correlated marks within each block. -/
def gather (h : 0 < l) (ha : 0 < a) (v : Fin D → E) (x : Trial D) : Sample :=
  pack (x.1,
    (fun i => if hi : i < D then draw v x.2.1 ⟨i,hi⟩ else 0),
    (fun ij => if hi : ij.1 < D then if hj : ij.2 < D then
      draw (features h ha x.1) x.2.2 (⟨ij.1,hi⟩,⟨ij.2,hj⟩) else 0 else 0))

theorem gathered (h : 0 < l) (ha : 0 < a) (v : Fin D → E) (x : Trial D) :
    readRaw D (gather h ha v x) = x.1 ∧
    (∀ i, ηAt i (gather h ha v x) = draw v x.2.1 i) ∧
    (∀ i j : Fin D, field (gather h ha v x) i j =
      draw (features h ha x.1) x.2.2 (i,j)) := by
  simp [gather,readRaw,ηAt,pack,field,coeff,funext_iff]

theorem gather_meas (h : 0 < l) (ha : 0 < a) (v : Fin D → E) :
    Measurable (gather h ha v) := by
  have he (i : Fin D) : Measurable (fun x : Trial D => draw v x.2.1 i) := by
    apply Finset.measurable_sum
    intro k _
    exact ((measurable_pi_apply k).comp (measurable_fst.comp measurable_snd)).const_mul _
  have hf (i : Pair D) : Measurable (fun x : Trial D => draw (features h ha x.1) x.2.2 i) := by
    have hg : Measurable (fun x : Trial D => (x.1,x.2.2)) :=
      measurable_fst.prodMk (measurable_snd.comp measurable_snd)
    have hh := (draw_meas (features h ha) (gram_meas h ha) i).comp hg
    dsimp only [Function.comp_def] at hh
    exact hh
  let y (x : Trial D) : ListOf D × Marks :=
    (x.1,
      (fun i => if hi : i < D then draw v x.2.1 ⟨i,hi⟩ else 0),
      (fun ij => if hi : ij.1 < D then if hj : ij.2 < D then
        draw (features h ha x.1) x.2.2 (⟨ij.1,hi⟩,⟨ij.2,hj⟩) else 0 else 0))
  suffices hh : Measurable y by
    have ht := pack_meas.comp hh
    exact ht
  unfold y
  refine Measurable.prodMk measurable_fst (Measurable.prodMk (measurable_pi_lambda _ fun i => ?_)
    (measurable_pi_lambda _ fun ij => ?_))
  · by_cases hi : i < D
    · simp only [dif_pos hi]
      exact he ⟨i,hi⟩
    · simp only [dif_neg hi]
      exact measurable_const
  · by_cases hi : ij.1 < D
    · by_cases hj : ij.2 < D
      · simp only [dif_pos hi,dif_pos hj]
        exact hf (⟨_,hi⟩,⟨_,hj⟩)
      · simp only [dif_pos hi,dif_neg hj]
        exact measurable_const
    · simp only [dif_neg hi]
      exact measurable_const

def selected (h : 0 < l) (ha : 0 < a) (v : Fin D → E) :=
  (prior l D).map (gather h ha v)

theorem measured_source (h : 0 < l) (ha : 0 < a) (hd : 2 ≤ D) (v : Fin D → E) :
    IsProbabilityMeasure (selected h ha v) ∧
    (selected h ha v).map (readRaw D) = wallLaw l D := by
  haveI := wall_prob h hd
  haveI : IsProbabilityMeasure (prior l D) := by unfold prior; infer_instance
  unfold selected
  refine ⟨Measure.isProbabilityMeasure_map (gather_meas h ha v).aemeasurable,?_⟩
  rw [Measure.map_map (read_meas D) (gather_meas h ha v),
      show readRaw D ∘ gather h ha v = Prod.fst from funext fun x => (gathered h ha v x).1]
  exact (measurePreserving_fst (μ := wallLaw l D) (ν := noises D)).map_eq

#print axioms gathered
#print axioms gather_meas
#print axioms measured_source
end SixBirdsBH.Replica.Gravitational.SoftClock
