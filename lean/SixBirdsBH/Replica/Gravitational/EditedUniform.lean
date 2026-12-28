import SixBirdsBH.Replica.Gravitational.EditedSeparate
import SixBirdsBH.Replica.Gravitational.EditedSchedule

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.MarkedLimit.Edited
open Matrix Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Matrix BigOperators Matrix.Norms.L2Operator
set_option maxHeartbeats 960000
open SoftClock TwinRecord HardRecord BohrSpectralQuantiles BohrBeyEquilibrium BohrThermalEmissionContinuumReturn BohrBeyRigidity
variable {l a C β lo hi Φ M K L q g Ω T F S : ℝ} {D : ℕ}
variable {W : Type*} [MeasurableSpace W]

open SourceLimit
variable {n : ℕ → ℕ} {δ ε η r : ℝ} {k m : ℕ}
variable {H : Type*} [MetricSpace H] [CompactSpace H]
open RecordKernel
variable {R : ℝ} {j : ℕ}


variable (s : Setup) (v : Side) (c : Mesh s.T)

variable (b : ℕ → ℕ)

theorem span_zero (bey : BeyTheorem24) {f : ScoreAt s k} (hf : Span f) :
    Tendsto (diff s v c b f) (lawAt s) (𝓝 0) := by
  induction hf with
  | atom hu hf => exact atom_zero s v c b bey hu hf
  | add _ _ h₁ h₂ =>
    have he := h₁.add h₂
    rw [add_zero] at he
    exact he.congr (fun p => (diff_add _ _ _ _ _ _ _).symm)

theorem score_zero (bey : BeyTheorem24) (f : ScoreAt s k) :
    Tendsto (diff s v c b f) (lawAt s) (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have h : 0 < ε/3 := by positivity
  obtain ⟨g,hg,hgf⟩ := approximate f h
  filter_upwards [Metric.tendsto_nhds.mp (span_zero s v c b bey hg) _ h] with p hp
  rw [Real.dist_eq,sub_zero] at hp ⊢
  have he := diff_add s v c b (g-f) f p
  rw [sub_add_cancel] at he
  have ha := abs_sub (diff s v c b g p) (diff s v c b (g-f) p)
  rw [he,add_sub_cancel_left] at ha
  rw [←he] at ha
  linarith [diff_bound s v c b (g-f) p]

theorem observe_int (f : ScoreAt s k) (d j : ℕ) :
    Integrable (readout s v (c.δ j) (observe s c f j) d) (μ s d) :=
  integrable s v (norm_nonneg f) (s.one_bound c (book (wide s) f) k j)
    (s.one_borel c (book (wide s) f) k j) (c.pos j) d

def expected (f : ScoreAt s k) (d j : ℕ) :=
  ∫ w, readout s v (c.δ j) (observe s c f j) d w ∂μ s d

theorem ordered_zero (bey : BeyTheorem24) (f : ScoreAt s k) :
    Tendsto (s.onSizes fun d j => expected s v c f d j - expected s .base c f d j)
      ordered (𝓝 0) := by
  refine schedules (u:= fun d j => expected s v c f d j - expected s .base c f d j) s.hn
    fun b => ?_
  have hm (v : Side) (d : ℕ) : Measurable (fun w => score s v c b f (d,w)) :=
    measure_result s v (f:=observe s c f (b d)) (s.one_borel c (book (wide s) f) k (b d)) (c.δ (b d)) d
  have he := to_mean (μ:=μ s) (n:=id) (L:=0) (F:=‖f‖+‖f‖) (f:=fun d w => diff s v c b f (d,w))
    (fun d => (hm v d).sub (hm .base d)) (fun d w => diff_bound s v c b f (d,w))
    (score_zero s v c b bey f)
  simp only [sub_zero,id_eq] at he
  refine squeeze_zero_norm (fun d => ?_) he
  rw [Real.norm_eq_abs]
  exact mean_dist (μ s d) (observe_int s v c f d (b d)) (observe_int s .base c f d (b d))

#print axioms span_zero
#print axioms score_zero
#print axioms observe_int
#print axioms expected
#print axioms ordered_zero
end SixBirdsBH.Replica.Gravitational.MarkedLimit.Edited
