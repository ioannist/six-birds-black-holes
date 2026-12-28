import SixBirdsBH.Replica.Gravitational.EditedSample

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


variable (s : Setup) (v : Side)

local instance : MeasurableSpace (Coupling D) := borel _
local instance : BorelSpace (Coupling D) := ⟨rfl⟩

theorem data (d : ℕ) : Measurable (level s v d) ∧ Measurable (link s v d) := by
  let E (w : World) := energy s.l s.a s.C₀ (readRaw d w.1)
  let B (w : World) := Bp s.h s.ha (s.R d) w.1
  have he : Measurable E := (hard_meas s.h s.a s.C₀ d).comp measurable_fst
  have hb : Measurable B := (Bp_meas s.h s.ha (s.R d)).comp measurable_fst
  have hd : Measurable (fun w => darkBohrEnergy (E w)) := by
    refine measurable_pi_lambda _ fun i => ?_
    unfold darkBohrEnergy
    split <;> first | exact measurable_const | exact (measurable_pi_apply i).comp he
  have hk : Measurable (fun w => darkBohrCoupling (B w)) := by
    refine entries (fun i j => ?_)
    unfold darkBohrCoupling
    split <;> first | exact measurable_const | exact (RecordKernel.entry i j).comp hb
  have hp : Measurable (fun w => plusBohrEnergy (E w) s.Φ w.2) :=
    measurable_pi_lambda _ fun i => ((measurable_pi_apply i).comp hd).add
      ((measurable_const.mul measurable_snd).mul measurable_const)
  have hl : Measurable (fun w => plusBohrCoupling (B w)) :=
    entries fun i j => ((RecordKernel.entry i j).comp hk).add measurable_const
  cases v
  · exact ⟨he,selected_meas _ hb⟩
  · exact ⟨hd,selected_meas _ hk⟩
  · exact ⟨hp,selected_meas _ hl⟩

theorem measure_result {f : ℝ → Tape m → ℝ} (hb : JointBorel f) (δ : ℝ) (d : ℕ) :
    Measurable (readout s v δ f d) :=
  (measured (data s v d).1 (data s v d).2 s.g δ s.hΩ
    (gibbs_meas (data s v d).1 s.β s.J) hb).1

theorem bound {f : ℝ → Tape m → ℝ} (hF : 0 ≤ F) (hf : ∀ e r, |f e r| ≤ F)
    (hδ : 0 ≤ δ) (d : ℕ) (w : World) :
    |readout s v δ f d w| ≤ F := by
  rcases d.eq_zero_or_pos with hd | hd
  · subst d; simp [readout,jointBorn,hF]
  have hp := normalized s.β (level s v d w) s.J
  exact (joint_bounds (level s v d w) (link s v d w) (g := s.g)
    s.hΩ hδ hF _ hp.1 (hp.2 hd) hf).1

theorem integrable {f : ℝ → Tape m → ℝ} (hF : 0 ≤ F) (hf : ∀ e r, |f e r| ≤ F)
    (hb : JointBorel f) (hδ : 0 ≤ δ) (d : ℕ) :
    Integrable (readout s v δ f d) (μ s d) :=
  (integrable_const F).mono' (measure_result s v hb δ d).aestronglyMeasurable
    (Eventually.of_forall (bound s v hF hf hδ d))

theorem base (δ : ℝ) (f : ℝ → Tape m → ℝ) (d : ℕ) (hd : 2 ≤ d) :
    (∫ w, readout s .base δ f d w ∂μ s d) = ∫ w, s.Q δ f d w ∂s.μ d := by
  have hu : readout s .base δ f d = fun w => s.Q δ f d w.1 := by
    funext w
    simp only [Setup.Q,Setup.B,physical,if_pos hd]
    rfl
  rw [hu]
  change (∫ w, s.Q δ f d w.1 ∂(s.μ d).prod plusBohrSplitMeasure) = _
  rw [integral_fun_fst]
  simp

#print axioms data
#print axioms measure_result
#print axioms bound
#print axioms integrable
#print axioms base
end SixBirdsBH.Replica.Gravitational.MarkedLimit.Edited
