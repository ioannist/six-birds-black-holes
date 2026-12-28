import SixBirdsBH.Replica.Gravitational.CenteredEditClass

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.CenteredEdit
open Matrix Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Matrix BigOperators Matrix.Norms.L2Operator
set_option maxHeartbeats 960000
open SoftClock TwinRecord HardRecord BohrSpectralQuantiles BohrBeyEquilibrium BohrThermalEmissionContinuumReturn BohrBeyRigidity
variable {l a C β lo hi Φ M K L q g Ω T F S : ℝ} {D : ℕ}
variable {W : Type*} [MeasurableSpace W]

open SourceLimit
variable {n : ℕ → ℕ} {δ ε η r : ℝ} {k m : ℕ}

open MarkedLimit
variable {P Q G U V : ℝ} {X Y Z : Coupling D}


variable {s : Setup} {f g : Action} {c : Cost}

abbrev RV := ℕ → World → ℂ
def value (s : Setup) (f : Action) (v : Edited.Side) : RV :=
  fun d w => (eval s f v d w).trace
def bias (s : Setup) (f : Action) (d : ℕ) :=
  (darkRef s f d).trace - (ref s f d).trace
def rest (s : Setup) (f : Action) (p : Bool) : RV :=
  fun d w => value s f (side p) d w - value s f .base d w - bias s f d

theorem Paid.measure (h : Paid s f c) (v : Edited.Side) (d : ℕ) :
    Measurable (value s f v d) := measurable_trace (h.meas _ _)

theorem Paid.sample (h : Paid s f c) (v : Edited.Side) (hd : 2 ≤ D) :
    ∀ᵐ w ∂μ s D, ‖value s f v D w‖ ≤ D*c D w := by
  filter_upwards [Edited.slope s D] with w hw
  refine (dim (eval s f v D w)).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  cases v
  · exact (h.estimate D hd w hw false).base.live
  · exact (h.estimate D hd w hw false).edit.live
  · exact (h.estimate D hd w hw true).edit.live

theorem Paid.moment (h : Paid s f c) (v : Edited.Side) (hd : 2 ≤ D) (p : ℕ) :
    Integrable (fun w => ‖value s f v D w‖^p) (μ s D) := by
  refine (((h.price.power p).integral.1 D hd).const_mul ((D:ℝ)^p)).mono'
    (((h.measure v D).norm.pow_const _).aestronglyMeasurable) ?_
  filter_upwards [h.sample v hd] with w hw
  rw [Real.norm_of_nonneg (by positivity),←mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) hw p

theorem Covered.lp (h : Covered s f) (v : Edited.Side) (hd : 2 ≤ D) :
    MemLp (value s f v D) 2 (μ s D) := by
  obtain ⟨c,hc⟩ := h
  exact (memLp_two_iff_integrable_sq_norm (hc.measure v D).aestronglyMeasurable).mpr
    (hc.moment v hd 2)

theorem Covered.rest_lp (h : Covered s f) (p : Bool) (hd : 2 ≤ D) :
    MemLp (rest s f p D) 2 (μ s D) :=
  ((h.lp (side p) hd).sub (h.lp .base hd)).sub (memLp_const (bias s f D))

theorem Paid.trace_change (h : Paid s f c) (p : Bool) (hd : 2 ≤ D) :
    ∀ᵐ w ∂μ s D, ‖rest s f p D w‖ ≤ c D w * width s D w := by
  filter_upwards [Edited.slope s D] with w hw
  simpa only [Matrix.trace_sub] using (h.estimate D hd w hw p).shift.change.trace

theorem Paid.reference (h : Paid s f c) (hd : 2 ≤ D) :
    ∀ᵐ w ∂μ s D, ‖bias s f D‖ ≤ c D w := by
  filter_upwards [Edited.slope s D] with w hw
  simpa only [Matrix.trace_sub] using (h.estimate D hd w hw false).shift.ref.trace

#print axioms value
#print axioms bias
#print axioms rest
#print axioms Paid.measure
#print axioms Paid.sample
#print axioms Paid.moment
#print axioms Covered.lp
#print axioms Covered.rest_lp
#print axioms Paid.trace_change
#print axioms Paid.reference
end SixBirdsBH.Replica.Gravitational.CenteredEdit
