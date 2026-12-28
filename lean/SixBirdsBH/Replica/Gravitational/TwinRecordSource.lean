import SixBirdsBH.Replica.Gravitational.TwinRecordSpectral

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.TwinRecord
open Matrix Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Matrix BigOperators Matrix.Norms.L2Operator
set_option maxHeartbeats 320000
open SoftClock HardRecord BohrSpectralQuantiles BohrBeyEquilibrium BohrThermalEmissionContinuumReturn BohrBeyRigidity
variable {l a C β lo hi Φ M K L q g Ω T F S : ℝ} {D : ℕ}

/-- The extra scalar is independent of the two Gaussian fields and wall. -/
abbrev MeasureSpaceOf (h : 0 < l) (ha : 0 < a) (d : ℕ) :=
  (law h ha d).prod plusBohrSplitMeasure

structure Reference (d : ℕ) where
  r : ListOf d
  e : ListOf d
  W : Matrix.unitaryGroup (Fin d) ℂ

def Bp (h : 0 < l) (ha : 0 < a) (R : Reference D) :=
  byValues (law h ha D) (oldLevel l R.r) (off l R.e R.W) l a

def trial (h : 0 < l) (ha : 0 < a) (C : ℝ) (R : Reference D) (w : Sample × ℝ) :=
  build l a C (readRaw D w.1) w.2 (Bp h ha R w.1)

theorem projection (h : 0 < l) (ha : 0 < a) (hd : 2 ≤ D) :
    MeasurePreserving (Prod.map (readRaw D) id) (MeasureSpaceOf h ha D) (spectral l D) :=
  (raw_law h ha hd).prod (MeasurePreserving.id plusBohrSplitMeasure)

theorem uniform_tail (h : 0 < l) (ha : 0 < a) {η : ℝ} (hη : 0 < η) :
    ∃ M : ℝ, 0 < M ∧ ∀ d (R : Reference d), 2 ≤ d →
      (MeasureSpaceOf h ha d).real
      {w | M < ‖selectedBohrCoupling (canonicalHeatQ l) (Bp h ha R w.1)‖} ≤ η := by
  let M := Real.sqrt (M₂ l a / η + 1)
  have hc : 0 ≤ M₂ l a := sq_nonneg _
  have hp : 0 < M := by unfold M; positivity
  have ht : M₂ l a ≤ M^2 * η := by
    rw [show M^2 = M₂ l a / η + 1 from Real.sq_sqrt (by positivity),
        add_mul,div_mul_cancel₀ _ hη.ne']
    linarith
  refine ⟨M,hp,fun d R hd => ?_⟩
  let μ := law h ha d
  let O := physical h ha R.r R.e R.W
  let bad := {w : Sample | M < ‖O w‖}
  have hm := joint_price h ha R.r R.e R.W
  have hu : μ.real bad ≤ η := by
    let s := {w : Sample | ENNReal.ofReal (M^2) ≤ ENNReal.ofReal (‖O w‖^2)}
    have hs : bad ⊆ s := fun w hw => ENNReal.ofReal_le_ofReal
      (pow_le_pow_left₀ hp.le (le_of_lt (show M < ‖O w‖ from hw)) 2)
    have h₁ : ENNReal.ofReal (M^2) * μ s ≤ ENNReal.ofReal (M₂ l a) :=
      (mul_meas_ge_le_lintegral (ENNReal.measurable_ofReal.comp (hm.1.pow_const 2)) _).trans hm.2
    have h₂ := ENNReal.toReal_mono ENNReal.ofReal_ne_top h₁
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (sq_nonneg _),ENNReal.toReal_ofReal hc] at h₂
    exact (measureReal_mono hs).trans ((mul_le_mul_iff_right₀ (sq_pos_of_pos hp)).mp
      (h₂.trans ht))
  have hf := measurePreserving_fst (μ := μ) (ν := plusBohrSplitMeasure)
  refine le_trans ?_ hu
  have he : O = fun w => selectedBohrCoupling (canonicalHeatQ l) (Bp h ha R w) := by
    funext w
    exact if_pos hd
  unfold bad
  rw [he]
  exact ENNReal.toReal_mono (measure_ne_top μ _) (hf.measure_preimage_le _)

#print axioms projection
#print axioms uniform_tail
end SixBirdsBH.Replica.Gravitational.TwinRecord
