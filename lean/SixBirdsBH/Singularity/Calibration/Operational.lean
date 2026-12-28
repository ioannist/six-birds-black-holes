import SixBirdsBH.Singularity.Calibration.Geodesic
import P287_RADIAL_EXIT_MESH

/-! A declared stationary radial mesh acquisition protocol and its exact H9
encoding. Spatial legality, full geometric payload, and the source dynamics
are defined before reference to the H9 run. A retained receipt does not carry
a current spacetime point. Parameter descriptions are exact symbolic inputs;
no bit-cost or arbitrary-real finite-description theorem is asserted. -/
noncomputable section

namespace SixBirdsBH.Singularity.Calibration
namespace Sampling

open SelfCarried
open SixBirdsBH.Research
attribute [local instance] Classical.propDecidable

/-- Frozen experiment parameters. The mesh is spatial; kappa is the positive
stationary Killing normalization, not a fitted mesh lifetime. -/
structure Experiment where
  M : ℝ
  r0 : ℝ
  delta : ℝ
  kappa : ℝ
  v0 : ℝ
  theta0 : ℝ
  phi0 : ℝ
  radius_pos : 0 < r0
  mesh_pos : 0 < delta
  normalization_pos : 0 < kappa
  angular_regular : Real.sin theta0 ≠ 0
  initially_trapped : r0 < 2*M

def count (p : Experiment) : ℕ := RadialExit.cellCount p.r0 p.delta

theorem count_pos (p : Experiment) : 0 < count p :=
  RadialExit.cell_count_positive p.r0 p.delta p.radius_pos p.mesh_pos

/-- Source legality is positive coordinate radius, with no H9 presence test. -/
def legal (p : Experiment) (j : ℕ) : Prop := 0 < p.r0-(j:ℝ)*p.delta

def spatialPoint (p : Experiment) (j : ℕ) : Coord :=
  ![p.v0, p.r0-(j:ℝ)*p.delta, p.theta0, p.phi0]

/-- Full current sample, rather than only a radius scalar. These are actual
metric, tangent and frame values at the acquired point. -/
structure GeometricSample where
  position : Coord
  metricTensor : Tensor
  tangent : Coord
  screenFrame : Tensor

def sample (p : Experiment) (j : ℕ) : GeometricSample where
  position := spatialPoint p j
  metricTensor := metric p.M (spatialPoint p j)
  tangent := inward p.kappa
  screenFrame := frame p.M (spatialPoint p j)

/-- `none` is the no-point marker. Total coordinate expressions beyond zero
radius are never emitted as geometric events. -/
def acquisition (p : Experiment) (j : ℕ) : Option GeometricSample :=
  if legal p j then some (sample p j) else none

theorem legal_iff_lt_count (p : Experiment) (j : ℕ) : legal p j ↔ j < count p := by
  have hb := RadialExit.radial_mesh_bounds p.r0 p.delta p.radius_pos p.mesh_pos
  change (((count p-1 : ℕ):ℝ)*p.delta < p.r0 ∧
    p.r0 ≤ (count p:ℝ)*p.delta) at hb
  constructor
  · intro hl
    by_contra hn
    have hj : count p ≤ j := by omega
    have hc : (count p:ℝ) ≤ (j:ℝ) := by exact_mod_cast hj
    have hm := mul_le_mul_of_nonneg_right hc (le_of_lt p.mesh_pos)
    dsimp [legal] at hl
    linarith [hb.2]
  · intro hj
    have hj' : j ≤ count p-1 := by omega
    have hc : (j:ℝ) ≤ ((count p-1:ℕ):ℝ) := by exact_mod_cast hj'
    have hm := mul_le_mul_of_nonneg_right hc (le_of_lt p.mesh_pos)
    dsimp [legal]
    linarith [hb.1]

theorem acquisition_none_after (p : Experiment) (j : ℕ) (hj : count p ≤ j) :
    acquisition p j = none := by
  have hn : ¬ legal p j := by rw [legal_iff_lt_count]; omega
  simp [acquisition, hn]

theorem acquisition_none_at_or_after_endpoint (p : Experiment) (j : ℕ)
    (ht : p.r0/p.kappa ≤ (j:ℝ)*p.delta/p.kappa) : acquisition p j = none := by
  have hr := (div_le_div_iff_of_pos_right p.normalization_pos).mp ht
  have hn : ¬ legal p j := by dsimp [legal]; linarith
  simp [acquisition, hn]

theorem acquisition_some_regular (p : Experiment) (j : ℕ) (x : GeometricSample)
    (hx : acquisition p j = some x) : regular x.position := by
  by_cases hl : legal p j
  · have he : sample p j = x := by simpa [acquisition, hl] using hx
    subst x
    exact ⟨by simpa [sample, spatialPoint, legal] using hl,
      by simpa [sample, spatialPoint] using p.angular_regular⟩
  · simp [acquisition, hl] at hx

/-- The independently spatial payload lies on the actual affine geodesic at
the clock fixed by its metric/Killing normalization. -/
theorem sample_position_at_affine (p : Experiment) (j : ℕ) :
    (sample p j).position =
      point p.r0 p.kappa p.v0 p.theta0 p.phi0 ((j:ℝ)*p.delta/p.kappa) := by
  simpa [sample, spatialPoint] using
    (point_at_mesh p.r0 p.kappa p.v0 p.theta0 p.phi0 p.delta j
      (ne_of_gt p.normalization_pos)).symm

theorem sample_payload_at_affine (p : Experiment) (j : ℕ) :
    (sample p j).metricTensor = metric p.M
      (point p.r0 p.kappa p.v0 p.theta0 p.phi0 ((j:ℝ)*p.delta/p.kappa)) ∧
    (sample p j).tangent = inward p.kappa ∧
    (sample p j).screenFrame = frame p.M
      (point p.r0 p.kappa p.v0 p.theta0 p.phi0 ((j:ℝ)*p.delta/p.kappa)) := by
  have hp := sample_position_at_affine p j
  change metric p.M (sample p j).position = _ ∧ _ ∧
    frame p.M (sample p j).position = _
  rw [hp]
  exact ⟨rfl, rfl, rfl⟩

/-- Remaining positive spatial cells, declared independently of capability
lifetimes and of any comparison with an exit clock. -/
def remainingSupport (p : Experiment) (j : ℕ) : Finset ℕ := Finset.Ico j (count p)

theorem mem_remainingSupport (p : Experiment) (j i : ℕ) :
    i ∈ remainingSupport p j ↔ j ≤ i ∧ legal p i := by
  simp [remainingSupport, legal_iff_lt_count]

/-- The source cursor and one-round receipt. A receipt concerns the preceding
acquisition; it is insufficient for a current geometric sample. -/
structure SourceState where
  cursor : ℕ
  receipt : Bool

def sourceInitial : SourceState := ⟨0, true⟩

/-- One acquisition at each positive crossing; the old receipt expires after
one round. At or after the zero-radius boundary no new event is acquired. -/
def sourceStep (p : Experiment) (s : SourceState) : SourceState :=
  ⟨s.cursor+1, decide (legal p s.cursor)⟩

def sourceTrace (p : Experiment) : ℕ → SourceState
  | 0 => sourceInitial
  | j+1 => sourceStep p (sourceTrace p j)

def sourceFires (p : Experiment) (s : SourceState) : Finset Unit :=
  if legal p s.cursor then {()} else ∅

def sourceLens (p : Experiment) (s : SourceState) : Option GeometricSample :=
  if s.receipt = true then acquisition p s.cursor else none

/-- Rule grammar of the declared sampler: positive cell support is both the
premise and realizer; acquisition emits a screen receipt and no new cell. -/
def acquisitionRules : Rules RadialExit.Cap Unit where
  premises _ := {RadialExit.Cap.area}
  output _ := RadialExit.Cap.screen
  realizer _ := RadialExit.Cap.area

theorem acquisition_rules_eq : acquisitionRules = RadialExit.rules := rfl

/-- The area value counts independently remaining spatial cells. -/
def encode (p : Experiment) (s : SourceState) : State RadialExit.Cap := fun c =>
  match c with
  | RadialExit.Cap.area => (remainingSupport p s.cursor).card
  | RadialExit.Cap.screen => if s.receipt = true then 1 else 0

theorem encode_initial (p : Experiment) :
    encode p sourceInitial = (RadialExit.system (count p) (count_pos p)).init RadialExit.seed := by
  funext c
  cases c <;> simp [encode, sourceInitial, remainingSupport, Operational.init,
    RadialExit.system, RadialExit.seed]

/-- Enablement and the maximal crossing policy arise from positive source
crossings, rather than a desired target-presence trace. -/
theorem source_fires_eq_enabled (p : Experiment) (s : SourceState) :
    sourceFires p s = (RadialExit.system (count p) (count_pos p)).enabled (encode p s) := by
  by_cases hl : legal p s.cursor
  · have hc := (legal_iff_lt_count p s.cursor).mp hl
    have ha : 0 < count p-s.cursor := by omega
    simp [sourceFires, hl, Operational.enabled, Operational.present,
      RadialExit.system, RadialExit.rules, Rules.realizedPremises, encode, remainingSupport, ha]
  · have hc : count p ≤ s.cursor := by
      have := (legal_iff_lt_count p s.cursor).not.mp hl
      omega
    have ha : count p-s.cursor = 0 := by omega
    simp [sourceFires, hl, Operational.enabled, Operational.present,
      RadialExit.system, RadialExit.rules, Rules.realizedPremises, encode, remainingSupport, ha]

/-- Actual one-step commuting square, including receipt expiry at the first
step that has no positive source crossing. -/
theorem encode_source_step (p : Experiment) (s : SourceState) :
    encode p (sourceStep p s) =
      (RadialExit.system (count p) (count_pos p)).step (encode p s)
        ((RadialExit.system (count p) (count_pos p)).enabled (encode p s)) ∅ := by
  funext c
  cases c with
  | area =>
    simp [encode, sourceStep, remainingSupport, Operational.step, RadialExit.system, RadialExit.rules]
    omega
  | screen =>
    rw [RadialExit.step_screen]
    by_cases hl : legal p s.cursor
    · have hc := (legal_iff_lt_count p s.cursor).mp hl
      have ha : 0 < count p-s.cursor := by omega
      simp [encode, sourceStep, remainingSupport, hl, ha]
    · have hc : count p ≤ s.cursor := by
        have := (legal_iff_lt_count p s.cursor).not.mp hl
        omega
      have ha : count p-s.cursor = 0 := by omega
      cases hr : s.receipt <;>
        simp [encode, sourceStep, remainingSupport, hl, ha, hr]

theorem encode_source_trace (p : Experiment) (j : ℕ) :
    encode p (sourceTrace p j) = (RadialExit.run (count p) (count_pos p)).states j := by
  induction j with
  | zero => simpa [sourceTrace] using encode_initial p
  | succ j ih =>
    change encode p (sourceStep p (sourceTrace p j)) = _
    rw [encode_source_step, ih, (RadialExit.run (count p) (count_pos p)).successor]
    rfl

/-- The geometric lens is defined on actual H9 state: positive remaining
support and a current receipt are both required. Cursor recovery is guarded
by that requirement; no endpoint point is recovered from a screen alone. -/
def stateLens (p : Experiment) (s : State RadialExit.Cap) : Option GeometricSample :=
  if 0 < s RadialExit.Cap.area ∧ 0 < s RadialExit.Cap.screen then
    some (sample p (count p-s RadialExit.Cap.area)) else none

theorem encoded_lens (p : Experiment) (s : SourceState) :
    stateLens p (encode p s) = sourceLens p s := by
  cases hr : s.receipt with
  | false => simp [stateLens, encode, sourceLens, hr]
  | true =>
    by_cases hl : legal p s.cursor
    · have hc := (legal_iff_lt_count p s.cursor).mp hl
      have ha : 0 < count p-s.cursor := by omega
      have hj : count p-(count p-s.cursor) = s.cursor := by omega
      simp [stateLens, encode, remainingSupport, sourceLens, acquisition,
        hr, hl, ha, hj]
    · have hc : count p ≤ s.cursor := by
        have := (legal_iff_lt_count p s.cursor).not.mp hl
        omega
      have ha : count p-s.cursor = 0 := by omega
      simp [stateLens, encode, remainingSupport, sourceLens, acquisition, hr, hl, ha]

theorem source_trace_cursor (p : Experiment) (j : ℕ) :
    (sourceTrace p j).cursor = j := by
  induction j with
  | zero => rfl
  | succ j ih => simpa [sourceTrace, sourceStep] using congrArg Nat.succ ih

theorem source_trace_receipt (p : Experiment) (j : ℕ) :
    (sourceTrace p j).receipt = decide (j ≤ count p) := by
  cases j with
  | zero => simp [sourceTrace, sourceInitial]
  | succ j =>
    change decide (legal p (sourceTrace p j).cursor) = decide (j+1 ≤ count p)
    rw [source_trace_cursor, legal_iff_lt_count]
    by_cases hj : j < count p
    · have hj' : j+1 ≤ count p := by omega
      simp [hj, hj']
    · have hj' : ¬ j+1 ≤ count p := by omega
      simp [hj, hj']

theorem source_lens_at_round (p : Experiment) (j : ℕ) :
    sourceLens p (sourceTrace p j) =
      if j < count p then some (sample p j) else none := by
  simp only [sourceLens, source_trace_receipt, source_trace_cursor, acquisition,
    legal_iff_lt_count]
  by_cases hj : j < count p
  · simp [hj, Nat.le_of_lt hj]
  · by_cases hj' : j ≤ count p <;> simp [hj, hj']

/-- The full current metric/point/tangent/frame lens agrees at EVERY round,
including every absent round, with the independent source protocol. -/
theorem actual_state_lens_eq_source (p : Experiment) (j : ℕ) :
    stateLens p ((RadialExit.run (count p) (count_pos p)).states j) =
      sourceLens p (sourceTrace p j) := by
  rw [← encode_source_trace, encoded_lens]

theorem actual_lens_at_round (p : Experiment) (j : ℕ) :
    stateLens p ((RadialExit.run (count p) (count_pos p)).states j) =
      if j < count p then some (sample p j) else none := by
  rw [actual_state_lens_eq_source, source_lens_at_round]

/-- Faithful current-lens recognition of the actual whole H9 target for this
declared sampler family. Both directions use the constructed trajectory. -/
theorem geometric_target_iff_current_sample (p : Experiment) (j : ℕ) :
    RadialExit.geometricTarget ⊆
      (RadialExit.system (count p) (count_pos p)).present
        ((RadialExit.run (count p) (count_pos p)).states j) ↔
    ∃ x, stateLens p ((RadialExit.run (count p) (count_pos p)).states j) = some x := by
  rw [RadialExit.geometric_target_present_iff, actual_lens_at_round]
  by_cases hj : j < count p <;> simp [hj]

/-- Exact distinction at the first absent round: a receipt survives, while
neither the source nor the operational geometric lens emits a point. -/
theorem endpoint_receipt_without_point (p : Experiment) :
    (RadialExit.run (count p) (count_pos p)).states (count p) RadialExit.Cap.screen = 1 ∧
    acquisition p (count p) = none ∧
    stateLens p ((RadialExit.run (count p) (count_pos p)).states (count p)) = none := by
  refine ⟨?_, acquisition_none_after p _ (le_refl _), ?_⟩
  · rw [RadialExit.screen_remaining]
    simp
  · rw [actual_lens_at_round]
    simp

theorem actual_lens_absorbing_absence (p : Experiment) (j : ℕ) (hj : count p ≤ j) :
    stateLens p ((RadialExit.run (count p) (count_pos p)).states j) = none := by
  rw [actual_lens_at_round]
  simp [show ¬ j < count p by omega]

/-- A concrete finite symbolic parameter family: six rational inputs and the
single fixed angle pi/2. This does not assert finite encoding of arbitrary
real inputs, or a quantum implementation/measurement tariff. -/
def rationalExperiment (M r0 delta kappa v0 phi0 : ℚ)
    (hr : 0 < r0) (hd : 0 < delta) (hk : 0 < kappa) (ht : r0 < 2*M) : Experiment where
  M := (M:ℝ)
  r0 := (r0:ℝ)
  delta := (delta:ℝ)
  kappa := (kappa:ℝ)
  v0 := (v0:ℝ)
  theta0 := Real.pi/2
  phi0 := (phi0:ℝ)
  radius_pos := by exact_mod_cast hr
  mesh_pos := by exact_mod_cast hd
  normalization_pos := by exact_mod_cast hk
  angular_regular := by simp
  initially_trapped := by exact_mod_cast ht

theorem rational_sampler_current_lens (M r0 delta kappa v0 phi0 : ℚ)
    (hr : 0 < r0) (hd : 0 < delta) (hk : 0 < kappa) (ht : r0 < 2*M) (j : ℕ) :
    let p := rationalExperiment M r0 delta kappa v0 phi0 hr hd hk ht
    stateLens p ((RadialExit.run (count p) (count_pos p)).states j) =
      if j < count p then some (sample p j) else none := by
  exact actual_lens_at_round _ _

#print axioms Experiment
#print axioms count
#print axioms count_pos
#print axioms legal
#print axioms spatialPoint
#print axioms GeometricSample
#print axioms sample
#print axioms acquisition
#print axioms legal_iff_lt_count
#print axioms acquisition_none_after
#print axioms acquisition_none_at_or_after_endpoint
#print axioms acquisition_some_regular
#print axioms sample_position_at_affine
#print axioms sample_payload_at_affine
#print axioms remainingSupport
#print axioms mem_remainingSupport
#print axioms SourceState
#print axioms sourceInitial
#print axioms sourceStep
#print axioms sourceTrace
#print axioms sourceFires
#print axioms sourceLens
#print axioms acquisitionRules
#print axioms acquisition_rules_eq
#print axioms encode
#print axioms encode_initial
#print axioms source_fires_eq_enabled
#print axioms encode_source_step
#print axioms encode_source_trace
#print axioms stateLens
#print axioms encoded_lens
#print axioms source_trace_cursor
#print axioms source_trace_receipt
#print axioms source_lens_at_round
#print axioms actual_state_lens_eq_source
#print axioms actual_lens_at_round
#print axioms geometric_target_iff_current_sample
#print axioms endpoint_receipt_without_point
#print axioms actual_lens_absorbing_absence
#print axioms rationalExperiment
#print axioms rational_sampler_current_lens

end Sampling
end SixBirdsBH.Singularity.Calibration
