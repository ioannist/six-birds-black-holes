import SixBirdsBH.Singularity.OperationalCalibration

/-! Consuming calibrated exit return for the accepted stationary EF sampler.
The last geometric event is selected independently from the actual source
lens, then identified with the actual H9 optional last round. All times here
are Killing-normalized null affine parameters, not an observer's proper time.
The limit is the excluded zero-radius boundary/focusing-bound parameter; it is
not asserted to be a regular caustic or an extension of the spacetime patch. -/
noncomputable section

namespace SixBirdsBH.Singularity.Calibration.Exit

open Sampling Filter Topology
open SixBirdsBH.Research
attribute [local instance] Classical.propDecidable

/-- Independently select the last actual CURRENT geometric acquisition.
The finite search window comes from the spatial mesh, not an H9 last field. -/
def lastIndex (p : Experiment) : Option ℕ :=
  boundedLast (fun j => ∃ x, sourceLens p (sourceTrace p j) = some x) (count p)

/-- Extract the actual last geometric payload through the actual optional
index. No source event is installed at a default index. -/
def lastSample (p : Experiment) : Option GeometricSample :=
  (lastIndex p).bind (fun j => sourceLens p (sourceTrace p j))

/-- Affine timestamp read from the actual source optional last index. The
default is proved unreachable for every positive experiment below. -/
def lastTime (p : Experiment) : ℝ :=
  (((lastIndex p).getD 0 : ℕ):ℝ) * (p.delta/p.kappa)

theorem current_sample_iff (p : Experiment) (j : ℕ) :
    (∃ x, sourceLens p (sourceTrace p j) = some x) ↔ j < count p := by
  rw [source_lens_at_round]
  by_cases hj : j < count p <;> simp [hj]

theorem lastIndex_some (p : Experiment) : lastIndex p = some (count p-1) := by
  unfold lastIndex
  have hN := count_pos p
  apply boundedLast_eq_some _ _
    (fun j hj => (current_sample_iff p j).mp hj) (count p-1)
  · exact (current_sample_iff p _).mpr (by omega)
  · intro j hj hp
    have := (current_sample_iff p j).mp hp
    omega

theorem lastIndex_ne_none (p : Experiment) : lastIndex p ≠ none := by
  rw [lastIndex_some]
  simp

/-- Equality of independently selected geometric and operational last rounds,
rather than a desired last-round equation assumed by the source. -/
theorem lastIndex_eq_H9 (p : Experiment) :
    lastIndex p = lastWholeTarget (RadialExit.run (count p) (count_pos p))
      RadialExit.Cap.area RadialExit.geometricTarget RadialExit.geometric_target_nonempty := by
  rw [lastIndex_some, RadialExit.last_geometric_target]

theorem lastTime_eq_H9 (p : Experiment) :
    lastTime p = RadialExit.actualLastTime p.r0 p.delta p.kappa p.radius_pos p.mesh_pos := by
  unfold lastTime RadialExit.actualLastTime
  rw [lastIndex_eq_H9]
  rfl

theorem lastTime_eq_formula (p : Experiment) :
    lastTime p = RadialExit.lastGeometricTime p.r0 p.delta p.kappa := by
  rw [lastTime_eq_H9, RadialExit.actual_last_time_eq_formula]

/-- A genuine rate for the actual source optional-last timestamp. -/
theorem lastTime_rate (p : Experiment) :
    0 < p.r0/p.kappa-lastTime p ∧
      p.r0/p.kappa-lastTime p ≤ p.delta/p.kappa := by
  rw [lastTime_eq_formula]
  exact RadialExit.normalized_last_target_rate p.r0 p.delta p.kappa
    p.radius_pos p.mesh_pos p.normalization_pos

/-- The actual last source and H9 lenses return the same full regular sample
on the same normalized affine point. Later source rounds have no point. -/
theorem actual_last_event (p : Experiment) :
    ∃ j x, lastIndex p = some j ∧ lastSample p = some x ∧
      sourceLens p (sourceTrace p j) = some x ∧
      stateLens p ((RadialExit.run (count p) (count_pos p)).states j) = some x ∧
      x.position = point p.r0 p.kappa p.v0 p.theta0 p.phi0 (lastTime p) ∧
      x.metricTensor = metric p.M x.position ∧ x.tangent = inward p.kappa ∧
      x.screenFrame = frame p.M x.position ∧ regular x.position ∧
      lastTime p < p.r0/p.kappa ∧
      ∀ i, j < i → sourceLens p (sourceTrace p i) = none := by
  have hN := count_pos p
  have hj : count p-1 < count p := by omega
  have hs : sourceLens p (sourceTrace p (count p-1)) = some (sample p (count p-1)) := by
    rw [source_lens_at_round]
    simp [hj]
  have ht : lastTime p = (((count p-1:ℕ):ℝ)*p.delta/p.kappa) := by
    simp [lastTime, lastIndex_some, mul_div_assoc]
  have hr : regular (sample p (count p-1)).position :=
    acquisition_some_regular p (count p-1) (sample p (count p-1)) (by
      simp [acquisition, (legal_iff_lt_count p (count p-1)).mpr hj])
  refine ⟨count p-1, sample p (count p-1), lastIndex_some p, ?_, hs, ?_, ?_,
    rfl, rfl, rfl, hr, ?_, ?_⟩
  · simp [lastSample, lastIndex_some, hs]
  · rw [actual_state_lens_eq_source]
    exact hs
  · rw [ht]
    exact sample_position_at_affine p _
  · exact sub_pos.mp (lastTime_rate p).1
  · intro i hi
    rw [source_lens_at_round]
    simp [show ¬ i < count p by omega]

/-- Refine only the spatial mesh. The spacetime, initial point, congruence,
stationary Killing scale and acquisition policy remain fixed. -/
def withMesh (p : Experiment) (delta : ℝ) (hd : 0 < delta) : Experiment :=
  { p with delta := delta, mesh_pos := hd }

/-- Every independently supplied positive mesh sequence tending to zero has
convergent ACTUAL geometric optional-last timestamps. No time-limit premise
or monotonic mesh premise is supplied. -/
theorem lastTime_tendsto (p : Experiment) (delta : ℕ → ℝ)
    (hd : ∀ n, 0 < delta n) (hz : Tendsto delta atTop (𝓝 0)) :
    Tendsto (fun n => lastTime (withMesh p (delta n) (hd n)))
      atTop (𝓝 (p.r0/p.kappa)) := by
  have he (n : ℕ) : lastTime (withMesh p (delta n) (hd n)) =
      RadialExit.actualLastTime p.r0 (delta n) p.kappa p.radius_pos (hd n) :=
    lastTime_eq_H9 _
  simp_rw [he]
  exact RadialExit.actual_last_time_tendsto p.r0 p.kappa p.radius_pos
    p.normalization_pos delta hd hz

/-- The original consuming return: actual last geometric event and full
payload, the SAME H9 optional last/time, mesh-error rate and affine-time
convergence, with the zero-radius endpoint explicitly excluded. -/
theorem calibrated_exit_limit (p : Experiment) (delta : ℕ → ℝ)
    (hd : ∀ n, 0 < delta n) (hz : Tendsto delta atTop (𝓝 0)) :
    (∀ n, let q := withMesh p (delta n) (hd n)
      (∃ j x, lastIndex q = some j ∧ lastSample q = some x ∧
        sourceLens q (sourceTrace q j) = some x ∧
        stateLens q ((RadialExit.run (count q) (count_pos q)).states j) = some x ∧
        x.position = point q.r0 q.kappa q.v0 q.theta0 q.phi0 (lastTime q) ∧
        x.metricTensor = metric q.M x.position ∧ x.tangent = inward q.kappa ∧
        x.screenFrame = frame q.M x.position ∧ regular x.position ∧
        lastTime q < q.r0/q.kappa ∧
        ∀ i, j < i → sourceLens q (sourceTrace q i) = none) ∧
      lastIndex q = lastWholeTarget (RadialExit.run (count q) (count_pos q))
        RadialExit.Cap.area RadialExit.geometricTarget RadialExit.geometric_target_nonempty ∧
      lastTime q = RadialExit.actualLastTime q.r0 q.delta q.kappa q.radius_pos q.mesh_pos ∧
      0 < q.r0/q.kappa-lastTime q ∧
      q.r0/q.kappa-lastTime q ≤ delta n/p.kappa) ∧
    Tendsto (fun n => lastTime (withMesh p (delta n) (hd n)))
      atTop (𝓝 (p.r0/p.kappa)) ∧
    ¬ regular (point p.r0 p.kappa p.v0 p.theta0 p.phi0 (p.r0/p.kappa)) := by
  refine ⟨?_, lastTime_tendsto p delta hd hz,
    point_endpoint_not_regular (ne_of_gt p.normalization_pos)⟩
  intro n
  let q := withMesh p (delta n) (hd n)
  exact ⟨actual_last_event q, lastIndex_eq_H9 q, lastTime_eq_H9 q,
    (lastTime_rate q).1, (lastTime_rate q).2⟩

/-- A fixed rational instance, using the accepted finite symbolic source. -/
def rationalWitness : Experiment :=
  rationalExperiment 1 (3/2) (3/8) 1 0 0
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rational_witness_last : lastIndex rationalWitness = some 3 ∧
    lastTime rationalWitness = 9/8 := by
  have hc : count rationalWitness = 4 := by
    norm_num [count, rationalWitness, rationalExperiment, RadialExit.cellCount]
  constructor
  · simpa [hc] using lastIndex_some rationalWitness
  · unfold lastTime
    rw [lastIndex_some, hc]
    norm_num [rationalWitness, rationalExperiment]

#print axioms lastIndex
#print axioms lastSample
#print axioms lastTime
#print axioms current_sample_iff
#print axioms lastIndex_some
#print axioms lastIndex_ne_none
#print axioms lastIndex_eq_H9
#print axioms lastTime_eq_H9
#print axioms lastTime_eq_formula
#print axioms lastTime_rate
#print axioms actual_last_event
#print axioms withMesh
#print axioms lastTime_tendsto
#print axioms calibrated_exit_limit
#print axioms rationalWitness
#print axioms rational_witness_last

end SixBirdsBH.Singularity.Calibration.Exit
