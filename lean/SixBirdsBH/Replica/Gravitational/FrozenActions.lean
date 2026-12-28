import SixBirdsBH.Replica.Gravitational.FrozenProbes

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.SourceLimit
open Matrix Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Matrix BigOperators Matrix.Norms.L2Operator
set_option maxHeartbeats 480000
open SoftClock TwinRecord HardRecord BohrSpectralQuantiles BohrBeyEquilibrium BohrThermalEmissionContinuumReturn BohrBeyRigidity
variable {l a C β lo hi Φ M K L q g Ω T F S : ℝ} {D : ℕ}
variable {W : Type*} [MeasurableSpace W]

/-- The probability GNS module regarded as a real normed space.
`difference` is left multiplication by A minus right multiplication by A. -/
structure Actions (l : ℝ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  read : Probe l → E
  difference : E →L[ℝ] E
  minus : ∀ p q, read (.minus p q) = read p - read q
  scale : ∀ c p, read (.scale c p) = c • read p
  commute : ∀ p, read p.comm = difference (read p)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def Actions.mass (A : Actions l E) (p : Probe l) := ‖A.read p‖^2

def outerDiff (l : ℝ) : SquareTest l :=
  ⟨fun p => p.1.val - p.2.val,by fun_prop⟩

/-- Left and right spectral actions on the cyclic subspace of a vector.
No convergence or diagonal estimates occur in this interface. -/
structure Chart (h : 0 < l) (A : Actions l E) (X : Probe l) where
  vector : SquareTest l →ₗ[ℝ] E
  start : vector 1 = A.read X
  difference : ∀ f, A.difference (vector f) = vector (outerDiff l * f)
  measure : Measure (ℝ × ℝ)
  finite : IsFiniteMeasure measure
  absolute : measure ≪ roots h
  norm_sq : ∀ f, ‖vector f‖^2 = ∫ p, f (point h p.1,point h p.2)^2 ∂measure

def attenuation (l : ℝ) : SquareTest l :=
  1 - (1 / (1 + 4*(bohrRawRadius l)^2)) • (outerDiff l * outerDiff l)

namespace Chart

variable {h : 0 < l} {A : Actions l E} {X : Probe l} (Y : Chart h A X)

include Y in
theorem read_filter (m : ℕ) :
    A.read (X.repeatFilter m) = Y.vector (attenuation l ^ m) := by
  induction m with
  | zero => rw [pow_zero,Y.start]; rfl
  | succ m ih =>
    rw [Probe.repeatFilter,Probe.attenuate,A.minus,A.scale,A.commute,A.commute,ih,
      Y.difference,Y.difference, pow_succ' (attenuation l) m]
    conv_rhs => rw [attenuation,sub_mul,one_mul,smul_mul_assoc,mul_assoc,map_sub,map_smul]
    rfl

theorem test_mass (m : ℕ) :
    A.mass (X.repeatFilter m) = ∫ p, (damp l p ^ m)^2 ∂Y.measure := by
  rw [Actions.mass,Y.read_filter,Y.norm_sq]
  refine integral_congr_ae ?_
  filter_upwards [Y.absolute.ae_le (diffuse h)] with p hp
  have x : (point h p.1).val = p.1 := by rw [point,projIcc_of_mem _ (abs_le.mp hp.1)]
  have y : (point h p.2).val = p.2 := by rw [point,projIcc_of_mem _ (abs_le.mp hp.2.1)]
  have he : attenuation l (point h p.1,point h p.2) = damp l p := by
    simp only [attenuation,ContinuousMap.sub_apply,ContinuousMap.one_apply,
      ContinuousMap.smul_apply,smul_eq_mul,ContinuousMap.mul_apply,outerDiff,
      ContinuousMap.coe_mk,x,y,damp]
    ring
  simp only [ContinuousMap.pow_apply,he]

include Y in
theorem filtered_limit :
    Tendsto (fun m => A.mass (X.repeatFilter m)) atTop (𝓝 0) := by
  letI := Y.finite
  simp_rw [Y.test_mass]
  exact decay h Y.absolute

include Y in
theorem pinch_limit {R : ∀ d, Reference d} {n : ℕ → ℕ} (hw : SourceWords h R n A.mass) :
    Tendsto (fun j => diagonalMass (X.eval h (R (n j)))) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨m,hm⟩ := (Y.filtered_limit.eventually_lt_const hε).exists
  filter_upwards [(hw (X.repeatFilter m)).eventually_lt_const hm] with j hj
  rw [dist_zero_right,Real.norm_of_nonneg (by unfold diagonalMass; positivity)]
  exact (Probe.pinch h _ X m).trans_lt hj

end Chart

#print axioms Chart.read_filter
#print axioms Chart.test_mass
#print axioms Chart.filtered_limit
#print axioms Chart.pinch_limit
end SixBirdsBH.Replica.Gravitational.SourceLimit
