import SixBirdsBH.Thermodynamics.Norm.Units
import SixBirdsBH.Thermodynamics.Work.Source
import SixBirdsBH.SoftHair.Greybody.Kernel
import SixBirdsBH.Singularity.CurvatureReturn

/-! Typed component translations on the ACTUAL accepted Stage 2 sources.

These are distinct source families, not an asserted common evaporating source.
Natural-log shell entropy, physical inverse-temperature units, BMS action
coordinates and extended curvature retain their different carriers. The
absolute C4 coefficient, physical observer/resources, continuum replica and
global/evaporation recognition are not assigned numerical error values here.
The curvature decoder retains infinity even when its bounded encoding is zero.
-/
noncomputable section
open Filter Topology
open scoped ENNReal

namespace SixBirdsBH.Closure.Translation.Stage2

section Temperature
open SixBirdsBH.Thermodynamics Shells Norm Work

/-- Actual converted source inverse temperature versus the proposed physical
coefficient, in entropy/energy units. Physical source recognition is separate. -/
def temperatureResidual (a mu sigma G hbar M : ℝ) : ℝ :=
  |physicalBeta a mu sigma M - 8*Real.pi*G*M/hbar|

/-- Independent physical coefficient equation, not a residual definition. -/
def TemperatureTarget (a mu sigma G hbar M : ℝ) : Prop :=
  physicalBeta a mu sigma M = 8*Real.pi*G*M/hbar

theorem temperature_zero_iff (a mu sigma G hbar M : ℝ) :
    temperatureResidual a mu sigma G hbar M=0 ↔ TemperatureTarget a mu sigma G hbar M := by
  simp only [temperatureResidual,TemperatureTarget,abs_eq_zero,sub_eq_zero]

/-- Exact calibration equivalence, with all unit/geometry hypotheses kept.
It DOES NOT supply the missing absolute entropy/area coefficient. -/
theorem temperature_zero_iff_area (a areaScale energyScale entropyScale G hbar M : ℝ)
    (ha : 0 < a) (halpha : 0 < areaScale) (hmu : 0 < energyScale) (hG : 0 < G)
    (hhbar : 0 < hbar) (hM : M ≠ 0) (hgeometry : areaScale = G^2*energyScale^2) :
    temperatureResidual a energyScale entropyScale G hbar M=0 ↔
      physicalAreaDensity areaScale entropyScale a=1/(4*G*hbar) := by
  exact (temperature_zero_iff a energyScale entropyScale G hbar M).trans
    (physicalBeta_hawking_iff a areaScale energyScale entropyScale G hbar M
      ha halpha hmu hG hhbar hM hgeometry)

variable {K C : ℕ}

/-- Work is charged at the accepted ordered radial-then-charge chord. -/
def entropyWork (a h : ℝ) (i : Fin K) (q0 q1 : Fin (C+1)) : ℝ :=
  directionalInverseTemperature a h i q0 *
    (mass a h (i.succ,q1)-mass a h (i.castSucc,q0)-
      finitePotential (radius a (i.succ,q0))
        (charge h (i.castSucc,q0)) (charge h (i.succ,q1))*
        (charge h (i.succ,q1)-charge h (i.castSucc,q0)))

def FirstLawTarget (a h : ℝ) (i : Fin K) (q0 q1 : Fin (C+1)) : Prop :=
  entropy (i.succ,q1)-entropy (i.castSucc,q0)=entropyWork a h i q0 q1

def firstLawResidual (a h : ℝ) (i : Fin K) (q0 q1 : Fin (C+1)) : ℝ :=
  |entropy (i.succ,q1)-entropy (i.castSucc,q0)-entropyWork a h i q0 q1|

theorem firstLaw_zero_iff (a h : ℝ) (i : Fin K) (q0 q1 : Fin (C+1)) :
    firstLawResidual a h i q0 q1=0 ↔ FirstLawTarget a h i q0 q1 := by
  simp only [firstLawResidual,FirstLawTarget,abs_eq_zero,sub_eq_zero]

/-- The independently constructed original shell source earns this zero.
No endpoint-potential replacement or charge-dependent reference is made. -/
theorem actual_firstLaw_zero (a h : ℝ) (ha : 0<a)
    (i : Fin K) (q0 q1 : Fin (C+1))
    (houter : |charge h (i.castSucc,q0)|<radius a (i.castSucc,q0)) :
    firstLawResidual a h i q0 q1=0 := by
  apply (firstLaw_zero_iff a h i q0 q1).mpr
  exact source_finite_entropy_first_law a h ha i q0 q1 houter

end Temperature

section SoftHair
open SixBirdsBH.SoftHair.BMS

/-- Actual finite decoder parameter error, in the declared retarded-time
coordinate units, rather than a continuum probability or entropy rate. -/
def parameterResidual (j : ℕ) (f : Supertranslation) (x : Sphere) : ℝ :=
  |quantizedParameter j f x-f x|

/-- Independent target uses actual actions at every time and sphere point. -/
def ActionTarget (j : ℕ) (f : Supertranslation) : Prop :=
  ∀ p : ℝ × Sphere,decodedNullShift j (encodeField j f) p=nullShift f p

theorem action_zero_iff (j : ℕ) (f : Supertranslation) :
    (∀ x,parameterResidual j f x=0) ↔ ActionTarget j f := by
  constructor
  · intro hz p
    have h := (abs_eq_zero.mp (hz p.2))
    apply Prod.ext
    · change p.1+quantizedParameter j f p.2=p.1+f p.2
      exact congrArg (fun z : ℝ => p.1+z) (sub_eq_zero.mp h)
    · rfl
  · intro h x
    have he := congrArg Prod.fst (h (0,x))
    change |quantizedParameter j f x-f x|=0
    apply abs_eq_zero.mpr
    exact sub_eq_zero.mpr (by simpa only [decodedNullShift,nullShift,quantizedParameter,zero_add] using he)

/-- Finite tolerance compares the two actual actions. Its translation below
is to parameter residuals, not to an installed desired action. -/
def ApproximateAction (j : ℕ) (f : Supertranslation) (epsilon : ℝ) : Prop :=
  0≤epsilon ∧ ∀ p : ℝ × Sphere,
    dist (decodedNullShift j (encodeField j f) p).1 (nullShift f p).1≤epsilon

theorem action_tolerance_iff (j : ℕ) (f : Supertranslation) (epsilon : ℝ) :
    ApproximateAction j f epsilon ↔
      0≤epsilon ∧ ∀ x,parameterResidual j f x≤epsilon := by
  have he (p : ℝ × Sphere) :
      dist (decodedNullShift j (encodeField j f) p).1 (nullShift f p).1=
        parameterResidual j f p.2 := by
    simp only [decodedNullShift,nullShift,dist_add_left,Real.dist_eq,parameterResidual,quantizedParameter]
  simp_rw [ApproximateAction,he]
  constructor
  · rintro ⟨h0,h⟩
    exact ⟨h0,fun x => h (0,x)⟩
  · rintro ⟨h0,h⟩
    exact ⟨h0,fun p => h p.2⟩

/-- Actual accepted uniform action return earns every positive tolerance.
No normalized stationary continuum measure or derivative limit is inferred. -/
theorem actual_action_tolerance (f : Supertranslation) (epsilon : ℝ) (he : 0<epsilon) :
    ∀ᶠ j in atTop,ApproximateAction j f epsilon := by
  filter_upwards [Metric.tendstoUniformly_iff.mp (decoded_action_uniform_return f) epsilon he]
    with j hj
  exact ⟨he.le,fun p => by simpa only [dist_comm] using (hj p).le⟩

end SoftHair

section Curvature
open SixBirdsBH.Singularity.Calibration.Sampling
open SixBirdsBH.Singularity.Curvature
open SixBirdsBH.Singularity.Curvature.BoundaryCompletion

/-- Decode the actual source-density curvature readout. Its value carrier
contains infinity; zero bounded encoding is never used as zero raw curvature. -/
def curvatureValue (p : Experiment) (j : ℕ) (b : Bool) : ℝ≥0∞ :=
  decodeCurvature (ENNReal.ofReal (boundedCurvature p j b))

theorem curvature_value_return (p : Experiment) (j : ℕ) (b : Bool) :
    curvatureValue p j b=ENNReal.ofReal (meanCurvature p j b) :=
  actual_bounded_decoding p j b

theorem curvature_value_limit (p : Experiment) (b : Bool) :
    Tendsto (fun j => curvatureValue p j b) atTop (𝓝 ∞) := by
  simp_rw [curvature_value_return]
  exact ENNReal.tendsto_ofReal_nhds_top.mpr (meanCurvature_limit p b)

/-- The actual singular boundary has encoded zero AND decoded infinity.
This is extended-target descent, not a finite-curvature or metric repair. -/
theorem singular_zero_encoding_return (p : Experiment) :
    encodeCurvature (curvatureLimit p SixBirdsBH.Singularity.Completion.Model.p0)=0 ∧
    decodeCurvature (encodeCurvature
      (curvatureLimit p SixBirdsBH.Singularity.Completion.Model.p0))=∞ := by
  constructor
  · simp [curvatureLimit,SixBirdsBH.Singularity.Completion.Model.p0,encodeCurvature]
  · rw [decode_encodeCurvature]
    rfl

end Curvature

#print axioms temperatureResidual
#print axioms TemperatureTarget
#print axioms temperature_zero_iff
#print axioms temperature_zero_iff_area
#print axioms entropyWork
#print axioms FirstLawTarget
#print axioms firstLawResidual
#print axioms firstLaw_zero_iff
#print axioms actual_firstLaw_zero
#print axioms parameterResidual
#print axioms ActionTarget
#print axioms action_zero_iff
#print axioms ApproximateAction
#print axioms action_tolerance_iff
#print axioms actual_action_tolerance
#print axioms curvatureValue
#print axioms curvature_value_return
#print axioms curvature_value_limit
#print axioms singular_zero_encoding_return

end SixBirdsBH.Closure.Translation.Stage2
