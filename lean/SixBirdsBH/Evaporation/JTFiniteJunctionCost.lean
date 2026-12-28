import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic

/-!
An exact finite-duration switching cost for a transparent Dirac junction.

The independently supplied point-split scattering law assigns extra energy
`sigma * theta'(u)^2` to each output, with `sigma = N / (4*pi)`.
This file computes the resulting total work for an explicit quintic ramp.
It does not derive that quantum-field-theoretic scattering law.

The polynomial has vanishing first and second endpoint jets.  Its constant
extension outside the switching interval is therefore C2; the analytic gluing
theorem for that extension is not formalized here.  No globally C-infinity
claim is made.  All integrals below use actual derivatives of the displayed
polynomial functions, rather than an assumed integral or a cost field.
-/

noncomputable section

open Set Filter
open scoped Topology Interval

namespace SixBirdsBH.Evaporation.JTFiniteJunctionCost

/-- The standard quintic ramp on the normalized switching interval. -/
def profile (s : ℝ) : ℝ := 10 * s ^ 3 - 15 * s ^ 4 + 6 * s ^ 5

def profileVelocity (s : ℝ) : ℝ := 30 * s ^ 2 * (1 - s) ^ 2

def profileAcceleration (s : ℝ) : ℝ := 60 * s * (1 - s) * (1 - 2 * s)

theorem hasDerivAt_profile (s : ℝ) :
    HasDerivAt profile (profileVelocity s) s := by
  have h := ((((hasDerivAt_id s).pow 3).const_mul 10).sub
    (((hasDerivAt_id s).pow 4).const_mul 15)).add
    (((hasDerivAt_id s).pow 5).const_mul 6)
  convert h using 1 <;> dsimp [profile, profileVelocity] <;> ring

theorem hasDerivAt_profileVelocity (s : ℝ) :
    HasDerivAt profileVelocity (profileAcceleration s) s := by
  have hleft := ((hasDerivAt_id s).pow 2).const_mul 30
  have hright := (((hasDerivAt_id s).neg).const_add 1).pow 2
  convert hleft.mul hright using 1 <;>
    dsimp [profileVelocity, profileAcceleration] <;> ring

theorem deriv_profile : deriv profile = profileVelocity :=
  funext (fun s => (hasDerivAt_profile s).deriv)

theorem deriv_two_profile : deriv (deriv profile) = profileAcceleration := by
  rw [deriv_profile]
  exact funext (fun s => (hasDerivAt_profileVelocity s).deriv)

theorem profile_endpoint_jets :
    profile 0 = 0 ∧ profile 1 = 1 ∧
    deriv profile 0 = 0 ∧ deriv profile 1 = 0 ∧
    deriv (deriv profile) 0 = 0 ∧ deriv (deriv profile) 1 = 0 := by
  rw [deriv_two_profile, deriv_profile]
  norm_num [profile, profileVelocity,
    profileAcceleration]

/-- A computed primitive of the squared velocity.  Its coefficient `5400/7`
is rational, not a numerical approximation. -/
def profileCostPrimitive (s : ℝ) : ℝ :=
  180 * s ^ 5 - 600 * s ^ 6 + (5400 / 7 : ℝ) * s ^ 7 -
    450 * s ^ 8 + 100 * s ^ 9

theorem hasDerivAt_profileCostPrimitive (s : ℝ) :
    HasDerivAt profileCostPrimitive (profileVelocity s ^ 2) s := by
  have h := ((((((hasDerivAt_id s).pow 5).const_mul 180).sub
    (((hasDerivAt_id s).pow 6).const_mul 600)).add
    (((hasDerivAt_id s).pow 7).const_mul (5400 / 7 : ℝ))).sub
    (((hasDerivAt_id s).pow 8).const_mul 450)).add
    (((hasDerivAt_id s).pow 9).const_mul 100)
  convert h using 1 <;> dsimp [profileCostPrimitive, profileVelocity] <;> ring

/-- The normalized action is obtained by FTC from the computed primitive. -/
theorem integral_profile_deriv_sq :
    (∫ s in (0 : ℝ)..1, (deriv profile s) ^ 2) = 10 / 7 := by
  have hc : Continuous (fun s : ℝ => (deriv profile s) ^ 2) := by
    rw [deriv_profile]
    unfold profileVelocity
    fun_prop
  have hd : ∀ s ∈ uIcc (0 : ℝ) 1,
      HasDerivAt profileCostPrimitive ((deriv profile s) ^ 2) s := by
    intro s _
    rw [deriv_profile]
    exact hasDerivAt_profileCostPrimitive s
  calc
    (∫ s in (0 : ℝ)..1, (deriv profile s) ^ 2) =
        profileCostPrimitive 1 - profileCostPrimitive 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.continuousOn.intervalIntegrable
    _ = 10 / 7 := by norm_num [profileCostPrimitive]

/-- The physical phase change is pi/2 during `[-delta,0]`. -/
def phaseRamp (delta u : ℝ) : ℝ :=
  (Real.pi / 2) * profile ((u + delta) / delta)

def phaseVelocity (delta u : ℝ) : ℝ :=
  (Real.pi / 2) * (profileVelocity ((u + delta) / delta) * (1 / delta))

def phaseAcceleration (delta u : ℝ) : ℝ :=
  (Real.pi / 2) * (profileAcceleration ((u + delta) / delta) * (1 / delta) ^ 2)

theorem hasDerivAt_phaseRamp (delta u : ℝ) :
    HasDerivAt (phaseRamp delta) (phaseVelocity delta u) u := by
  have hx := ((hasDerivAt_id u).add_const delta).div_const delta
  exact ((hasDerivAt_profile ((u + delta) / delta)).comp u hx).const_mul (Real.pi / 2)

theorem hasDerivAt_phaseVelocity (delta u : ℝ) :
    HasDerivAt (phaseVelocity delta) (phaseAcceleration delta u) u := by
  have hx := ((hasDerivAt_id u).add_const delta).div_const delta
  have h := ((((hasDerivAt_profileVelocity ((u + delta) / delta)).comp u hx).mul_const
    (1 / delta)).const_mul (Real.pi / 2))
  convert h using 1 <;> dsimp [phaseVelocity, phaseAcceleration] <;> ring

theorem deriv_phaseRamp (delta : ℝ) : deriv (phaseRamp delta) = phaseVelocity delta :=
  funext (fun u => (hasDerivAt_phaseRamp delta u).deriv)

theorem deriv_two_phaseRamp (delta : ℝ) :
    deriv (deriv (phaseRamp delta)) = phaseAcceleration delta := by
  rw [deriv_phaseRamp]
  exact funext (fun u => (hasDerivAt_phaseVelocity delta u).deriv)

theorem phaseRamp_endpoint_jets {delta : ℝ} (hdelta : delta ≠ 0) :
    phaseRamp delta (-delta) = 0 ∧ phaseRamp delta 0 = Real.pi / 2 ∧
    deriv (phaseRamp delta) (-delta) = 0 ∧ deriv (phaseRamp delta) 0 = 0 ∧
    deriv (deriv (phaseRamp delta)) (-delta) = 0 ∧
    deriv (deriv (phaseRamp delta)) 0 = 0 := by
  rw [deriv_two_phaseRamp, deriv_phaseRamp]
  norm_num [phaseRamp, phaseVelocity,
    phaseAcceleration, profile, profileVelocity, profileAcceleration, hdelta]

def phaseCostPrimitive (delta u : ℝ) : ℝ :=
  (Real.pi ^ 2 / (4 * delta)) * profileCostPrimitive ((u + delta) / delta)

theorem hasDerivAt_phaseCostPrimitive {delta : ℝ} (hdelta : delta ≠ 0) (u : ℝ) :
    HasDerivAt (phaseCostPrimitive delta) ((deriv (phaseRamp delta) u) ^ 2) u := by
  have hx := ((hasDerivAt_id u).add_const delta).div_const delta
  have h := ((hasDerivAt_profileCostPrimitive ((u + delta) / delta)).comp u hx).const_mul
    (Real.pi ^ 2 / (4 * delta))
  rw [deriv_phaseRamp]
  convert h using 1 <;> dsimp [phaseCostPrimitive, phaseVelocity] <;>
    field_simp [hdelta] <;> ring

/-- The exact physical switching action.  The equality holds for every
nonzero `delta`; the physical duration restriction is `delta > 0`. -/
theorem integral_phaseRamp_deriv_sq {delta : ℝ} (hdelta : delta ≠ 0) :
    (∫ u in -delta..0, (deriv (phaseRamp delta) u) ^ 2) =
      5 * Real.pi ^ 2 / (14 * delta) := by
  have hc : Continuous (fun u : ℝ => (deriv (phaseRamp delta) u) ^ 2) := by
    rw [deriv_phaseRamp]
    unfold phaseVelocity profileVelocity
    fun_prop
  have hd : ∀ u ∈ uIcc (-delta) 0,
      HasDerivAt (phaseCostPrimitive delta) ((deriv (phaseRamp delta) u) ^ 2) u :=
    fun u _ => hasDerivAt_phaseCostPrimitive hdelta u
  calc
    (∫ u in -delta..0, (deriv (phaseRamp delta) u) ^ 2) =
        phaseCostPrimitive delta 0 - phaseCostPrimitive delta (-delta) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.continuousOn.intervalIntegrable
    _ = 5 * Real.pi ^ 2 / (14 * delta) := by
      simp [phaseCostPrimitive, profileCostPrimitive, hdelta]
      <;> field_simp [hdelta]
      <;> ring

/-- The coefficient in the independently supplied extra-energy law per output. -/
def sigma (N : ℝ) : ℝ := N / (4 * Real.pi)

/-- Total extra power of the two outputs. -/
def controllerPower (N delta u : ℝ) : ℝ :=
  2 * sigma N * (deriv (phaseRamp delta) u) ^ 2

/-- Work is defined by integrating actual power, not by the desired formula. -/
def controllerWork (N delta : ℝ) : ℝ :=
  ∫ u in -delta..0, controllerPower N delta u

theorem controllerWork_eq (N : ℝ) {delta : ℝ} (hdelta : delta ≠ 0) :
    controllerWork N delta = 5 * N * Real.pi / (28 * delta) := by
  unfold controllerWork controllerPower
  rw [intervalIntegral.integral_const_mul, integral_phaseRamp_deriv_sq hdelta]
  unfold sigma
  have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  field_simp [hdelta, hpi]
  <;> ring

theorem controllerWork_pos {N delta : ℝ} (hN : 0 < N) (hdelta : 0 < delta) :
    0 < controllerWork N delta := by
  rw [controllerWork_eq N (ne_of_gt hdelta)]
  exact div_pos (mul_pos (mul_pos (by norm_num) hN) Real.pi_pos)
    (mul_pos (by norm_num) hdelta)

/-- Sharp switching has divergent work in this actual finite-duration family. -/
theorem tendsto_controllerWork_nhdsGT_zero {N : ℝ} (hN : 0 < N) :
    Tendsto (controllerWork N) (𝓝[>] (0 : ℝ)) atTop := by
  have hk : 0 < 5 * N * Real.pi / 28 := by
    exact div_pos (mul_pos (mul_pos (by norm_num) hN) Real.pi_pos) (by norm_num)
  have hmodel : Tendsto (fun delta : ℝ => (5 * N * Real.pi / 28) * delta⁻¹)
      (𝓝[>] (0 : ℝ)) atTop :=
    Filter.Tendsto.const_mul_atTop hk tendsto_inv_nhdsGT_zero
  refine Filter.Tendsto.congr' ?_ hmodel
  have hpos : ∀ᶠ delta : ℝ in 𝓝[>] (0 : ℝ), 0 < delta := self_mem_nhdsWithin
  filter_upwards [hpos] with delta hdelta
  rw [controllerWork_eq N (ne_of_gt hdelta)]
  field_simp [ne_of_gt hdelta]
  <;> ring

end SixBirdsBH.Evaporation.JTFiniteJunctionCost
