import SixBirdsBH.Replica.Gravitational.ThermalUVKernel

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.ThermalUV
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology BigOperators
set_option maxHeartbeats 560000
variable {l a C β lo hi Φ M K L q g Ω T F S : ℝ} {D : ℕ}
variable {u v t r x y z δ ε b : ℝ} {n m k : ℕ}


open SoftClock hiding unitCost window prior weight
open TwinRecord HardRecord BohrSpectralQuantiles BohrBeyEquilibrium
open BohrThermalEmissionContinuumReturn BohrBeyRigidity SourceLimit MarkedLimit
variable {J : Band}

variable {H : Type*} [MetricSpace H]
abbrev Plane := C(ℝ × ℝ,ℝ)

namespace Rates
variable (A : Rates)

/-- Rate out of u and survival up to time t in that state. -/
def hazard (u : ℝ) := ∫ v in (0:ℝ)..u, A.jump (u,v)
def stay (t u : ℝ) := Real.exp (-t*A.hazard u)

theorem hazard_cont : Continuous A.hazard :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f:=fun u v => A.jump (u,v)) A.jump.continuous continuous_id

theorem positive (hu : 0 ≤ u) : 0 ≤ A.hazard u :=
  intervalIntegral.integral_nonneg hu (fun v hv => A.down u v hv.1 hv.2)

theorem stay_pos (t u : ℝ) : 0 < A.stay t u := Real.exp_pos _

theorem stay_le (ht : 0 ≤ t) (hu : 0 ≤ u) : A.stay t u ≤ 1 :=
  Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) (A.positive hu))

def row (u : ℝ) (V : Plane) (s : ℝ) :=
  ∫ v in (0:ℝ)..u, A.jump (u,v) * V (s,v)

def step (t u : ℝ) (V : Plane) :=
  ∫ s in (0:ℝ)..t, A.stay (t-s) u * A.row u V s

theorem row_cont (u : ℝ) (V : Plane) : Continuous (A.row u V) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f:=fun s v => A.jump (u,v) * V (s,v))
    (by unfold Function.uncurry;fun_prop) continuous_const

theorem integrand (t u : ℝ) (V : Plane) :
    Continuous (fun s => A.stay (t-s) u * A.row u V s) :=
  (show Continuous (fun s => A.stay (t-s) u) by unfold stay;fun_prop).mul (A.row_cont u V)

theorem row_int (u s : ℝ) (V : Plane) : IntervalIntegrable
    (fun v => A.jump (u,v) * V (s,v)) volume 0 u :=
  (show Continuous (fun v => A.jump (u,v) * V (s,v)) by fun_prop).intervalIntegrable _ _

end Rates

#print axioms Rates.hazard
#print axioms Rates.step
#print axioms Rates.hazard_cont
#print axioms Rates.positive
#print axioms Rates.stay_pos
#print axioms Rates.stay_le
#print axioms Rates.row_cont
#print axioms Rates.integrand
#print axioms Rates.row_int
end SixBirdsBH.Replica.Gravitational.ThermalUV
