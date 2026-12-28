import SixBirdsBH.Replica.Gravitational.ThermalUVStep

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
namespace Rates
variable (A : Rates) {V Z : Plane}

theorem step_mono (ht : 0 ≤ t) (hu : 0 ≤ u)
    (h : ∀ s ∈ Icc 0 t, ∀ v ∈ Icc 0 u, V (s,v) ≤ Z (s,v)) :
    A.step t u V ≤ A.step t u Z := by
  refine intervalIntegral.integral_mono_on ht
    ((A.integrand t u V).intervalIntegrable _ _)
    ((A.integrand t u Z).intervalIntegrable _ _) (fun s hs =>
      mul_le_mul_of_nonneg_left ?_ (A.stay_pos _ _).le)
  exact intervalIntegral.integral_mono_on hu (A.row_int u s V) (A.row_int u s Z)
    (fun v hv => mul_le_mul_of_nonneg_left (h s hs v hv) (A.down u v hv.1 hv.2))

theorem step_zero (t u : ℝ) : A.step t u 0 = 0 := by simp [step,row]

theorem step_nonneg (ht : 0 ≤ t) (hu : 0 ≤ u)
    (h : ∀ s ∈ Icc 0 t, ∀ v ∈ Icc 0 u, 0 ≤ V (s,v)) : 0 ≤ A.step t u V := by
  rw [←A.step_zero t u]
  exact A.step_mono ht hu h

theorem step_sub (t u : ℝ) (V Z : Plane) :
    A.step t u (V-Z) = A.step t u V - A.step t u Z := by
  have he (s : ℝ) : A.row u (V-Z) s = A.row u V s - A.row u Z s := by
    simp only [row,ContinuousMap.sub_apply,mul_sub]
    rw [intervalIntegral.integral_sub (A.row_int u s V) (A.row_int u s Z)]
  simp only [step,he,mul_sub]
  rw [intervalIntegral.integral_sub ((A.integrand _ _ _).intervalIntegrable _ _)
    ((A.integrand _ _ _).intervalIntegrable _ _)]

theorem step_smul (t u b : ℝ) (V : Plane) :
    A.step t u (b • V) = b * A.step t u V := by
  have he (s : ℝ) : A.row u (b • V) s = b * A.row u V s := by
    simp only [row,ContinuousMap.smul_apply,smul_eq_mul,←intervalIntegral.integral_const_mul,
      mul_left_comm b]
  simp only [step,he,←intervalIntegral.integral_const_mul,mul_left_comm b]

theorem step_one (t u : ℝ) : A.step t u 1 = 1 - A.stay t u := by
  have he (s : ℝ) : A.row u 1 s = A.hazard u := by simp [row,hazard]
  have hd (s : ℝ) : HasDerivAt (fun v => A.stay (t-v) u) (A.stay (t-s) u * A.hazard u) s := by
    simpa [stay] using ((((hasDerivAt_id' s).const_sub t).neg).mul_const (A.hazard u)).exp
  have hi := (A.integrand t u 1).intervalIntegrable (μ:=volume) 0 t
  simp only [step,he] at hi ⊢
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s) hi]
  simp [stay]

end Rates

#print axioms Rates.step_mono
#print axioms Rates.step_zero
#print axioms Rates.step_nonneg
#print axioms Rates.step_sub
#print axioms Rates.step_smul
#print axioms Rates.step_one
end SixBirdsBH.Replica.Gravitational.ThermalUV
