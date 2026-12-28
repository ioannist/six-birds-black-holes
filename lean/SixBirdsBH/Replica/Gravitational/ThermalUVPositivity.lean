import SixBirdsBH.Replica.Gravitational.ThermalUVSeries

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

variable (s : Setup) (f : Payoffs)

theorem compare (hl : 0 < l) (hm : Admitted hl (unitCost Φ l) J) (β : ℝ)
    (a b : SingleTest l) (h : ∀ x, |a x| ≤ F * b x) :
    |prior l Φ β J a| ≤ F * prior l Φ β J b := by
  haveI := bohr_raw_q_probability_measure_isProb hl
  have hi (v : SingleTest l) : IntegrableOn (⇑(weight l Φ β * v))
      (region l Φ J) (bohrRawQProbabilityMeasure l) :=
    ((weight l Φ β * v).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).integrableOn
  unfold prior
  rw [abs_div,abs_of_pos (denom hl Φ β hm),←mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (denom hl Φ β hm).le
  rw [num,num,integral_indicator (region_closed l Φ J).measurableSet,
    integral_indicator (region_closed l Φ J).measurableSet,←integral_const_mul]
  refine abs_integral_le_integral_abs.trans
    (integral_mono (hi a).abs ((hi b).const_mul F) fun x => ?_)
  have hw : 0 < weight l Φ β x := Real.exp_pos _
  simp only [ContinuousMap.mul_apply, abs_mul,abs_of_pos hw]
  rw [mul_left_comm F]
  exact mul_le_mul_of_nonneg_left (h x) hw.le

theorem subordinate (hf : ∀ k x, |f k x| ≤ F) (k : ℕ) :
    |s.nativeValue (s.books f k) k| ≤ F*s.nativeValue (s.books Setup.total k) k := by
  rw [old_value,old_value]
  refine compare s.h s.hm _ _ _ (fun x => ?_)
  obtain ⟨u,hu,rfl⟩ := angle_covers s x
  rw [identify s f k hu,identify s Setup.total k hu,unit_term]
  exact (liveArm s).domination _ (insert k) (hf k) k s.hT hu.1 _

#print axioms compare
#print axioms subordinate
end SixBirdsBH.Replica.Gravitational.ThermalUV
