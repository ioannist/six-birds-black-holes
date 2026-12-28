import SixBirdsBH.Replica.Gravitational.RecordKernelPrior
import SixBirdsBH.Replica.Gravitational.RecordKernelVisits

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.RecordKernel
open Matrix Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Matrix BigOperators Matrix.Norms.L2Operator
set_option maxHeartbeats 320000
open scoped ComplexOrder MatrixOrder
variable {W I : Type*} [MeasurableSpace W] [Fintype I] [DecidableEq I]
variable {n : ℕ}

open SoftClock TwinRecord HardRecord BohrThermalEmissionContinuumReturn BohrBeyRigidity
variable {l a C β lo hi Φ g Ω δ q T F : ℝ} {D : ℕ}

local instance cutMeasurable : MeasurableSpace (Coupling D) := borel _
local instance cutBorel : BorelSpace (Coupling D) := ⟨rfl⟩

theorem hard_tail (h : 0 < l) (ha : 0 < a) {η : ℝ} (hη : 0 < η) :
    ∃ M : ℝ, 0 < M ∧ ∀ d (R : Reference d), 2 ≤ d →
      (law h ha d).real {w | M < ‖physical h ha R.r R.e R.W w‖} ≤ η := by
  obtain ⟨M,hM,ht⟩ := uniform_tail h ha hη
  refine ⟨M,hM,fun d R hd => ?_⟩
  let B := {w | M < ‖physical h ha R.r R.e R.W w‖}
  have hm : MeasurableSet B :=
    measurableSet_lt measurable_const (HardRecord.joint_price h ha R.r R.e R.W).1
  have hf := measurePreserving_fst (μ := law h ha d) (ν := plusBohrSplitMeasure)
  change ((law h ha d) B).toReal ≤ η
  rw [← hf.measure_preimage hm.nullMeasurableSet]
  have he : Prod.fst ⁻¹' B = {w : Sample × ℝ |
      M < ‖selectedBohrCoupling (canonicalHeatQ l) (Bp h ha R w.1)‖} := by
    ext w
    simp [B,physical,hd,Bp]
  rw [he]
  exact ht d R hd

def budget (g M T : ℝ) :=
  1 + (g^2*M^2) * T * Real.exp (T * (g^2*M^2))

theorem safe_price {z K M : ℝ} {J : Band} (h : 0 < l) (ha : 0 < a)
    (hΩ : 0 < Ω) (hδ : 0 ≤ δ) (hF : 0 ≤ F) (hz : 0 < z)
    (hd : 2 ≤ D) (hT : n * δ ≤ T)
    {w : Sample} (hw : w ∈ accepted h ha C β z K J D) {O : Coupling D}
    (hn : ‖O‖ ≤ M) {f : ℝ → (Fin n → Option ℝ) → ℝ} (hf : ∀ e r, |f e r| ≤ F) :
    let E := energy l a C (readRaw D w)
    let π := gibbs β E J
    |jointBorn E O g Ω δ π f - jointPath E O g Ω δ π f| ≤
      2 * F * (K * (D : ℝ)^(1/12:ℝ) * (1/((D:ℝ)*z)) * budget g M T) := by
  intro E π
  have hp := normalized β E J
  obtain ⟨⟨hs,hcard⟩,hr⟩ := kept hw
  have hD := Nat.zero_lt_two.trans_le hd
  have hT' : 0 ≤ T := le_trans (by positivity) hT
  have hu (j : Fin D) : (∑ i, bohrSimpleTransitionRate E O g Ω i j) ≤ g^2*M^2 :=
    (bohr_rate_column_operator_bound E O g hΩ j).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hn 2) (sq_nonneg _))
  have hv := bohr_first_visit_bound E O g hΩ.le hδ (by positivity : 0 ≤ g^2*M^2)
    (by positivity : 0 ≤ 1/((D:ℝ)*z)) (endpoints l a (readRaw D w)) π (fun i => ⟨hp.1 i,hr.2 i⟩) hu n hT
  refine (joint_price E O hΩ hδ hF _ hs π hp.1 (hp.2 hD) f hf).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (min_le_right _ _).trans (hv.trans ?_)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcard (by positivity))
    (by positivity)

theorem price_limit (F K z g M T : ℝ) (hz : 0 < z) :
    Tendsto (fun d : ℕ => 2 * F * (K * (d : ℝ)^(1/12:ℝ) * (1/((d:ℝ)*z)) * budget g M T))
      atTop (𝓝 0) := by
  have hp := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 11/12)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hl := (((hp.const_mul (K/z)).mul_const (budget g M T)).const_mul (2*F))
  simp only [mul_zero,zero_mul,Function.comp_def] at hl
  refine hl.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with d hd
  have hd' : 0 < (d:ℝ) := by positivity
  rw [show -(11/12:ℝ) = 1/12-1 by ring,Real.rpow_sub hd',Real.rpow_one]
  field_simp
  <;> ring

#print axioms price_limit
#print axioms hard_tail
#print axioms safe_price
end SixBirdsBH.Replica.Gravitational.RecordKernel
