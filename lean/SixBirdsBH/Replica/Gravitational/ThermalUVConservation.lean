import SixBirdsBH.Replica.Gravitational.ThermalUVMass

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

/-- A nonzero probability of no further emission, uniform on this
downward rectangle, gives a summable count tail. -/
theorem geometric (ht : 0 ≤ T) (hu : 0 ≤ M) :
    ∃ b : ℝ, 0 ≤ b ∧ b < 1 ∧ ∀ k : ℕ, ∀ t ∈ Icc 0 T, ∀ u ∈ Icc 0 M,
      A.tail k (t,u) ≤ b^k := by
  obtain ⟨B,hB⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=M)).bddAbove_image A.hazard_cont.continuousOn
  have hn : 0 ≤ B := (A.positive le_rfl).trans (hB ⟨0,left_mem_Icc.mpr hu,rfl⟩)
  let b := 1 - Real.exp (-T*B)
  have hb : 0 ≤ b := sub_nonneg.mpr (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) hn))
  refine ⟨b,hb,sub_lt_self _ (Real.exp_pos _),?_⟩
  intro k
  induction k with
  | zero => intro t _ u _;rw [tail_zero,pow_zero]
  | succ k ih =>
    intro t ht' u hu'
    have he : A.step t u (A.tail k) ≤ A.step t u (b^k • (1:Plane)) := by
      refine A.step_mono ht'.1 hu'.1 fun s hs v hv => ?_
      rw [ContinuousMap.smul_apply,smul_eq_mul,ContinuousMap.one_apply,mul_one]
      exact ih s ⟨hs.1,hs.2.trans ht'.2⟩ v ⟨hv.1,hv.2.trans hu'.2⟩
    rw [tail_succ,pow_succ]
    rw [A.step_smul,A.step_one] at he
    refine he.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left
      (Real.exp_le_exp.mpr ?_) _) (pow_nonneg hb _))
    rw [neg_mul,neg_mul]
    exact neg_le_neg (mul_le_mul ht'.2 (hB ⟨u,hu',rfl⟩) (A.positive hu'.1) ht)

theorem no_explosion (ht : 0 ≤ t) (hu : 0 ≤ u) :
    Tendsto (fun k => A.tail k (t,u)) atTop (𝓝 0) := by
  obtain ⟨b,hb,hb',h⟩ := A.geometric ht hu
  exact squeeze_zero (fun k => A.tail_nn k ht hu)
    (fun k => h k _ (right_mem_Icc.mpr ht) _ (right_mem_Icc.mpr hu))
    (tendsto_pow_atTop_nhds_zero_of_lt_one hb hb')

theorem conservation (ht : 0 ≤ t) (hu : 0 ≤ u) :
    Tendsto (fun k => ∑ i ∈ Finset.range k, A.mass i (t,u)) atTop (𝓝 1) := by
  simp only [A.mass_sum]
  simpa only [sub_zero] using (A.no_explosion ht hu).const_sub 1
end Rates

#print axioms Rates.geometric
#print axioms Rates.no_explosion
#print axioms Rates.conservation
end SixBirdsBH.Replica.Gravitational.ThermalUV
