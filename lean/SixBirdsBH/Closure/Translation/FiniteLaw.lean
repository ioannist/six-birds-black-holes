import SixBirdsBH.Closure.Translation.EntropyLaw
import SixBirdsBH.Prediction.EntropyConditional.Rows

/-! Finite approximate law translation for the ORIGINAL entropy/clock readout.
The actual joint law comes from the original schedule and absorbing clock.
The proposed joint law uses the SAME actual current marginal and arbitrary
candidate rows. Equality with weighted row TV is derived by disintegration;
candidate island rows are not installed as actual rows.

TV and tolerances are dimensionless probabilities in [0,1]. The observed
Renyi-2 entropy/grid uses bits; the separate unregularized KL uses nats and
can be infinite. This leaf adds no regularization and erases no baseline.
-/
noncomputable section
open scoped BigOperators ENNReal

namespace SixBirdsBH.Closure.Translation.FiniteLaw

open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Prediction SixBirdsBH.Information
open SixBirdsBH.Singularity.Crowding (TV TV_nonneg TV_le_one TV_eq_zero_iff TV_self)
open SixBirdsBH.Prediction.EntropyConditional (TV_point)
attribute [local instance] Classical.propDecidable

variable {n : ℕ} {H P E : Type}
  [Fintype H] [DecidableEq H] [Fintype P] [DecidableEq P] [Fintype E] [DecidableEq E]
  {order : P ≃ Fin n}
  (S : LegalSchedule order) (rho : H → Density (Basis P × Basis E))

local notation "current" => EntropyLaw.observation S rho

/-- The actual joint statistical entropy/clock observation, before and after
the ORIGINAL absorbing micro-clock step. This is not a sampled measurement. -/
def actualJoint (mu : SixBirdsBH.FiniteLaw (EvaporationClock n × H)) :
    SixBirdsBH.FiniteLaw (GridState n × GridState n) :=
  mu.push (fun h => (current h,current (scheduleMicroNext h)))

/-- The candidate uses the SAME actual current marginal, followed by its
declared total stochastic rows. No supported-row agreement is an input. -/
def candidateJoint (mu : SixBirdsBH.FiniteLaw (EvaporationClock n × H))
    (candidate : GridState n → SixBirdsBH.FiniteLaw (GridState n)) :
    SixBirdsBH.FiniteLaw (GridState n × GridState n) where
  mass yz := (mu.push current).mass yz.1 * (candidate yz.1).mass yz.2
  nonneg yz := mul_nonneg ((mu.push current).nonneg _) ((candidate yz.1).nonneg _)
  total := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum,SixBirdsBH.FiniteLaw.total,mul_one]
    exact (mu.push current).total

/-- Finite source-weighted row error, on the actual constructed true rows. -/
def weightedTV (mu : SixBirdsBH.FiniteLaw (EvaporationClock n × H))
    (candidate : GridState n → SixBirdsBH.FiniteLaw (GridState n)) : ℝ :=
  ∑ y,(mu.push current).mass y * TV (EntropyLaw.trueRows S rho mu y) (candidate y)

/-- An independently stated approximate joint-law target, with its declared
probability tolerance. The row residual is not used in this definition. -/
def ApproximateLaw (mu : SixBirdsBH.FiniteLaw (EvaporationClock n × H))
    (candidate : GridState n → SixBirdsBH.FiniteLaw (GridState n)) (tau : ℝ) : Prop :=
  0≤tau ∧ tau≤1 ∧ TV (actualJoint S rho mu) (candidateJoint S rho mu candidate)≤tau

private theorem actualJoint_mass (mu : SixBirdsBH.FiniteLaw (EvaporationClock n × H))
    (y z : GridState n) :
    (actualJoint S rho mu).mass (y,z) =
      (mu.push current).mass y * (EntropyLaw.trueRows S rho mu y).mass z :=
  EntropyConditional.actual_joint_disintegration mu current
    (fun h => current (scheduleMicroNext h)) y z

/-- Exact equality of genuine joint-law TV and weighted row TV. The common
current marginal earns the absolute-value factorization, including null rows. -/
theorem weightedTV_eq_jointTV (mu : SixBirdsBH.FiniteLaw (EvaporationClock n × H))
    (candidate : GridState n → SixBirdsBH.FiniteLaw (GridState n)) :
    weightedTV S rho mu candidate =
      TV (actualJoint S rho mu) (candidateJoint S rho mu candidate) := by
  unfold weightedTV
  calc
    _ = (∑ y : GridState n,∑ z : GridState n,
        (mu.push current).mass y *
          |(EntropyLaw.trueRows S rho mu y).mass z-(candidate y).mass z|)/2 := by
      simp only [TV,mul_div_assoc,Finset.sum_div,Finset.mul_sum]
    _ = _ := by
      unfold TV
      conv_rhs => rw [Fintype.sum_prod_type]
      congr 1
      apply Finset.sum_congr rfl
      intro y _
      apply Finset.sum_congr rfl
      intro z _
      rw [actualJoint_mass]
      change (mu.push current).mass y *
          |(EntropyLaw.trueRows S rho mu y).mass z-(candidate y).mass z| =
        |(mu.push current).mass y*(EntropyLaw.trueRows S rho mu y).mass z-
          (mu.push current).mass y*(candidate y).mass z|
      rw [← mul_sub,abs_mul,abs_of_nonneg ((mu.push current).nonneg y)]

/-- Always finite, normalized probability error; no KL support condition is
needed for this TV branch. -/
theorem weightedTV_bounds (mu : SixBirdsBH.FiniteLaw (EvaporationClock n × H))
    (candidate : GridState n → SixBirdsBH.FiniteLaw (GridState n)) :
    0≤weightedTV S rho mu candidate ∧ weightedTV S rho mu candidate≤1 := by
  rw [weightedTV_eq_jointTV]
  exact ⟨TV_nonneg _ _,TV_le_one _ _⟩

/-- Both directions of the exact zero convention. Unsupported rows are
uncharged; their independently fixed original-prior fallback is unchanged. -/
theorem weightedTV_zero_iff (mu : SixBirdsBH.FiniteLaw (EvaporationClock n × H))
    (candidate : GridState n → SixBirdsBH.FiniteLaw (GridState n)) :
    weightedTV S rho mu candidate=0 ↔
      ∀ y,0<(mu.push current).mass y → EntropyLaw.trueRows S rho mu y=candidate y := by
  constructor
  · intro h y hy
    unfold weightedTV at h
    have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun y _ =>
      mul_nonneg ((mu.push current).nonneg y) (TV_nonneg _ _))).mp h y (Finset.mem_univ y)
    exact (TV_eq_zero_iff _ _).mp ((mul_eq_zero.mp hz).resolve_left (ne_of_gt hy))
  · intro h
    unfold weightedTV
    apply Finset.sum_eq_zero
    intro y _
    by_cases hy : (mu.push current).mass y=0
    · rw [hy,zero_mul]
    · rw [h y (lt_of_le_of_ne ((mu.push current).nonneg y) (Ne.symm hy)),TV_self,mul_zero]

/-- Exact KL-zero and TV-zero agree on the SAME actual conditional rows.
This says nothing about a finite tolerance for positive deterministic KL. -/
theorem weightedTV_zero_iff_KL_zero (mu : SixBirdsBH.FiniteLaw (EvaporationClock n × H))
    (candidate : GridState n → SixBirdsBH.FiniteLaw (GridState n)) :
    weightedTV S rho mu candidate=0 ↔ EntropyLaw.lawError S rho mu candidate=0 := by
  rw [weightedTV_zero_iff,EntropyLaw.law_zero_iff]

/-- Both-direction finite-tolerance translation, with the probability units
and tolerance range explicit. It supplies no source/design/limit bound. -/
theorem tolerance_iff (mu : SixBirdsBH.FiniteLaw (EvaporationClock n × H))
    (candidate : GridState n → SixBirdsBH.FiniteLaw (GridState n)) (tau : ℝ) :
    ApproximateLaw S rho mu candidate tau ↔
      0≤tau ∧ tau≤1 ∧ weightedTV S rho mu candidate≤tau := by
  simp only [ApproximateLaw,weightedTV_eq_jointTV]

/-- A global weighted tolerance gives a row bound only after paying its
actual positive current mass. Rare rows do not inherit a uniform tau bound. -/
theorem supported_row_return (mu : SixBirdsBH.FiniteLaw (EvaporationClock n × H))
    (candidate : GridState n → SixBirdsBH.FiniteLaw (GridState n))
    (tau : ℝ) (ht : ApproximateLaw S rho mu candidate tau)
    (y : GridState n) (hy : 0<(mu.push current).mass y) :
    TV (EntropyLaw.trueRows S rho mu y) (candidate y) ≤
      min 1 (tau/(mu.push current).mass y) := by
  have hs := Finset.single_le_sum
    (f:=fun z : GridState n => (mu.push current).mass z *
      TV (EntropyLaw.trueRows S rho mu z) (candidate z))
    (fun z _ => mul_nonneg ((mu.push current).nonneg z) (TV_nonneg _ _)) (Finset.mem_univ y)
  have hb := ((tolerance_iff S rho mu candidate tau).mp ht).2.2
  exact le_min (TV_le_one _ _)
    ((le_div_iff₀ hy).mpr (by simpa only [mul_comm] using hs.trans hb))

private theorem weightedTV_point_mismatch (mu : SixBirdsBH.FiniteLaw (EvaporationClock n × H))
    (a : GridState n → GridState n) :
    weightedTV S rho mu (fun y => SixBirdsBH.FiniteLaw.point (a y)) =
      mismatchProbability mu (fun h => SixBirdsBH.FiniteLaw.point (current (scheduleMicroNext h)))
        (a ∘ current) := by
  calc
    _ = mismatchProbability (mu.push current) (EntropyLaw.trueRows S rho mu) a := by
      unfold weightedTV mismatchProbability
      apply Finset.sum_congr rfl
      intro y _
      rw [TV_point]
    _ = _ := conditional_mismatchProbability mu current
      (fun h => SixBirdsBH.FiniteLaw.point (current (scheduleMicroNext h))) a

/-- Deterministic candidate error is EXACTLY the actual original prior mass
of successor mismatches. No zero-hiddenness or candidate agreement is assumed. -/
theorem deterministic_mismatch_identity (mu : SixBirdsBH.FiniteLaw (EvaporationClock n × H))
    (a : GridState n → GridState n) :
    weightedTV S rho mu (fun y => SixBirdsBH.FiniteLaw.point (a y)) =
      ∑ h,if current (scheduleMicroNext h)=a (current h) then 0 else mu.mass h := by
  exact (weightedTV_point_mismatch S rho mu a).trans
    (point_mismatch_sum mu (fun h => current (scheduleMicroNext h)) (a ∘ current))

/-- The declared finite approximate deterministic law is equivalent to a
bound on actual original-source mismatches, including supported absorption
and all zero-weight microstates. -/
theorem deterministic_tolerance_iff (mu : SixBirdsBH.FiniteLaw (EvaporationClock n × H))
    (a : GridState n → GridState n) (tau : ℝ) :
    ApproximateLaw S rho mu (fun y => SixBirdsBH.FiniteLaw.point (a y)) tau ↔
      0≤tau ∧ tau≤1 ∧
        (∑ h,if current (scheduleMicroNext h)=a (current h) then 0 else mu.mass h)≤tau := by
  rw [tolerance_iff,deterministic_mismatch_identity]

/-- Positive finite-TV island mismatch is STILL infinite unregularized KL.
The actual source rows have not been set equal to the proposed island rule. -/
theorem island_KL_top_iff_TV_pos (mu : SixBirdsBH.FiniteLaw (EvaporationClock n × H)) (m : ℕ) :
    EntropyLaw.lawError S rho mu (islandKernel m)=∞ ↔
      0<weightedTV S rho mu (islandKernel m) := by
  have htv : weightedTV S rho mu (islandKernel m) =
      mismatchProbability mu (fun h => SixBirdsBH.FiniteLaw.point (current (scheduleMicroNext h)))
        (islandNext m ∘ current) := weightedTV_point_mismatch S rho mu (islandNext m)
  rw [EntropyLaw.island_top_iff,htv]
  simpa only [Function.comp_apply] using
    (point_mismatch_pos_iff mu (fun h => current (scheduleMicroNext h))
      (islandNext m ∘ current)).symm

#print axioms actualJoint
#print axioms candidateJoint
#print axioms weightedTV
#print axioms ApproximateLaw
#print axioms weightedTV_eq_jointTV
#print axioms weightedTV_bounds
#print axioms weightedTV_zero_iff
#print axioms weightedTV_zero_iff_KL_zero
#print axioms tolerance_iff
#print axioms supported_row_return
#print axioms deterministic_mismatch_identity
#print axioms deterministic_tolerance_iff
#print axioms island_KL_top_iff_TV_pos

end SixBirdsBH.Closure.Translation.FiniteLaw
