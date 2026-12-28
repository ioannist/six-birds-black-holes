import SixBirdsBH.Replica.Gravitational.CenteredEditBias

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.CenteredEdit
open Matrix Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Matrix BigOperators Matrix.Norms.L2Operator
set_option maxHeartbeats 960000
open SoftClock TwinRecord HardRecord BohrSpectralQuantiles BohrBeyEquilibrium BohrThermalEmissionContinuumReturn BohrBeyRigidity
variable {l a C β lo hi Φ M K L q g Ω T F S : ℝ} {D : ℕ}
variable {W : Type*} [MeasurableSpace W]

open SourceLimit
variable {n : ℕ → ℕ} {δ ε η r : ℝ} {k m : ℕ}

open MarkedLimit
variable {P Q G U V : ℝ} {X Y Z : Coupling D}


variable {s : Setup} {f g : Action} {c : Cost}

def center (ν : Measure W) (X : W → ℂ) (w : W) := X w - ∫ z, X z ∂ν

theorem separate (p : Bool) (d : ℕ) :
    value s f (side p) d = fun w => value s f .base d w + bias s f d + rest s f p d w := by
  funext w
  unfold rest
  abel

theorem Covered.exact (h : Covered s f) (p : Bool) (hd : 2 ≤ D) (w : World) :
    center (μ s D) (value s f (side p) D) w - center (μ s D) (value s f .base D) w =
      center (μ s D) (rest s f p D) w := by
  have ha := (h.lp .base hd).integrable one_le_two
  have hr := (h.rest_lp p hd).integrable one_le_two
  unfold center
  have hu : Integrable (fun w => value s f .base D w + bias s f D) (μ s D) :=
    ha.add (integrable_const _)
  simp only [separate (s:=s) (f:=f) p D,integral_add hu hr,integral_add ha
    (integrable_const _),integral_const,probReal_univ,one_smul]
  abel

theorem variance_bound {ν : Measure W} [IsProbabilityMeasure ν] {X : W → ℂ}
    (h : MemLp X 2 ν) :
    (∫ w, ‖center ν X w‖^2 ∂ν) ≤
      2 * (∫ w, ‖X w‖^2 ∂ν) + 2 * ‖∫ w, X w ∂ν‖^2 := by
  have he : MemLp (center ν X) 2 ν := h.sub (memLp_const _)
  have hc := (memLp_two_iff_integrable_sq_norm he.aestronglyMeasurable).mp he
  have ha := (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h
  let z := ∫ w, X w ∂ν
  have hu : ∀ w, ‖center ν X w‖^2 ≤ 2*‖X w‖^2 + 2*‖z‖^2 := by
    intro w
    change ‖X w - z‖^2 ≤ _
    exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (X w) z) 2).trans
      (by nlinarith only [sq_nonneg (‖X w‖-‖z‖)])
  have ht := integral_mono hc ((ha.const_mul 2).add (integrable_const _)) hu
  simp only [Pi.add_apply,integral_add (ha.const_mul 2) (integrable_const _),
    integral_const_mul,integral_const,probReal_univ,one_smul] at ht
  exact ht

/-- No limit or bound for the original variance is needed to
compare the two unnormalized centered variables in L². -/
theorem Covered.centered (h : Covered s f) (bey : BeyTheorem24) (p : Bool) :
    Tendsto (fun d => ∫ w, ‖center (μ s d) (value s f (side p) d) w -
      center (μ s d) (value s f .base d) w‖^2 ∂μ s d) atTop (𝓝 0) := by
  have he := ((h.zero bey p (by decide : 0 < 2)).const_mul 2).add
    (((h.zero_mean bey p).norm.pow 2).const_mul 2)
  simp only [norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,
    add_zero] at he
  refine squeeze_zero' (.of_forall fun _ => integral_nonneg fun _ => sq_nonneg _) ?_ he
  filter_upwards [eventually_ge_atTop (2:ℕ)] with d hd
  simp_rw [h.exact p hd]
  exact variance_bound (h.rest_lp p hd)

#print axioms center
#print axioms separate
#print axioms Covered.exact
#print axioms variance_bound
#print axioms Covered.centered
end SixBirdsBH.Replica.Gravitational.CenteredEdit
