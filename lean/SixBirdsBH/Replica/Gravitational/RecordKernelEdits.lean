import SixBirdsBH.Replica.Gravitational.RecordKernelPrior
import SixBirdsBH.Replica.Gravitational.RecordKernelBound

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

local instance : MeasurableSpace (Coupling D) := borel _
local instance : BorelSpace (Coupling D) := ⟨rfl⟩

theorem views_meas {E : W → ListOf D} {B : W → Coupling D}
    (hE : Measurable E) (hB : Measurable B) {f : (Fin n → Option ℝ) → ℝ} (hf : Borel f)
    (q g Ω β lo hi δ : ℝ) :
    Measurable (fun w => views q g Ω β lo hi δ f (E w) (B w)) :=
  born hE (selected_meas q hB) g Ω δ (thermal_meas hE β lo hi) (fixed hf)

theorem views_bound (q g β lo hi : ℝ) (hΩ : 0 < Ω) (hδ : 0 ≤ δ) (hF : 0 ≤ F)
    {f : (Fin n → Option ℝ) → ℝ} (hf : ∀ r, |f r| ≤ F) (E : ListOf D) (B : Coupling D) :
    |views q g Ω β lo hi δ f E B| ≤ F := by
  have hn (i : Fin D) : 0 ≤ stub β lo hi E i := by unfold stub; split <;> positivity
  have hm : 0 ≤ massAt β lo hi E := Finset.sum_nonneg fun i _ => hn i
  refine prior_bound _ _ hΩ hδ hF (fun i => div_nonneg (hn i) hm) ?_ hf
  rw [← Finset.sum_div]
  change massAt β lo hi E / massAt β lo hi E ≤ 1
  rcases hm.eq_or_lt with he | hp
  · simp [← he]
  · exact (div_self hp.ne').le

theorem error_meas (h : 0 < l) (ha : 0 < a) (C Φ g Ω β lo hi : ℝ)
    (R : Reference D) (t : Tests) :
    Measurable (fun w => error (canonicalHeatQ l) Φ g Ω β lo hi
      (t.δ D) (t.f D) (trial h ha C R w)) := by
  let E (w : Sample × ℝ) := energy l a C (readRaw D w.1)
  let B (w : Sample × ℝ) := Bp h ha R w.1
  have he : Measurable E := (hard_meas h a C D).comp measurable_fst
  have hb : Measurable B := (Bp_meas h ha R).comp measurable_fst
  have hd : Measurable (fun w => darkBohrEnergy (E w)) := by
    refine measurable_pi_lambda _ fun i => ?_
    unfold darkBohrEnergy
    split <;> first | exact measurable_const | exact (measurable_pi_apply i).comp he
  have hk : Measurable (fun w => darkBohrCoupling (B w)) := by
    refine entries (fun i j => ?_)
    unfold darkBohrCoupling
    split <;> first | exact measurable_const | exact (entry i j).comp hb
  have hp : Measurable (fun w => plusBohrEnergy (E w) Φ w.2) :=
    measurable_pi_lambda _ fun i => ((measurable_pi_apply i).comp hd).add
      ((measurable_const.mul measurable_snd).mul measurable_const)
  have hl : Measurable (fun w => plusBohrCoupling (B w)) :=
    entries fun i j => ((entry i j).comp hk).add measurable_const
  have hf := lipschitz_borel t.positive.2.2.2 (t.lip D)
  have hu := views_meas he hb hf (canonicalHeatQ l) g Ω β lo hi (t.δ D)
  exact ((views_meas hd hk hf _ _ _ _ _ _ _ |>.sub hu).abs).add
    ((views_meas hp hl hf _ _ _ _ _ _ _ |>.sub hu).abs)

theorem error_bound (q Φ g β lo hi : ℝ) (hΩ : 0 < Ω) (x : Frame D) (t : Tests) :
    error q Φ g Ω β lo hi (t.δ D) (t.f D) x ≤ 4 * t.F := by
  have h := views_bound (D := D) q g β lo hi hΩ (t.clock D).1 t.positive.2.2.1 (t.bound D)
  unfold error
  dsimp only
  refine (add_le_add (abs_sub _ _) (abs_sub _ _)).trans ?_
  refine (add_le_add (add_le_add (h _ _) (h _ _)) (add_le_add (h _ _) (h _ _))).trans_eq ?_
  ring


/-- Both absolute errors vanish in ordinary mean on the original
source, including the independent PLUS slope. Each reading uses
its own conditional weights, zero on a void band. -/
theorem thermal_mean (bey : BeyTheorem24) (h : 0 < l) (ha : 0 < a) (hC : 0 < C)
    (hΦ : 0 < Φ) (g : ℝ) (hΩ : 0 < Ω) (hβ : 0 ≤ β)
    (hm : 0 < (bohrEquilibriumEnergyLaw h C : Measure ℝ) (Icc lo hi))
    (t : Tests) (R : ∀ d, Reference d) :
    let loss (d : ℕ) (w : Sample × ℝ) :=
      error (canonicalHeatQ l) Φ g Ω β lo hi (t.δ d) (t.f d) (trial h ha C (R d) w)
    (∀ d, Integrable (loss d) (MeasureSpaceOf h ha d)) ∧
    Tendsto (fun d => ∫ w, loss d w ∂MeasureSpaceOf h ha d) atTop (𝓝 0) := by
  intro loss
  have he (d : ℕ) : Measurable (loss d) := error_meas h ha C Φ g Ω β lo hi (R d) t
  have hp (d w) : 0 ≤ loss d w := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have ht (d w) : loss d w ≤ 4 * t.F :=
    error_bound _ _ _ _ _ _ hΩ (trial h ha C (R d) w) t
  constructor
  · intro d
    exact integrable_of_bound _ (he d) (F := 4*t.F)
      (fun w => by simpa only [abs_of_nonneg (hp d w)] using ht d w)
  · refine mean he hp ht ?_
    intro ε hε
    refine squeeze_zero (fun _ => measureReal_nonneg) (fun d => measureReal_mono ?_)
      (in_probability bey h ha hC hΦ g hΩ hβ hm t R hε)
    exact fun w hw hg => not_le.mpr hg.2.2 hw

#print axioms thermal_mean
#print axioms views_meas
#print axioms views_bound
#print axioms error_meas
#print axioms error_bound
end SixBirdsBH.Replica.Gravitational.RecordKernel
