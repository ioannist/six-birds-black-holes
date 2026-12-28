import SixBirdsBH.Replica.Gravitational.SourceLimitReference

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.SourceLimit
open Matrix Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Matrix BigOperators Matrix.Norms.L2Operator
set_option maxHeartbeats 480000
open SoftClock TwinRecord HardRecord BohrSpectralQuantiles BohrBeyEquilibrium BohrThermalEmissionContinuumReturn BohrBeyRigidity
variable {l a C β lo hi Φ M K L q g Ω T F S : ℝ} {D : ℕ}
variable {W : Type*} [MeasurableSpace W]

local instance : MeasurableSpace (Coupling D) := borel _
local instance : BorelSpace (Coupling D) := ⟨rfl⟩


theorem coupling_small (bey : BeyTheorem24) (h : 0 < l) (ha : 0 < a) (R : ∀ d, Reference d) :
    Small (law h ha) (fun d w => ‖Bp h ha (R d) w - Cquant h (R d)‖) := by
  apply ((noise_small h ha).add (scaled_small bey h ha R)).mono
    (fun d => ((RecordKernel.Bp_meas h ha (R d)).sub measurable_const).norm) (fun _ _ => norm_nonneg _)
  intro d hd w
  have he : base h ha (R d) w = scaled l (R d) (level l a d w) := by
    unfold base originalBase scaled level
    rw [frozen_original l a _ (raw_law h ha hd).2 w]
  have ht := dist_triangle (Bp h ha (R d) w) (base h ha (R d) w) (Cquant h (R d))
  simp only [dist_eq_norm] at ht
  exact ht.trans (add_le_add (noise h ha hd _ _) (by rw [he]))

theorem level_small (bey : BeyTheorem24) (h : 0 < l) (ha : 0 < a) :
    Small (law h ha) (fun d w => ‖level l a d w - quant h d‖) := by
  refine grid_small (M := 2 * bohrRawRadius l) bey h ha (fun d x => ‖x - quant h d‖)
    (fun d => ((level_meas h a d).sub measurable_const).norm) (fun _ _ _ => norm_nonneg _)
    (fun d x hx => ?_) (fun _ _ ht => ht)
  have hR := radius_pos h
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  exact (norm_sub_le (x i) (quant h d i)).trans (by
    simp only [Real.norm_eq_abs]
    rw [two_mul]
    exact add_le_add (abs_le.mpr (band_slot h hx i)) (abs_le.mpr (band_slot h (quant_band h d) i)))

def Eref (h : 0 < l) (C : ℝ) (d : ℕ) (i : Fin d) : ℝ :=
  C * (1 - quant h d i / bohrRawRadius l)

def toH (x : ListOf D) : Coupling D := diagonal (fun i => (x i : ℂ))

theorem energy_small (bey : BeyTheorem24) (h : 0 < l) (ha : 0 < a) (C : ℝ) :
    Small (law h ha) (fun d w => ‖energy l a C (readRaw d w) - Eref h C d‖) := by
  have hr := radius_pos h
  refine ((level_small bey h ha).scale (c := |C| / bohrRawRadius l) (by positivity)).mono
    (fun d => ((RecordKernel.hard_meas h a C d).sub measurable_const).norm)
    (fun _ _ => norm_nonneg _) (fun d hd w => ?_)
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  simp only [Pi.sub_apply,hard_coordinate h,Eref,Real.norm_eq_abs]
  rw [show C * (1 - oldZ l a (readRaw d w) i / bohrRawRadius l) -
    C * (1 - quant h d i / bohrRawRadius l) =
    -(C / bohrRawRadius l) * (level l a d w - quant h d) i by
      simp only [level,Pi.sub_apply]; ring,
    abs_mul,abs_neg,abs_div,abs_of_pos hr]
  exact mul_le_mul_of_nonneg_left (norm_le_pi_norm (level l a d w - quant h d) i) (by positivity)

theorem toH_diff (x y : ListOf D) : ‖toH x - toH y‖ ≤ ‖x-y‖ := by
  rw [toH,toH,diagonal_sub,Matrix.l2_opNorm_diagonal,pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro i
  rw [← Complex.ofReal_sub,Complex.norm_real]
  exact norm_le_pi_norm (x-y) i

theorem toH_meas {x : W → ListOf D} (hm : Measurable x) :
    Measurable (fun w => toH (x w)) := by
  apply RecordKernel.entries
  intro i j
  by_cases e : i = j
  · subst j
    simp only [toH,diagonal_apply_eq]
    exact Complex.measurable_ofReal.comp ((measurable_pi_apply i).comp hm)
  · simp [toH,diagonal_apply_ne _ e]

def Href (h : 0 < l) (C : ℝ) (d : ℕ) := toH (Eref h C d)
def Oref (h : 0 < l) (R : Reference D) :=
  selectedBohrCoupling (canonicalHeatQ l) (Cquant h R)

def joint (h : 0 < l) (ha : 0 < a) (C : ℝ) (R : Reference D) (w : Sample) : ℝ :=
  max ‖toH (energy l a C (readRaw D w)) - Href h C D‖
      ‖selectedBohrCoupling (canonicalHeatQ l) (Bp h ha R w) - Oref h R‖

/-- Operator version of the simultaneous comparison (1) on the original law. -/
theorem joint_small (bey : BeyTheorem24) (h : 0 < l) (ha : 0 < a) (C : ℝ)
    (R : ∀ d, Reference d) :
    Small (law h ha) (fun d => joint h ha C (R d)) := by
  let c : ℂ := selectedBohrCouplingScale (canonicalHeatQ l)
  have he := energy_small bey h ha C
  have hb := (coupling_small bey h ha R).scale (norm_nonneg c)
  refine (he.add hb).mono (fun d => ?_) (fun _ _ => le_max_of_le_left (norm_nonneg _)) ?_
  · exact (((toH_meas (RecordKernel.hard_meas h a C d)).sub measurable_const).norm).max
      (((RecordKernel.selected_meas _ (RecordKernel.Bp_meas h ha (R d))).sub measurable_const).norm)
  intro d hd w
  refine max_le ((toH_diff _ _).trans (le_add_of_nonneg_right (hb.nn d w))) ?_
  unfold Oref selectedBohrCoupling
  rw [← smul_sub,norm_smul]
  exact le_add_of_nonneg_left (he.nn d w)

#print axioms coupling_small
#print axioms level_small
#print axioms energy_small
#print axioms toH_diff
#print axioms toH_meas
#print axioms joint_small
end SixBirdsBH.Replica.Gravitational.SourceLimit
