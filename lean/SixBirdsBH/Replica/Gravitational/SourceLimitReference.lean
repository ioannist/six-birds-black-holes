import SixBirdsBH.Replica.Gravitational.SourceLimitGrid
import SixBirdsBH.Replica.Gravitational.SourceLimitRatio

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

def scaled (l : ℝ) (R : Reference D) (x : ListOf D) :=
  bohrMehlerBaseMatrix l x (oldLevel l R.r) (off l R.e R.W)

/-- Formula (9) of the native four-insertion calculation. -/
def Cquant (h : 0 < l) (R : Reference D) := scaled l R (quant h D)

theorem scaled_le (h : 0 < l) (R : Reference D) {x : ListOf D} (hx : UnitBand l x) :
    ‖scaled l R x‖ ≤ limitPrice l :=
  (bohr_mehler_base_schur_bound h _ _ hx (reference_unit h R.r) _).trans
    (mul_le_mul_of_nonneg_left (off_le l R.e R.W) (Real.exp_pos _).le)

theorem reference_le (h : 0 < l) (R : Reference D) : ‖Cquant h R‖ ≤ limitPrice l :=
  scaled_le h R (quant_band h D)

theorem scaled_meas (h : 0 < l) (a : ℝ) (R : Reference D) :
    Measurable (fun w => scaled l R (level l a D w)) := by
  apply RecordKernel.entries
  intro i j
  let A := Icc (-bohrRawRadius l) (bohrRawRadius l)
  let s := oldLevel l R.r
  let z (w) := (level l a D w i,level l a D w j)
  have hz : Measurable z := ((measurable_pi_apply i).comp (level_meas h a D)).prodMk
    ((measurable_pi_apply j).comp (level_meas h a D))
  have hs (w) : z w ∈ A ×ˢ A :=
    ⟨band_slot h (level_band h a D w) i,band_slot h (level_band h a D w) j⟩
  have hc := bohr_mehler_ratio_continuousOn h (reference_unit h R.r i) (reference_unit h R.r j)
  have hm := (continuousOn_iff_continuous_restrict.mp hc).measurable.comp
    (hz.subtype_mk (p := fun v => v ∈ A ×ˢ A) (h := hs))
  exact (Complex.measurable_ofReal.comp hm).mul_const (off l R.e R.W i j)

theorem base_limit (h : 0 < l) (R : ∀ d, Reference d) (x : ∀ d, ListOf d)
    (hx : ∀ d, UnitBand l (x d))
    (ht : Tendsto (fun d => ‖x d - quant h d‖) atTop (𝓝 0)) :
    Tendsto (fun d => ‖scaled l (R d) (x d) - Cquant h (R d)‖) atTop (𝓝 0) := by
  have he := (((price_zero h hx (quant_band h) ht).rexp).sub_const 1).mul_const (limitPrice l)
  rw [Real.exp_zero,sub_self,zero_mul] at he
  refine squeeze_zero (fun _ => norm_nonneg _) (fun d => ?_) he
  unfold scaled
  rw [base_compose h (hx d) (quant_band h d) (reference_unit h (R d).r)]
  refine (error_from_ratio h (hx d) (quant_band h d) (Cquant h (R d))).trans ?_
  exact mul_le_mul_of_nonneg_left (reference_le h (R d)) (sub_nonneg.mpr
    (Real.one_le_exp_iff.mpr (tsum_nonneg (cost_nn h _ _))))

theorem scaled_small (bey : BeyTheorem24) (h : 0 < l) (ha : 0 < a) (R : ∀ d, Reference d) :
    Small (law h ha) (fun d w => ‖scaled l (R d) (level l a d w) - Cquant h (R d)‖) :=
  grid_small bey h ha (fun d x => ‖scaled l (R d) x - Cquant h (R d)‖)
    (fun d => ((scaled_meas h a (R d)).sub measurable_const).norm)
    (fun _ _ _ => norm_nonneg _)
    (fun d _ hx => (norm_sub_le _ _).trans (add_le_add (scaled_le h (R d) hx)
      (reference_le h (R d)))) (base_limit h R)

#print axioms reference_le
#print axioms scaled_meas
#print axioms base_limit
#print axioms scaled_small
end SixBirdsBH.Replica.Gravitational.SourceLimit
