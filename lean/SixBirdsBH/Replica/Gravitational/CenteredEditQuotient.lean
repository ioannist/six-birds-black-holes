import SixBirdsBH.Replica.Gravitational.CenteredEditMultipliers
import SixBirdsBH.Replica.Gravitational.CenteredEditCap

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


variable (s : Setup) {f g : Action}
local instance : MeasurableSpace (Coupling D) := borel _
local instance : BorelSpace (Coupling D) := ⟨rfl⟩

theorem inv_meas (b : ℕ → ℝ) (v : Edited.Side) (d : ℕ) :
    Measurable (eval s (reciprocal b) v d) := by
  have hm := (Edited.data s v d).1
  have hz : Measurable (fun w => partition (b d) (Edited.level s v d w)) :=
    (Finset.measurable_sum _ fun i _ =>
      ((measurable_const.mul ((measurable_pi_apply i).comp hm)).neg).exp).div_const _
  exact ((Complex.measurable_ofReal.comp hz).inv).smul (measurable_const (a:=(1:Coupling d)))

theorem inv_covered {b : ℕ → ℝ} (hb : ∀ d, b d ∈ Icc 0 L) :
    Covered s (reciprocal b) := by
  let Z := 66*flowCost (band s) L + flowCost (band s) L*(1/(2*s.Φ))
  have hz (d : ℕ) : ‖-(b d:ℂ)‖ ≤ L := by
    rw [norm_neg,Complex.norm_real,Real.norm_of_nonneg (hb d).1]
    exact (hb d).2
  have ht : Paid s (average (oven b)) (fun _ _ => Z) := (heat_paid s hz).average
  let J := (Real.exp (-(L*band s)))⁻¹
  have hm : 0 ≤ Z := by
    have hu := s.hΦ
    have hl := (hb 0).1.trans (hb 0).2
    unfold Z flowCost
    positivity
  have hn : 0 ≤ inverseCost J Z := by unfold inverseCost capPrice J;dsimp;positivity
  have hs (d : ℕ) (hd : 2 ≤ d) (w : World) (hw : w.2 ∈ Icc 1 2) :
      ‖eval s (reciprocal b) .plus d w - eval s (reciprocal b) .dark d w‖ ≤
        inverseCost J Z * plusBohrEpsilon d := by
    have hu {E : ListOf d} (he : ∀ i, E i ∈ Icc 0 (band s)) :=
      unit_cap (show 0 < d by omega) b (hb d).1 (hb d).2 (band_pos s).le he
    have he := (ht.sides d hd w hw).inverse
      (hu (current_in s true hw) (currentB s true d w))
      (hu (current_in s false hw) (currentB s false d w)) (eps_nonneg d)
    have hJ : 0 ≤ J := by unfold J; positivity
    have hle : capPrice J Z ≤ inverseCost J Z := by
      exact le_add_of_nonneg_right (by unfold capPrice; positivity)
    exact (he.weaken (eps_nonneg d) hle).change
  refine ⟨_,⟨inv_meas s b,Price.const hn,?_,hs⟩⟩
  intro d hd w hw p
  have hu {E : ListOf d} (he : ∀ i, E i ∈ Icc 0 (band s)) :=
    unit_cap (show 0 < d by omega) b (hb d).1 (hb d).2 (band_pos s).le he
  exact (ht.estimate d hd w hw p).inverse (width_nn s d w)
    (hu (base_in s hw) (baseB s d w)) (hu (ref_in s) (refB s d))
    (hu (current_in s p hw) (currentB s p d w))
    (hu (dark_ref_in s) (darkBohrCoupling (refB s d)))

def hh (f : Action) (b : ℕ → ℝ) := times f (reciprocal b)

theorem Covered.hh {s : Setup} (hf : Covered s f) {b : ℕ → ℝ} (hb : ∀ d, b d ∈ Icc 0 L) :
    Covered s (hh f b) := hf.times (inv_covered s hb)

theorem quotient (f : Action) (b : ℕ → ℝ) (E : ListOf D) (B : Coupling D) :
    (hh f b D E B).trace = (f D E B).trace / (partition (b D) E:ℂ) := by
  simp [hh,times,reciprocal,div_eq_mul_inv,mul_comm]

#print axioms inv_meas
#print axioms inv_covered
#print axioms hh
#print axioms Covered.hh
#print axioms quotient
end SixBirdsBH.Replica.Gravitational.CenteredEdit
