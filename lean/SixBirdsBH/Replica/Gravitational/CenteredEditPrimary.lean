import SixBirdsBH.Replica.Gravitational.CenteredEditClass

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

theorem eps_width (d : ℕ) (w : World) : d*plusBohrEpsilon d ≤ width s d w :=
  le_add_of_nonneg_left (add_nonneg (norm_nonneg _) (norm_nonneg _))

theorem Stable.split {A A' B B' : Coupling D}
    (h : Stable A A' B B' M δ) (hd : 1 ≤ (D:ℝ))
    (hδ : D*plusBohrEpsilon D ≤ δ) (hL : 0 ≤ L)
    (hu : ‖X-B‖ ≤ L*plusBohrEpsilon D) :
    Stable A A' X B' (M+L) δ := by
  have hh : D*‖X-B‖ ≤ L*(D*plusBohrEpsilon D) :=
    (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ (D:ℝ))).trans_eq (by ring)
  exact h.more ((eps_nn _).trans hδ) hd (hh.trans (mul_le_mul_of_nonneg_left hδ hL))
    (hh.trans (mul_le_of_le_one_right hL (eps_le hd)))

def primary : Action := fun _ _ B => B
def budget (d : ℕ) (w : World) := 1 + limitPrice s.l + width s d w

theorem budget_price (bey : BeyTheorem24) : Price (μ s) (budget s) :=
  (Price.const (add_nonneg zero_le_one (limit_nn _))).add (toPrice (small s bey))

theorem B_near (d : ℕ) (w : World) :
    Near (baseB s d w) (refB s d) (budget s d w) (width s d w) := by
  have hc : ‖refB s d‖ ≤ limitPrice s.l := reference_le s.h (s.R d)
  have he : ‖baseB s d w - refB s d‖ ≤ width s d w :=
    (le_add_of_nonneg_left (norm_nonneg _)).trans (le_add_of_nonneg_right (eps_nn _))
  have hg := width_nn s d w
  unfold budget
  refine ⟨(norm_le_norm_sub_add _ (refB s d)).trans ?_,by linarith,
    he.trans (le_mul_of_one_le_left hg (by linarith [limit_nn s.l]))⟩
  linarith

theorem primary_meas (v : Edited.Side) (d : ℕ) : Measurable (eval s primary v d) := by
  let B := baseB s d
  have hb : Measurable B := (RecordKernel.Bp_meas s.h s.ha (s.R d)).comp measurable_fst
  have hk : Measurable (fun w => darkBohrCoupling (B w)) := by
    refine RecordKernel.entries (fun i j => ?_)
    unfold darkBohrCoupling
    split <;> first | exact measurable_const | exact (RecordKernel.entry i j).comp hb
  cases v
  · exact hb
  · exact hk
  exact RecordKernel.entries fun i j => ((RecordKernel.entry i j).comp hk).add measurable_const

theorem primary_paid (bey : BeyTheorem24) :
    Paid s primary (fun d w => 64*budget s d w + 1) := by
  refine ⟨primary_meas s,((Price.const (by norm_num : (0:ℝ) ≤ 64)).mul
    (budget_price s bey)).add (Price.const zero_le_one),?_,?_⟩
  case refine_2 =>
    intro d hd w _
    have he := (budget_price s bey).nn d w
    exact (plusBohrCoupling_diff_norm_le hd (baseB s d w)).trans
      (le_mul_of_one_le_left (eps_nonneg d) (by linarith))
  intro d hd w hw p
  have h := compress (B_near s d w) (by omega) (width_nn s d w)
  cases p
  · exact h.weaken (width_nn s d w) (le_add_of_nonneg_right zero_le_one)
  exact h.split (by exact_mod_cast (show 1 ≤ d by omega)) (eps_width s d w) zero_le_one
    (by rw [one_mul]; exact plusBohrCoupling_diff_norm_le hd (baseB s d w))

#print axioms eps_width
#print axioms Stable.split
#print axioms primary
#print axioms budget
#print axioms budget_price
#print axioms B_near
#print axioms primary_meas
#print axioms primary_paid
end SixBirdsBH.Replica.Gravitational.CenteredEdit
