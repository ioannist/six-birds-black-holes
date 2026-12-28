import SixBirdsBH.Replica.Gravitational.SourceLimitOperators
import SixBirdsBH.Replica.Gravitational.SourceLimitPrices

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


theorem Eref_bound (h : 0 < l) (C : ℝ) (i : Fin D) :
    |Eref h C D i| ≤ |C| * 2 := by
  rw [Eref,abs_mul]
  exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (by
    rw [abs_one]; linarith [quant_band h D i])) (abs_nonneg _)

theorem Href_bound (h : 0 < l) (C : ℝ) (d : ℕ) :
    ‖Href h C d‖ ≤ |C| * 2 := by
  rw [Href,toH,l2_opNorm_diagonal,pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  rw [Complex.norm_real,Real.norm_eq_abs]
  exact Eref_bound h C i

def Oprice (l : ℝ) := ‖(selectedBohrCouplingScale (canonicalHeatQ l) : ℂ)‖ * limitPrice l

theorem Oref_bound (h : 0 < l) (R : Reference D) : ‖Oref h R‖ ≤ Oprice l := by
  rw [Oref,selectedBohrCoupling,norm_smul]
  exact mul_le_mul_of_nonneg_left (reference_le h R) (norm_nonneg _)

def envelope (h : 0 < l) (ha : 0 < a) (C : ℝ) (R : Reference D) (w : Sample) :=
  max 1 (max ‖toH (energy l a C (readRaw D w))‖
    (max ‖selectedBohrCoupling (canonicalHeatQ l) (Bp h ha R w)‖
      (max ‖Href h C D‖ ‖Oref h R‖)))

theorem envelope_price (bey : BeyTheorem24) (h : 0 < l) (ha : 0 < a) (C : ℝ)
    (R : ∀ d, Reference d) :
    Price (law h ha) (fun d => envelope h ha C (R d)) := by
  let K := max 1 (max (|C| * 2) (Oprice l))
  have hk : 1 ≤ K := le_max_left _ _
  have hx : |C| * 2 ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hy : Oprice l ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  have hs := joint_small bey h ha C R
  refine ⟨fun d => ?_,fun d w => le_max_of_le_left zero_le_one,
    K,zero_le_one.trans hk,_,hs,fun d hd w => ?_⟩
  · exact measurable_const.max ((toH_meas (RecordKernel.hard_meas h a C d)).norm.max
      ((RecordKernel.selected_meas _ (RecordKernel.Bp_meas h ha (R d))).norm.max measurable_const))
  have hu := (Href_bound h C d).trans hx
  have hv := (Oref_bound h (R d)).trans hy
  have hl : K ≤ K + joint h ha C (R d) w := le_add_of_nonneg_right (hs.nn d w)
  refine max_le (hk.trans hl) (max_le ?_ (max_le ?_ ((max_le hu hv).trans hl)))
  · exact (norm_le_norm_sub_add _ (Href h C d)).trans
      ((add_le_add (le_max_left _ _) hu).trans_eq (add_comm _ _))
  · exact (norm_le_norm_sub_add _ (Oref h (R d))).trans
      ((add_le_add (le_max_right _ _) hv).trans_eq (add_comm _ _))

theorem B_price (bey : BeyTheorem24) (h : 0 < l) (ha : 0 < a) (R : ∀ d, Reference d) :
    Price (law h ha) (fun d w => ‖Bp h ha (R d) w‖) := by
  refine ⟨fun d => (RecordKernel.Bp_meas h ha (R d)).norm,fun _ _ => norm_nonneg _,
    _,limit_nn l,_,coupling_small bey h ha R,fun d hd w => ?_⟩
  exact (norm_le_norm_sub_add _ (Cquant h (R d))).trans
    ((add_le_add (le_refl _) (reference_le h (R d))).trans_eq (add_comm _ _))

theorem int_all {f : ℕ → Sample → ℝ} (h : 0 < l) (ha : 0 < a) (hf : ∀ d, Measurable (f d))
    (hi : ∀ d, 2 ≤ d → Integrable (f d) (law h ha d)) (d : ℕ) :
    Integrable (f d) (law h ha d) := by
  by_cases hd : 2 ≤ d
  · exact hi d hd
  rw [law,dif_neg hd]
  exact integrable_dirac' (hf d).stronglyMeasurable (by simp)

theorem envelope_all {f : ℕ → Sample → ℝ} (h : 0 < l) (ha : 0 < a)
    (hf : Price (law h ha) f) (p : ℕ) :
    (∀ d, MemLp (fun w => f d w ^ p) 2 (law h ha d)) ∧
      ∃ B : ℝ, 0 ≤ B ∧ ∀ d, (∫ w, (f d w ^ p)^2 ∂law h ha d) ≤ B := by
  have hp := hf.power p
  have hs := hp.power 2
  obtain ⟨hi,B,hB,hb⟩ := hs.integral
  refine ⟨fun d => (memLp_two_iff_integrable_sq (hp.meas d).aestronglyMeasurable).mpr
    (int_all h ha hs.meas hi d),?_⟩
  let z (d) := ∫ w, (f d w ^ p)^2 ∂law h ha d
  refine ⟨max B (max (z 0) (z 1)),le_max_of_le_left hB,fun d => ?_⟩
  rcases Nat.lt_or_ge d 2 with hd | hd
  · interval_cases d
    · exact le_max_of_le_right (le_max_left _ _)
    · exact le_max_of_le_right (le_max_right _ _)
  exact le_max_of_le_left (hb d hd)

#print axioms Href_bound
#print axioms Oref_bound
#print axioms envelope_price
#print axioms B_price
#print axioms envelope_all
end SixBirdsBH.Replica.Gravitational.SourceLimit
