import SixBirdsBH.Replica.Gravitational.EditedPartition

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.MarkedLimit.Edited
open Matrix Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Matrix BigOperators Matrix.Norms.L2Operator
set_option maxHeartbeats 960000
open SoftClock TwinRecord HardRecord BohrSpectralQuantiles BohrBeyEquilibrium BohrThermalEmissionContinuumReturn BohrBeyRigidity
variable {l a C β lo hi Φ M K L q g Ω T F S : ℝ} {D : ℕ}
variable {W : Type*} [MeasurableSpace W]

open SourceLimit
variable {n : ℕ → ℕ} {δ ε η r : ℝ} {k m : ℕ}
variable {H : Type*} [MetricSpace H] [CompactSpace H]
open RecordKernel
variable {R : ℝ} {j : ℕ}


open _root_.Finset hiding Icc
theorem stub_shift {u v : ListOf D} (hb : 0 ≤ β) {i : Fin D} (hu : 0 ≤ u i)
    (hs : v i - u i ∈ Icc 0 r) :
    |stub β lo hi v i - stub β lo hi u i| ≤ β*r +
      if (v i ∈ Icc lo hi ↔ u i ∉ Icc lo hi) then (1:ℝ) else 0 := by
  obtain ⟨hl,hh⟩ := hs
  have hn := mul_nonneg hb (hl.trans hh)
  by_cases hp : v i ∈ Icc lo hi ↔ u i ∉ Icc lo hi
  · rw [if_pos hp,abs_le]
    obtain ⟨hu₁,hu₂⟩ := stub_in (lo:=lo) (hi:=hi) (E:=u) hb hu
    obtain ⟨hv₁,hv₂⟩ := stub_in (lo:=lo) (hi:=hi) (E:=v) (i:=i) hb (by linarith)
    constructor <;> linarith
  rw [if_neg hp,add_zero]
  by_cases hi' : u i ∈ Icc lo hi
  · have hv : v i ∈ Icc lo hi := by tauto
    have hu' := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hb hu))
    have ha := mul_nonneg hb hl
    have ht := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ha)
    simp only [stub,if_pos hv,if_pos hi']
    rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_exp.mpr (by linarith))),neg_sub,
      show Real.exp (-(β*v i)) = Real.exp (-(β*u i))*Real.exp (-(β*(v i-u i))) by
        rw [←Real.exp_add];congr 1;ring,←mul_one (Real.exp (-(β*u i)))]
    simp only [mul_one]
    nlinarith [mul_le_mul_of_nonneg_right hu' (sub_nonneg.mpr ht),
      Real.add_one_le_exp (-(β*(v i-u i))),mul_le_mul_of_nonneg_left hh hb]
  have hv : v i ∉ Icc lo hi := by tauto
  simpa [stub,hv,hi'] using hn

theorem shift_cost (x : Frame D) (hΦ : 0 < Φ) (hξ : x.ξ ∈ Icc 1 2)
    (he : ∀ i, 0 ≤ x.E i) (hb : 0 ≤ β) (hd : 0 < (D:ℝ)) :
    |massAt β lo hi (Side.plus.E Φ x) - massAt β lo hi (Side.dark.E Φ x)| ≤
      D * (tickShift Φ β D + Crossing lo hi Φ x) := by
  unfold massAt
  rw [←sum_sub_distrib]
  have hu (i : Fin D) : 0 ≤ Side.dark.E Φ x i := by
    simp only [Side.E,darkBohrEnergy];split <;> [exact le_rfl;exact he i]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ =>
    stub_shift (lo:=lo) (hi:=hi) hb (hu i) (one_shift x hΦ hξ i)).trans_eq ?_)
  rw [sum_add_distrib,mul_add]
  simp [tickShift,Crossing,Side.E,mul_div_cancel₀ _ hd.ne']

#print axioms stub_shift
#print axioms shift_cost
end SixBirdsBH.Replica.Gravitational.MarkedLimit.Edited
