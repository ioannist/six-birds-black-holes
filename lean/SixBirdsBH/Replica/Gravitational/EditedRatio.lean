import SixBirdsBH.Replica.Gravitational.EditedShift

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


def price (Φ β lo hi : ℝ) (x : Frame D) :=
  tickShift Φ β D + Crossing lo hi Φ x + 2/(D:ℝ)

theorem cost (v : Side) (hD : 2 ≤ D) (x : Frame D) (hΦ : 0 < Φ) (hξ : x.ξ ∈ Icc 1 2)
    (he : ∀ i, 0 ≤ x.E i) (hb : 0 ≤ β) :
    |massAt β lo hi (v.E Φ x) - massAt β lo hi x.E| ≤ D * price Φ β lo hi x := by
  have hd : 0 < (D:ℝ) := by exact_mod_cast Nat.zero_lt_two.trans_le hD
  have hs := shift_cost (lo:=lo) (hi:=hi) x hΦ hξ he hb hd
  have hu := two_cost (lo:=lo) (hi:=hi) hD he hb
  unfold price
  rw [mul_add,mul_div_cancel₀ _ hd.ne']
  cases v
  · simp only [Side.E,sub_self,abs_zero]
    exact add_nonneg ((abs_nonneg _).trans hs) (by norm_num)
  · exact hu.trans (le_add_of_nonneg_left ((abs_nonneg _).trans hs))
  exact (abs_sub_le _ (massAt β lo hi (Side.dark.E Φ x)) _).trans (add_le_add hs hu)

theorem ratio (v : Side) (hD : 2 ≤ D) (x : Frame D) (hΦ : 0 < Φ) (hξ : x.ξ ∈ Icc 1 2)
    (he : ∀ i, 0 ≤ x.E i) (hb : 0 ≤ β) {u : ℝ} (hu : 0 ≤ u) (hc : 0 < C)
    (hf : Floors Φ β lo hi C x) :
    |tilt β lo hi u (v.E Φ x) - tilt β lo hi u x.E| ≤
      (price Φ (β+u) lo hi x + price Φ β lo hi x)/C := by
  have hd : 0 < (D:ℝ) := by exact_mod_cast Nat.zero_lt_two.trans_le hD
  have ho := (mul_pos hc hd).trans_le hf.1
  have hv := (mul_pos hc hd).trans_le (floor v hf)
  have hz := tilt_in hu he ho
  have hr : |tilt β lo hi u x.E| ≤ 1 := by rw [abs_of_nonneg hz.1];exact hz.2
  rw [le_div_iff₀ hc,←mul_le_mul_iff_left₀ hd,mul_assoc]
  refine (mul_le_mul_of_nonneg_left (floor v hf) (abs_nonneg _)).trans ?_
  rw [←abs_of_pos hv, ←abs_mul,sub_mul,show
      tilt β lo hi u (v.E Φ x) * massAt β lo hi (v.E Φ x) =
        massAt (β+u) lo hi (v.E Φ x) from div_mul_cancel₀ _ hv.ne']
  have heq : tilt β lo hi u x.E * massAt β lo hi x.E = massAt (β+u) lo hi x.E :=
    div_mul_cancel₀ _ ho.ne'
  rw [show massAt (β+u) lo hi (v.E Φ x) - tilt β lo hi u x.E * massAt β lo hi (v.E Φ x) =
    (massAt (β+u) lo hi (v.E Φ x) - massAt (β+u) lo hi x.E) -
      tilt β lo hi u x.E * (massAt β lo hi (v.E Φ x) - massAt β lo hi x.E) by
        rw [mul_sub,heq];ring, mul_comm _ (D:ℝ),mul_add]
  refine (abs_sub _ _).trans (add_le_add (cost v hD x hΦ hξ he (add_nonneg hb hu)) ?_)
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) hr).trans (cost v hD x hΦ hξ he hb)

#print axioms price
#print axioms cost
#print axioms ratio
end SixBirdsBH.Replica.Gravitational.MarkedLimit.Edited
