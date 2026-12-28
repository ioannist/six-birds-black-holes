import SixBirdsBH.Replica.Gravitational.EditedTilt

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
inductive Side | base | dark | plus

def Side.E (v : Side) (Φ : ℝ) (x : Frame D) : ListOf D :=
  match v with
  | .base => x.E
  | .dark => darkBohrEnergy x.E
  | .plus => plusBohrEnergy x.E Φ x.ξ

def Side.B (v : Side) (x : Frame D) : Coupling D :=
  match v with
  | .base => x.B
  | .dark => darkBohrCoupling x.B
  | .plus => plusBohrCoupling x.B

theorem floor (v : Side) {x : Frame D} (hf : Floors Φ β lo hi C x) :
    C * D ≤ massAt β lo hi (v.E Φ x) := by
  cases v
  · exact hf.1
  · exact hf.2.1
  · exact hf.2.2

theorem two_cost (hD : 2 ≤ D) {E : ListOf D} (he : ∀ i, 0 ≤ E i) (hb : 0 ≤ β) :
    |massAt β lo hi (darkBohrEnergy E) - massAt β lo hi E| ≤ 2 := by
  unfold massAt
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans (b := ∑ i : Fin D,
      if i.val < 2 then (1:ℝ) else 0) (sum_le_sum fun i _ => ?_) ?_)
  · by_cases hi' : i.val < 2
    · rw [if_pos hi',abs_le]
      have hd : 0 ≤ darkBohrEnergy E i := by simp [darkBohrEnergy,hi']
      obtain ⟨hl,hu⟩ := stub_in (lo:=lo) (hi:=hi) hb (he i)
      obtain ⟨hl',hu'⟩ := stub_in (lo:=lo) (hi:=hi) hb hd
      constructor <;> linarith
    simp [stub,darkBohrEnergy,hi']
  · let U : Finset (Fin D) := {⟨0, by omega⟩, ⟨1,by omega⟩}
    have hs : univ.filter (fun i : Fin D => i.val < 2) ⊆ U := by
      intro i hi'
      have hl := (mem_filter.mp hi').2
      have hu : i = ⟨0, by omega⟩ ∨ i = ⟨1, by omega⟩ := by
        rcases Nat.lt_succ_iff_lt_or_eq.mp hl with h|h
        · exact .inl (Fin.ext (Nat.lt_one_iff.mp h))
        · exact .inr (Fin.ext h)
      simpa [U] using hu
    simp only [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast (Finset.card_le_card hs).trans Finset.card_le_two

def tickShift (Φ β : ℝ) (D : ℕ) := β * ((1/(2*Φ))*plusBohrEpsilon D)

theorem one_shift (x : Frame D) (hΦ : 0 < Φ) (hξ : x.ξ ∈ Icc 1 2)
    (i : Fin D) :
    Side.plus.E Φ x i - Side.dark.E Φ x i ∈ Icc 0 (1/(2*Φ)*plusBohrEpsilon D) := by
  have hd : 0 < (D:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  have hi' : (i.val:ℝ)/D ≤ 1 := (div_le_one hd).mpr (by exact_mod_cast i.isLt.le)
  have he : 0 ≤ plusBohrEpsilon D := by unfold plusBohrEpsilon; positivity
  have hξ' := zero_le_one.trans hξ.1
  rw [show Side.plus.E Φ x i - Side.dark.E Φ x i =
    1/(4*Φ)*plusBohrEpsilon D*x.ξ*(i.val/D:ℝ) by simp only [Side.E,plusBohrEnergy];ring]
  refine ⟨by positivity,?_⟩
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hξ.2
    (show 0 ≤ 1/(4*Φ)*plusBohrEpsilon D by positivity)) hi' (by positivity) (by positivity)).trans_eq ?_
  field_simp
  ring

#print axioms Side.E
#print axioms Side.B
#print axioms floor
#print axioms two_cost
#print axioms tickShift
#print axioms one_shift
end SixBirdsBH.Replica.Gravitational.MarkedLimit.Edited
