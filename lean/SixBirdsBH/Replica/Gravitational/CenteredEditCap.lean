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
local instance capMeas : MeasurableSpace (Coupling D) := borel _
local instance capBorel : BorelSpace (Coupling D) := ⟨rfl⟩

def partition (β : ℝ) (E : ListOf D) : ℝ := (∑ i, Real.exp (-(β*E i))) / D
def oven (b : ℕ → ℝ) : Action := fun d E _ =>
  diagOf (flow (-(b d:ℂ))) E
def reciprocal (b : ℕ → ℝ) : Action := fun d E _ =>
  ((partition (b d) E:ℂ))⁻¹ • (1 : Coupling d)

theorem floor_cap {E : ListOf D} (hd : 0 < D) (hb : 0 ≤ β) (hl : β ≤ L)
    (hu : 0 ≤ U) (he : ∀ i, E i ∈ Icc 0 U) :
    Real.exp (-(L*U)) ≤ partition β E := by
  rw [partition,le_div_iff₀ (by positivity : 0 < (D:ℝ)),mul_comm]
  have hw (i : Fin D) : Real.exp (-(L*U)) ≤ Real.exp (-(β*E i)) :=
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul hl (he i).2 (he i).1 (hb.trans hl)))
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
    Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hw i)

theorem cap_eq (E : ListOf D) (B : Coupling D) (b : ℕ → ℝ) :
    average (oven b) D E B = (partition (b D) E:ℂ) • (1 : Coupling D) := by
  simp [average,oven,flat,diagOf,Matrix.trace_diagonal,partition,flow,Complex.ofReal_exp]

theorem unit_cap (hd : 0 < D) (b : ℕ → ℝ) (hb : 0 ≤ b D) (hl : b D ≤ L)
    (hu : 0 ≤ U) {E : ListOf D} (he : ∀ i, E i ∈ Icc 0 U) (B : Coupling D) :
    UnitAt (average (oven b) D E B) (reciprocal b D E B) (Real.exp (-(L*U)))⁻¹ := by
  haveI : NeZero D := ⟨hd.ne'⟩
  have ht := floor_cap hd hb hl hu he
  have hz := (Real.exp_pos _).trans_le ht
  have hn : (partition (b D) E:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz.ne'
  rw [cap_eq,reciprocal]
  constructor
  · rw [norm_smul,norm_one,mul_one,norm_inv,Complex.norm_real,Real.norm_of_nonneg hz.le]
    exact (inv_le_inv₀ hz (Real.exp_pos _)).mpr ht
  · rw [smul_mul_assoc,one_mul,smul_smul,inv_mul_cancel₀ hn,one_smul]
  rw [smul_mul_assoc,one_mul,smul_smul,mul_inv_cancel₀ hn,one_smul]

#print axioms partition
#print axioms oven
#print axioms reciprocal
#print axioms floor_cap
#print axioms cap_eq
#print axioms unit_cap
end SixBirdsBH.Replica.Gravitational.CenteredEdit
