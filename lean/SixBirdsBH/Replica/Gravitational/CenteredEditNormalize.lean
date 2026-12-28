import SixBirdsBH.Replica.Gravitational.CenteredEditProduct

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


variable {A A' B B' C C' E E' : Coupling D}

def flat (X : Coupling D) : Coupling D := (X.trace/(D:ℂ)) • (1 : Coupling D)

theorem flat_sub (A B : Coupling D) : flat (A-B) = flat A - flat B := by
  rw [flat,Matrix.trace_sub,sub_div,sub_smul]
  rfl

theorem flat_norm (hd : 0 < D) (A : Coupling D) : D * ‖flat A‖ = ‖A.trace‖ := by
  haveI : NeZero D := ⟨hd.ne'⟩
  rw [flat,norm_smul,norm_one,mul_one,norm_div,Complex.norm_natCast,mul_div_cancel₀ _ (by positivity)]

theorem flat_le (hd : 0 < D) (A : Coupling D) : ‖flat A‖ ≤ ‖A‖ := by
  apply (mul_le_mul_iff_right₀ (show 0 < (D:ℝ) by positivity)).mp
  rw [flat_norm hd]
  exact dim A

theorem Bill.flat (h : Bill A M) (hd : 0 < D) : Bill (flat A) M :=
  (low (le_refl _)).weaken ((flat_norm hd A).trans_le h.trace)

theorem Near.flat (h : Near A A' M δ) (hd : 0 < D) : Near (flat A) (flat A') M δ := by
  refine ⟨(flat_le hd A).trans h.live,(flat_le hd A').trans h.ref,?_⟩
  rw [←flat_sub]
  exact (flat_le hd _).trans h.change

theorem Stable.flat (h : Stable A A' B B' M δ) (hd : 0 < D) :
    Stable (flat A) (flat A') (flat B) (flat B') M δ := by
  refine ⟨h.base.flat hd,h.edit.flat hd,?_⟩
  rw [←flat_sub,←flat_sub]
  refine ⟨h.shift.live.flat hd,h.shift.ref.flat hd,?_⟩
  rw [←flat_sub]
  exact h.shift.change.flat hd

#print axioms flat
#print axioms flat_sub
#print axioms flat_norm
#print axioms flat_le
#print axioms Bill.flat
#print axioms Near.flat
#print axioms Stable.flat
end SixBirdsBH.Replica.Gravitational.CenteredEdit
