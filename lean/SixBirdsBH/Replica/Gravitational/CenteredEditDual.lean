import SixBirdsBH.Replica.Gravitational.EditedMeasured
import SixBirdsBH.Replica.Gravitational.SourceLimitReturn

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


/-- Control against every right multiplier. Products on the left
are moved through by cyclicity. No dimension enters that step. -/
def Bill (X : Coupling D) (P : ℝ) : Prop :=
  0 ≤ P ∧ ∀ Y : Coupling D, ‖(X*Y).trace‖ ≤ P*‖Y‖

theorem dim (X : Coupling D) : ‖X.trace‖ ≤ D * ‖X‖ := by
  calc ‖∑ i, X i i‖
      ≤ ∑ i, ‖X i i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin D, ‖X‖ := Finset.sum_le_sum fun i _ => entry_le X i i
    _ = D * ‖X‖ := by simp

theorem Bill.weaken (h : Bill X P) (hu : P ≤ Q) : Bill X Q :=
  ⟨h.1.trans hu,fun Y => (h.2 Y).trans (mul_le_mul_of_nonneg_right hu (norm_nonneg Y))⟩

theorem low (h : ‖X‖ ≤ M) : Bill X (D*M) := by
  have hn := (norm_nonneg _).trans h
  refine ⟨by positivity,fun Y => (dim _).trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
    (mul_le_mul_of_nonneg_right h (norm_nonneg _))) (by positivity)

theorem Bill.trace (h : Bill X P) : ‖X.trace‖ ≤ P := by
  have ht := h.2 1
  rw [mul_one] at ht
  exact ht.trans (mul_le_of_le_one_right h.1 (by
    rcases D.eq_zero_or_pos with hd|hd
    · subst D; simp [show (1:Coupling 0) = 0 from Subsingleton.elim _ _]
    haveI : NeZero D := ⟨hd.ne'⟩
    exact norm_one.le))

theorem Bill.add (h : Bill X P) (g : Bill Y Q) : Bill (X+Y) (P+Q) := by
  refine ⟨add_nonneg h.1 g.1,fun W => ?_⟩
  rw [add_mul,Matrix.trace_add,add_mul]
  exact (norm_add_le _ _).trans (add_le_add (h.2 W) (g.2 W))

theorem Bill.neg (h : Bill X P) : Bill (-X) P := by
  refine ⟨h.1,fun W => ?_⟩
  simpa only [neg_mul,Matrix.trace_neg,norm_neg] using h.2 W

theorem Bill.right (h : Bill X P) (g : ‖Y‖ ≤ Q) : Bill (X*Y) (P*Q) := by
  refine ⟨mul_nonneg h.1 ((norm_nonneg _).trans g),fun W => ?_⟩
  rw [mul_assoc,mul_assoc]
  exact (h.2 _).trans (mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
    (mul_le_mul_of_nonneg_right g (norm_nonneg _))) h.1)

theorem Bill.left (h : Bill X P) (g : ‖Y‖ ≤ Q) : Bill (Y*X) (Q*P) := by
  refine ⟨mul_nonneg ((norm_nonneg _).trans g) h.1,fun W => ?_⟩
  rw [mul_assoc,Matrix.trace_mul_comm, mul_assoc, mul_comm Q P, mul_assoc, mul_comm Q ‖W‖]
  exact (h.2 _).trans (mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
    (mul_le_mul_of_nonneg_left g (norm_nonneg _))) h.1)

#print axioms Bill
#print axioms dim
#print axioms Bill.weaken
#print axioms low
#print axioms Bill.trace
#print axioms Bill.add
#print axioms Bill.neg
#print axioms Bill.right
#print axioms Bill.left
end SixBirdsBH.Replica.Gravitational.CenteredEdit
