import SixBirdsBH.Replica.Gravitational.CenteredEditPair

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

/-- Horizontal edit A to B, vertical change from the deterministic
reference (A',B') to the draw (A,B). Only the mixed difference must
be small in unnormalized trace. -/
structure Stable (A A' B B' : Coupling D) (M δ : ℝ) : Prop where
  base : Near A A' M δ
  edit : Near B B' M δ
  shift : Local (B-A) (B'-A') M δ

theorem Stable.weaken (h : Stable A A' B B' M δ) (hg : 0 ≤ δ) (hm : M ≤ S) :
    Stable A A' B B' S δ :=
  ⟨h.base.weaken hg hm, h.edit.weaken hg hm, h.shift.weaken hg hm⟩

theorem Stable.add (h : Stable A A' B B' M δ) (k : Stable C C' E E' S δ) :
    Stable (A+C) (A'+C') (B+E) (B'+E') (M+S) δ := by
  refine ⟨h.base.add k.base,h.edit.add k.edit,?_⟩
  rw [add_sub_add_comm,add_sub_add_comm B']
  exact h.shift.add k.shift

theorem Stable.mul (h : Stable A A' B B' M δ) (k : Stable C C' E E' S δ) (hg : 0 ≤ δ) :
    Stable (A*C) (A'*C') (B*E) (B'*E') (4*M*S) δ := by
  have ht : 2*M*S ≤ 4*M*S := by nlinarith [mul_nonneg h.base.nn k.base.nn]
  refine ⟨(h.base.mul k.base).weaken hg ht,(h.edit.mul k.edit).weaken hg ht,?_⟩
  rw [show B*E - A*C = (B-A)*E + A*(E-C) by noncomm_ring,
    show B'*E' - A'*C' = (B'-A')*E' + A'*(E'-C') by noncomm_ring]
  exact ((h.shift.right k.edit).add (k.shift.left h.base)).weaken hg (by apply le_of_eq;ring)

/-- A full-rank perturbation costs D times its operator error. -/
theorem Stable.more (h : Stable A A' B B' M δ) (hg : 0 ≤ δ)
    (hD : 1 ≤ (D:ℝ)) (hδ : D * ‖X-B‖ ≤ L*δ) (hu : D * ‖X-B‖ ≤ L) :
    Stable A A' X B' (M+L) δ := by
  have hl := (show 0 ≤ (D:ℝ)*‖X-B‖ by positivity).trans hu
  have hh : ‖X-B‖ ≤ D * ‖X-B‖ := le_mul_of_one_le_left (norm_nonneg _) hD
  have hp := le_add_of_nonneg_right (a:=M) hl
  refine ⟨h.base.weaken hg hp,
    ⟨(show ‖X‖ ≤ ‖X-B‖+‖B‖ by simpa using norm_add_le (X-B) B).trans ((add_le_add (hh.trans hu) h.edit.live).trans_eq (add_comm _ _)),
     h.edit.ref.trans hp,?_⟩,⟨?_,h.shift.ref.weaken hp,?_⟩⟩
  · rw [add_mul,add_comm]
    exact (show ‖X-B'‖ ≤ ‖X-B‖+‖B-B'‖ by simpa using norm_add_le (X-B) (B-B')).trans (add_le_add (hh.trans hδ) h.edit.change)
  · rw [show X-A = (B-A)+(X-B) by abel]
    exact h.shift.live.add ((low (le_refl _)).weaken hu)
  · rw [show X-A-(B'-A')=(B-A-(B'-A'))+(X-B) by abel,add_mul]
    exact h.shift.change.add ((low (le_refl _)).weaken hδ)

#print axioms Stable
#print axioms Stable.weaken
#print axioms Stable.add
#print axioms Stable.mul
#print axioms Stable.more
end SixBirdsBH.Replica.Gravitational.CenteredEdit
