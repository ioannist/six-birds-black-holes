import SixBirdsBH.Replica.Gravitational.CenteredEditDual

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

structure Near (A A' : Coupling D) (M δ : ℝ) : Prop where
  live : ‖A‖ ≤ M
  ref : ‖A'‖ ≤ M
  change : ‖A-A'‖ ≤ M*δ

structure Local (A A' : Coupling D) (M δ : ℝ) : Prop where
  live : Bill A M
  ref : Bill A' M
  change : Bill (A-A') (M*δ)

theorem Near.nn (h : Near A A' M δ) : 0 ≤ M := (norm_nonneg _).trans h.live

theorem Near.weaken (h : Near A A' M δ) (hg : 0 ≤ δ) (hm : M ≤ S) : Near A A' S δ :=
  ⟨h.live.trans hm,h.ref.trans hm,h.change.trans (mul_le_mul_of_nonneg_right hm hg)⟩

theorem Local.weaken (h : Local A A' M δ) (hg : 0 ≤ δ) (hm : M ≤ S) : Local A A' S δ :=
  ⟨h.live.weaken hm,h.ref.weaken hm,h.change.weaken (mul_le_mul_of_nonneg_right hm hg)⟩

theorem Near.add (h : Near A A' M δ) (k : Near B B' S δ) : Near (A+B) (A'+B') (M+S) δ := by
  refine ⟨(norm_add_le _ _).trans (add_le_add h.live k.live),
    (norm_add_le _ _).trans (add_le_add h.ref k.ref),?_⟩
  rw [add_mul,add_sub_add_comm]
  exact (norm_add_le _ _).trans (add_le_add h.change k.change)

theorem Local.add (h : Local A A' M δ) (k : Local B B' S δ) : Local (A+B) (A'+B') (M+S) δ := by
  refine ⟨h.live.add k.live,h.ref.add k.ref,?_⟩
  rw [add_mul,add_sub_add_comm]
  exact h.change.add k.change

theorem Near.mul (h : Near A A' M δ) (k : Near B B' S δ) :
    Near (A*B) (A'*B') (2*M*S) δ := by
  have ht : M*S ≤ 2*M*S := by nlinarith [mul_nonneg h.nn k.nn]
  refine ⟨(norm_mul_le _ _).trans ((mul_le_mul h.live k.live (norm_nonneg _) h.nn).trans ht),
    (norm_mul_le _ _).trans ((mul_le_mul h.ref k.ref (norm_nonneg _) h.nn).trans ht),?_⟩
  rw [show A*B-A'*B'=(A-A')*B+A'*(B-B') by noncomm_ring]
  refine (norm_add_le _ _).trans ((add_le_add ((norm_mul_le _ _).trans
    (mul_le_mul h.change k.live (norm_nonneg _) ((norm_nonneg _).trans h.change)))
    ((norm_mul_le _ _).trans (mul_le_mul h.ref k.change (norm_nonneg _) h.nn))).trans_eq ?_)
  ring

theorem Local.right (h : Local A A' M δ) (k : Near B B' S δ) :
    Local (A*B) (A'*B') (2*M*S) δ := by
  have ht : M*S ≤ 2*M*S := by nlinarith [mul_nonneg h.live.1 k.nn]
  refine ⟨(h.live.right k.live).weaken ht,(h.ref.right k.ref).weaken ht,?_⟩
  rw [show A*B-A'*B'=(A-A')*B+A'*(B-B') by noncomm_ring]
  exact ((h.change.right k.live).add (h.ref.right k.change)).weaken (by apply le_of_eq;ring)

theorem Local.left (h : Local B B' S δ) (k : Near A A' M δ) :
    Local (A*B) (A'*B') (2*M*S) δ := by
  have ht : M*S ≤ 2*M*S := by nlinarith [mul_nonneg k.nn h.live.1]
  refine ⟨(h.live.left k.live).weaken ht,(h.ref.left k.ref).weaken ht,?_⟩
  rw [show A*B-A'*B'=(A-A')*B+A'*(B-B') by noncomm_ring]
  exact ((h.live.left k.change).add (h.change.left k.ref)).weaken (by apply le_of_eq;ring)

#print axioms Near
#print axioms Local
#print axioms Near.nn
#print axioms Near.weaken
#print axioms Local.weaken
#print axioms Near.add
#print axioms Local.add
#print axioms Near.mul
#print axioms Local.right
#print axioms Local.left
end SixBirdsBH.Replica.Gravitational.CenteredEdit
