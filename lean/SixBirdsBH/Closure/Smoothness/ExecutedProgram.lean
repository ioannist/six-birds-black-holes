import SixBirdsBH.Closure.Smoothness.ExecutedSuffix

/-! A typed physical program. The input index of each continuation is
calculated on the clean prefix. Its Kraus map acts on the entire live
space, including parts not reached by the clean prefix. The field step
uses the normal price before the remaining finite operations. -/
noncomputable section
open scoped Matrix Kronecker Matrix.Norms.L2Operator
namespace SixBirdsBH.Closure.Smoothness.Executed
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Instruments
open CompleteSuffix CalibratedCommands JointWordErrors NormalRecordPrices ReadoutReplacements
  CalibratedPulses CompletedFlaggedBell GroupedBellRecords WholeRadiationChart
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1700000

variable {I J R G C O K L : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype R] [DecidableEq R] [Fintype G] [DecidableEq G] [Fintype C]
    [Fintype O] [DecidableEq O] [Fintype K] [Fintype L]

def changed {U V : CMatrix I I} {p : Accuracy}
    (d : Issued p U V) (ρ : Density (R × I)) : Density (R × I) :=
  ρ.encode ((1 : CMatrix R R) ⊗ₖ V) (local_product_isometry _ _ (by simp [IsEncoding])
    (Matrix.mem_unitaryGroup_iff'.mp (CalibratedCommands.bound p d).ideal))

def labState {U V : CMatrix I I} {p : Accuracy}
    (d : Issued p U V) (ρ : Density (R × I)) : Density (R × I) :=
  ρ.encode ((1 : CMatrix R R) ⊗ₖ U) (local_product_isometry _ _ (by simp [IsEncoding])
    (Matrix.mem_unitaryGroup_iff'.mp (CalibratedCommands.bound p d).actual))

def normal (X Y : Density J) (e : ℝ) :=
  ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
    (f : InstalledReadouts.Field (A:=H →L[ℂ] H) e)
    (π : CMatrix J J → (H →L[ℂ] H)),
    (∀ T, ‖T‖ ≤ 1 → ‖π T‖ ≤ 1) ∧ (∀ T, f.ω 0 (π T) = (T*X.matrix).trace.re) ∧
    ∀ T, f.ω 5 (π T) = (T*Y.matrix).trace.re

theorem normal_after {X Y : Density J} {e : ℝ} (f : normal X Y e) (M : Instrument J O C K) :
    physical (deliver M X.matrix) (deliver M Y.matrix) e := by
  obtain ⟨H,hg,hi,w,π,hp,hs,ht⟩ := f
  letI := hg
  letI := hi
  refine ⟨H,hg,hi,w,fun T => π (pull M T),fun T h => hp _ (pull_bound M T h),?_,?_⟩
  · intro T
    rw [hs,action]
  · intro T
    rw [ht,action]

/-- Every terminal is a complete instrument, including the readings
after discarding the emitting body. The second frame at a local call
contains all rows reachable from the clean input under *either* action.
The remaining suffix has to accept the entire output space. -/
inductive Program (p : Accuracy) {C O : Type} [Fintype C] [Fintype O] [DecidableEq O] :
    {I : Type} → [Fintype I] → [DecidableEq I] → Density I →
    {K : Type} → [Fintype K] → Instrument I O C K → CQ C O → ℕ → ℝ → Prop
 | read {I K : Type} [Fintype I] [DecidableEq I] [Fintype K] (ρ : Density I)
     (M : Instrument I O C K) : Program p ρ M (deliver M ρ.matrix) 0 0
 | move {I J K L : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
     [Fintype K] [Fintype L] (ρ : Density I) (E : KrausFamily I J L)
     {M : Instrument J O C K} {Y n e}
     (q : Program p (E.apply ρ) M Y n e) :
     Program p ρ (prepend E M) Y n e
 | field {I J K L : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
     [Fintype K] [Fintype L] (ρ : Density I) (E : KrausFamily I J L)
     {σ : Density J} {r : ℝ} (f : normal (E.apply ρ) σ r)
     {M : Instrument J O C K} {Y n e}
     (q : Program p σ M Y n e) :
     Program p ρ (prepend E M) Y n (r+e)
 /-- Reprice an already executed drive at the lab reference reached at this cut.
 Its matrix remains inside the preceding step. No inverse is applied. -/
 | vary {I J R K : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
     [Fintype R] [DecidableEq R] [Fintype K]
     (ρ : Density (R × I)) (D : Frame (R × I) J) {U V : CMatrix I I} (d : Issued p U V)
     {M : Instrument J O C K} {Y n e}
     (q : Program p (D.push (changed d ρ)) M Y n e) :
     Program p (D.push (labState d ρ)) M Y (1+n) e
 | blank {I K : Type} [Fintype I] [DecidableEq I] [Fintype K] (ρ : Density I)
     {M : Instrument (I × Qubit) O C K} {Y n e}
     (q : Program p (ρ.tensor (basisState (0:Qubit))) M Y n e) :
     Program p ρ (prepend (prepare I p) M) Y (1+n) e
 | gate {I G J R K : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
     [Fintype J] [DecidableEq J] [Fintype R] [DecidableEq R] [Fintype K]
     (ρ : Density (R × I)) (A : Frame (R × I) G) (D : Frame (R × I) J) (E : Frame G J)
     {U V : CMatrix I I} (d : Issued p U V)
     (run : E.V * A.V = D.V * ((1 : CMatrix R R) ⊗ₖ U))
     {M : Instrument J O C K} {Y n e}
     (q : Program p (D.push (changed d ρ)) M Y n e) :
     Program p (A.push ρ) (via E M) Y (1+n) e

omit [DecidableEq O] in theorem on_reached {U : CMatrix I I} (ρ : Density (R × I))
    (A : Frame (R × I) G) (D : Frame (R × I) J) (E : Frame G J)
    (run : E.V * A.V = D.V * ((1 : CMatrix R R) ⊗ₖ U))
    (M : Instrument J O C K) :
    deliver (via E M) (A.push ρ).matrix = deliver (via D M) (act ρ U) := by
  rw [run_via,run_via]
  change deliver M (E.V * (A.V * ρ.matrix * A.Vᴴ) * E.Vᴴ) = _
  rw [← Matrix.mul_assoc E.V,← Matrix.mul_assoc E.V,run,Matrix.mul_assoc _ A.Vᴴ,
    ← Matrix.conjTranspose_mul,run,Matrix.conjTranspose_mul]
  simp only [act,Matrix.mul_assoc]

theorem compile {p : Accuracy} {ρ : Density I} {M : Instrument I O C K} {Y n e}
    (h : Program p ρ M Y n e) :
    Passage p n e (deliver M ρ.matrix) Y := by
  induction h with
  | read ρ M => exact .finite (.idle _)
  | move ρ E q ih => rw [run_prepend]; exact ih
  | field ρ E f q ih =>
    rw [run_prepend]
    have h := Passage.link (.field (normal_after f _)) ih
    simpa only [zero_add] using h
  | @vary I J R K _ _ _ _ _ _ _ ρ D U V d M Y n e q ih =>
    have h := Word.pulse ρ (via D M) d
    rw [run_via D _ (act ρ V),run_via D _ (act ρ U)] at h
    simpa only [zero_add] using Passage.link (.finite h) ih
  | blank ρ q ih =>
    rw [run_prepend,prepared]
    have h := Passage.link (.finite (Word.thermal (ρ.tensor (basisState (0:Qubit)))
      (ρ.tensor (basisState (1:Qubit))) _)) ih
    simpa only [zero_add] using h
  | @gate I G J R K _ _ _ _ _ _ _ _ _ ρ A D E U V d run M Y n e q ih =>
    rw [on_reached ρ A D E run]
    have h := Word.pulse ρ (via D M) d
    rw [run_via D _ (act ρ V)] at h
    simpa only [zero_add] using Passage.link (.finite h) ih

#print axioms changed
#print axioms normal_after
#print axioms on_reached
#print axioms compile

end SixBirdsBH.Closure.Smoothness.Executed
