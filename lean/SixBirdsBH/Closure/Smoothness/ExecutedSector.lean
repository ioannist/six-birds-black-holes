import SixBirdsBH.Closure.Smoothness.ExecutedProgram

/-! A concrete extension on a reached sector. On the full live
compressed space the complement is still present in the input of every
subsequent gate. The sector argument concerns the ideal prefix only. -/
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

def pad (A : Frame I G) (U : CMatrix I I) :=
  A.V * U * A.Vᴴ + (1 - A.V * A.Vᴴ)

theorem restrict_pad (A : Frame I G) (U : CMatrix I I) :
    pad A U * A.V = A.V * U := by
  have ha : A.Vᴴ * A.V = 1 := A.iso
  rw [pad,Matrix.add_mul,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc,Matrix.mul_assoc A.V A.Vᴴ,
    ha,Matrix.mul_one,Matrix.mul_one,sub_self,add_zero]

theorem complete_pad (A : Frame I G) {U : CMatrix I I} (hu : U ∈ Matrix.unitaryGroup I ℂ) :
    IsEncoding (pad A U) := by
  have ht : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hu
  have he : (pad A U)ᴴ = pad A Uᴴ := by
    simp [pad,Matrix.mul_assoc]
  have h := restrict_pad A Uᴴ
  change (pad A U)ᴴ * pad A U = 1
  rw [he]
  conv_lhs => rhs; rw [pad]
  rw [Matrix.mul_add,← Matrix.mul_assoc,← Matrix.mul_assoc,h,Matrix.mul_assoc A.V Uᴴ U,ht,
    Matrix.mul_one,Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc _ A.V,h,pad]
  abel

variable {p : Accuracy} {U V : CMatrix I I}

def execute (A : Frame (R × I) G) (d : Issued p U V) : Frame G G :=
  ⟨pad A ((1 : CMatrix R R) ⊗ₖ U),complete_pad A
    ((CalibratedCommands.bound p d).ref R).actual⟩

theorem deployed (ρ : Density (R × I)) (A : Frame (R × I) G) (d : Issued p U V)
    {M : Instrument G O C K} {Y n e}
    (q : Program p (A.push (changed d ρ)) M Y n e) :
    Program p (A.push ρ) (via (execute A d) M) Y (1+n) e :=
  .gate ρ A A _ d (restrict_pad _ _) q

/-- An oscillator or held-mode action is compared to the reference
at its *actual* control settings. Only the field step is a normal price.
The finite calibration and the shared output are then constructed. -/
theorem contact (ρ : Density (R × I)) (A : Frame (R × I) J) (d : Issued p U V)
    (σ : Density G) (E : KrausFamily G J L) {r : ℝ}
    (f : normal (E.apply σ) (A.push (labState d ρ)) r)
    {M : Instrument J O C K} {Y n e}
    (q : Program p (A.push (changed d ρ)) M Y n e) :
    Program p σ (prepend E M) Y (1+n) (r+e) :=
  .field σ E f (.vary ρ A d q)

/-- Approximating a normal input by a finite reference can change
every intermediate space and the hidden labels. Its visible output
is always compared on the specified reading and original references. -/
def Runs (p : Accuracy) (X Y : CQ C O) (n : ℕ) (e : ℝ) : Prop :=
  ∃ (G : Type) (_ : Fintype G) (_ : DecidableEq G) (K : Type) (_ : Fintype K)
    (σ : Density G) (M : Instrument G O C K), X = deliver M σ.matrix ∧ Program p σ M Y n e

theorem passage {n e} {X Y : CQ C O} (h : Runs p X Y n e) : Passage p n e X Y := by
  obtain ⟨G,fg,dg,K,fk,σ,M,rfl,q⟩ := h
  letI := fg
  letI := dg
  letI := fk
  exact compile q

theorem total (σ : Density G) (M : Instrument G O C K) :
    ∑ c, ((deliver M σ.matrix c).trace).re = 1 := by
  classical
  exact M.probability_sum σ

theorem mass_one {n e} {X Y : CQ C O} (h : Runs p X Y n e) :
    ∑ c, ((X c).trace).re = 1 := by
  obtain ⟨G,fg,dg,K,fk,σ,M,rfl,_⟩ := h
  letI := fg
  letI := dg
  letI := fk
  exact total σ M

#print axioms restrict_pad
#print axioms complete_pad
#print axioms deployed
#print axioms contact
#print axioms passage
#print axioms mass_one
end SixBirdsBH.Closure.Smoothness.Executed
