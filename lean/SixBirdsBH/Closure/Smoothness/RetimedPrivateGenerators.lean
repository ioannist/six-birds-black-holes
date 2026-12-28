import SixBirdsBH.Closure.Smoothness.RetimedDatedCharge
import SixBirdsBH.Closure.Smoothness.NormalProgrammeMirror
import SixBirdsBH.Closure.Smoothness.GuardedDigits

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.NarrowStation
set_option maxHeartbeats 1050000
open scoped Matrix Kronecker Topology
open Filter
namespace Source
variable {A : Type*} [Ring A] [Algebra ℂ A]
variable {P F G Z : A}

open SixBirdsQGGR SixBirdsBH.Evaporation WholeRadiationChart
open TaggedRadiationContact OccupiedContact
open scoped Matrix.Norms.Operator
set_option synthInstance.maxSize 1500
variable {R I J : Type} [Fintype R] [DecidableEq R] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J]
variable {D S : Type}
namespace Live

open NormalProgramme Powered
open SixBirdsBH.Access SixBirdsBH.Recovery SixBirdsBH.Instruments
open CompleteSuffix CalibratedCommands JointWordErrors NormalRecordPrices ReadoutReplacements
  CalibratedPulses CompletedFlaggedBell GroupedBellRecords FilteredPortSource MatchedPortReadouts
  InstalledReadouts
open SpectralContact HeldDiary
open scoped Matrix.Norms.L2Operator

open NormalProgramme.Console PhysicalProcessor ProtectedReader.Mail

variable {C K : Type} [Fintype C] [Fintype K] [DecidableEq C] [DecidableEq K]

/-- Every local row uses the same constructor for the propagator,
drive and fuel. Use the actual signed proper phase in run. -/
def driveAt {H : Square J} (h : H.IsHermitian) (g : C(unitInterval,ℝ))
    (t : unitInterval → ℝ) : Stroke :=
  ⟨J,inferInstance,inferInstance,H,h,g,t⟩

theorem on_programme (M : Instrument J J C K) :
    (Console.generator M).IsHermitian :=
  Matrix.isHermitian_one.sub (involution (stack M) (complete M)).1

theorem on_pointer (b : J → Qubit) :
    (1-ProtectedReader.Mail.tap b).IsHermitian :=
  Matrix.isHermitian_one.sub (latch b).1

theorem on_orbit (i j : J) :
    ((1 : Square J)-basisEncoding (Equiv.swap i j)).IsHermitian := by
  apply Matrix.isHermitian_one.sub
  ext x y
  have he : y = Equiv.swap i j x ↔ x = Equiv.swap i j y := by
    constructor <;> rintro rfl <;> simp
  simp [basisEncoding,Matrix.conjTranspose_apply,he,eq_comm]

theorem on_control (ζ : ℝ) :
    (1 - PhysicalProcessor.H).IsHermitian ∧ (-PhysicalProcessor.P).IsHermitian ∧
    PhysicalProcessor.overlap.IsHermitian ∧
    (((ζ⁻¹:ℝ):ℂ) • (PhysicalProcessor.P ⊗ₖ PhysicalProcessor.P)).IsHermitian ∧
    OccupiedNativeInlet.A₄.IsHermitian := by
  obtain ⟨hh,hx,hp,ho⟩ := PhysicalProcessor.hermitians
  refine ⟨Matrix.isHermitian_one.sub hh,hp.neg,ho,?_,OccupiedContact.hermitian _ _⟩
  simp [Matrix.IsHermitian,Matrix.conjTranspose_kronecker,hp.eq]

theorem active_block (V : CMatrix R J) (A : Square J) (h : A.IsHermitian) :
    (V*A*Vᴴ).IsHermitian := by
  simp [Matrix.IsHermitian,h.eq,Matrix.mul_assoc]

/-- The selected and idle sectors can be kept coherently, with
zero on the unused programme sectors. No sector probabilities
or conditional normalization occur. -/
theorem on_blocks (A : K → Square J) (h : ∀ i, (A i).IsHermitian) :
    (Matrix.blockDiagonal A).IsHermitian := by
  ext ⟨i,p⟩ ⟨j,q⟩
  have hi := congrArg (fun m => m i j) (h p).eq
  by_cases he : p=q
  · subst q
    simpa [Matrix.conjTranspose_apply,Matrix.blockDiagonal_apply] using hi
  · simp [Matrix.conjTranspose_apply,Matrix.blockDiagonal_apply,he,Ne.symm he]
end Live
end Source

#print axioms Source.Live.driveAt
#print axioms Source.Live.on_programme
#print axioms Source.Live.on_pointer
#print axioms Source.Live.on_orbit
#print axioms Source.Live.on_control
#print axioms Source.Live.active_block
#print axioms Source.Live.on_blocks
end SixBirdsBH.Closure.Smoothness.NarrowStation
