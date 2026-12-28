import SixBirdsBH.Closure.Smoothness.NormalProgrammeScript

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.NormalProgramme
open scoped Matrix Kronecker Matrix.Norms.L2Operator InnerProductSpace
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Replica.Scrambling
open SixBirdsBH.Access SixBirdsBH.Recovery
open Filter
open scoped Topology
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1520000
variable {F R J : Type} [Fintype F] [DecidableEq F] [Fintype R] [DecidableEq R]
    [Fintype J] [DecidableEq J] {n m : ℕ} {d η τ t r : ℝ}
open SixBirdsBH.Instruments
open CompleteSuffix CalibratedCommands JointWordErrors NormalRecordPrices ReadoutReplacements
  CalibratedPulses CompletedFlaggedBell GroupedBellRecords FilteredPortSource MatchedPortReadouts
  InstalledReadouts
open SixBirdsBH.Closure.Approximate.SelectedEarlyEstimate
variable {C I O K : Type} [Fintype C] [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    [Fintype K] {N : ℕ}

namespace Console
open PhysicalProcessor SpectralContact CompleteSuffix
variable [DecidableEq C] [DecidableEq K]

def mirror (V : CMatrix J I) : CMatrix (I ⊕ J) (I ⊕ J) :=
  Matrix.fromBlocks 0 Vᴴ V (1 - V * Vᴴ)

theorem involution (V : CMatrix J I) (hv : Vᴴ * V = 1) :
    (mirror V).IsHermitian ∧ mirror V * mirror V = 1 := by
  constructor
  · simp [Matrix.IsHermitian,mirror,Matrix.fromBlocks_conjTranspose]
  · have hh : Vᴴ * (V * Vᴴ) = Vᴴ := by rw [← Matrix.mul_assoc,hv,Matrix.one_mul]
    have hb : (V*Vᴴ)*(V*Vᴴ) = V*Vᴴ := by rw [Matrix.mul_assoc,hh]
    have hc : (V*Vᴴ)*V = V := by rw [Matrix.mul_assoc,hv,Matrix.mul_one]
    rw [mirror,Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_one,
      Matrix.zero_mul,Matrix.mul_zero,hh,hc,hv,hb,zero_add,add_zero,sub_self,sub_zero,
      add_sub_cancel,Matrix.fromBlocks_one]

theorem complete (M : Instrument I I C K) :
    (stack M)ᴴ * stack M = 1 := by
  have hh := pull_matrix M (fun _ => 1)
  have ho : Matrix.blockDiagonal (fun _ : C × K => (1 : CMatrix I I)) = 1 :=
    Matrix.blockDiagonal_one
  simpa [pull,M.complete,ho] using hh.symm

def generator (M : Instrument I I C K) : CMatrix (I ⊕ I × C × K) (I ⊕ I × C × K) :=
  1 - mirror (stack M)

/-- One isolated current on the local processor, never a new gate
that the observer can call in place of its declared instrument. -/
theorem local_action (M : Instrument I I C K) (p : Accuracy) :
    (generator M).IsHermitian ∧ run (generator M) 0 (-Real.pi/2) = mirror (stack M) ∧
    Issued p (mirror (stack M)) (mirror (stack M)) := by
  obtain ⟨h,h'⟩ := involution (stack M) (complete M)
  have ha : (generator M).IsHermitian := Matrix.isHermitian_one.sub h
  have he : run (generator M) 0 (-Real.pi/2) = mirror (stack M) :=
    (nominal _).trans (involutive h')
  refine ⟨ha, he, ?_⟩
  have hh := Issued.spin (p:=p) _ ha (-Real.pi/2) (-Real.pi/2)
    (by rw [sub_self,abs_zero]; exact (open_area _ _ _ _).le)
  rwa [he] at hh

end Console

#print axioms Console.involution
#print axioms Console.complete
#print axioms Console.local_action
end SixBirdsBH.Closure.Smoothness.NormalProgramme
