import SixBirdsBH.Closure.Smoothness.NormalProgrammeMirror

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

abbrev Device (C K : Type) := Option (C × K)

def place (d : Device C K) (i : I) : I ⊕ I × C × K :=
  d.elim (.inl i) (fun b => .inr (i,b))

omit [Fintype C] [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq C] [DecidableEq K] in
theorem bij : Function.Bijective (fun p : Device C K × I => place p.1 p.2) := by
  constructor
  · rintro ⟨_|⟨a,b⟩,i⟩ ⟨_|⟨c,d⟩,j⟩
    all_goals simp [place,and_comm]
  · rintro (i|⟨i,c,k⟩)
    · exact ⟨(none,i),rfl⟩
    · exact ⟨(some (c,k),i),rfl⟩

def row (M : Instrument I I C K) (d e : Device C K) : CMatrix I I :=
  (mirror (stack M)).submatrix (place e) (place d)

theorem clean (M : Instrument I I C K) (c : C) (k : K) :
    row M none (some (c,k)) = M.op c k ∧ row M none none = 0 := ⟨rfl,rfl⟩

theorem every (M : Instrument I I C K) (d : Device C K) :
    ∑ e, (row M d e)ᴴ * row M d e = 1 := by
  have he := involution (stack M) (complete M)
  let U := mirror (stack M)
  have hu : Uᴴ * U = 1 := by rw [show Uᴴ = U from he.1]; exact he.2
  let e := Equiv.ofBijective _ (bij (C:=C) (K:=K) (I:=I))
  ext i j
  have hh := congrFun (congrFun hu (place d i)) (place d j)
  rw [Matrix.mul_apply, ← Equiv.sum_comp e, Fintype.sum_prod_type] at hh
  have hinj : Function.Injective (place d : I → I ⊕ I × C × K) := by
    intro x y heq
    exact congrArg Prod.snd ((bij (C:=C) (K:=K) (I:=I)).1
      (show place (d,x).1 (d,x).2 = place (d,y).1 (d,y).2 from heq))
  simp only [Matrix.sum_apply,Matrix.mul_apply,row,Matrix.conjTranspose_apply,
    Matrix.submatrix_apply,Matrix.one_apply]
  simpa only [e,Equiv.ofBijective_apply,U,Matrix.conjTranspose_apply,Matrix.one_apply,
    hinj.eq_iff] using hh

end Console

#print axioms Console.bij
#print axioms Console.clean
#print axioms Console.every
end SixBirdsBH.Closure.Smoothness.NormalProgramme
