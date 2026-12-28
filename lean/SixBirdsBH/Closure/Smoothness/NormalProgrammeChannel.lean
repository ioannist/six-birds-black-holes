import SixBirdsBH.Closure.Smoothness.NormalProgrammeSight
import Mathlib.Analysis.InnerProductSpace.GramMatrix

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

open scoped ComplexOrder MatrixOrder
namespace Restricted
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable (v : C → O × I → H)

/-- The actual vectors indexed by output and input, with
unobserved field and waste in H. Keep their interference. -/
def branch (X : CMatrix I I) : CQ C O :=
  fun c u w => ∑ i, ∑ j, X i j * ⟪v c (w,j),v c (u,i)⟫_ℂ

theorem finite (hv : ∀ i j, (∑ c, ∑ o, ⟪v c (o,i),v c (o,j)⟫_ℂ) =
    (1 : CMatrix I I) i j) :
    ∃ M : Instrument I O C (O × I), ∀ X, deliver M X = branch v X := by
  letI : CStarAlgebra (CMatrix (O × I) (O × I)) := {}
  choose L hL using fun c => CStarAlgebra.nonneg_iff_eq_star_mul_self.mp
    (Matrix.nonneg_iff_posSemidef.mpr (Matrix.posSemidef_gram ℂ (v c)))
  let A (c : C) (k : O × I) : CMatrix O I := fun o i => L c k (o,i)
  have he (c : C) (o w : O) (i j : I) :
      ⟪v c (o,i), v c (w,j)⟫_ℂ =
        ∑ k, star (A c k o i) * A c k w j := by
    change Matrix.gram ℂ (v c) (o,i) (w,j) = _
    rw [hL, Matrix.mul_apply]
    rfl
  have ha : ∑ c, ∑ k, (A c k)ᴴ * A c k = 1 := by
    ext i j
    rw [← hv]
    simp only [Matrix.sum_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,he]
    exact Finset.sum_congr rfl fun c _ => Finset.sum_comm
  refine ⟨⟨A,ha⟩,?_⟩
  intro X
  funext c
  ext u w
  simp only [deliver,Instrument.branch,krausMap,Matrix.sum_apply,Matrix.mul_apply,
    Matrix.conjTranspose_apply,Finset.sum_mul,branch,he,Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  ring

theorem warm (hv : ∀ i j, (∑ c, ∑ o, ⟪v c (o,i),v c (o,j)⟫_ℂ) =
    (1 : CMatrix I I) i j) (p : Accuracy) (X Y : Density I) :
    Route p 1 (branch v (CompleteSuffix.mix (CalibratedPulses.flip p.b) X Y))
      (branch v X.matrix) := by
  obtain ⟨M,he⟩ := finite v hv
  rw [← he,← he]
  exact Route.issue (Word.thermal X Y M)

theorem gate (w : C → O × (R × I) → H)
    (hw : ∀ i j, (∑ c, ∑ o, ⟪w c (o,i),w c (o,j)⟫_ℂ) =
    (1 : CMatrix (R × I) (R × I)) i j)
    (p : Accuracy) (ρ : Density (R × I))
    {U V : CMatrix I I} (h : Issued p U V) :
    Route p 1 (branch w (act ρ U)) (branch w (act ρ V)) := by
  obtain ⟨M,he⟩ := finite w hw
  rw [← he,← he]
  exact Route.issue (Word.pulse ρ M h)
end Restricted

#print axioms Restricted.finite
#print axioms Restricted.warm
#print axioms Restricted.gate
end SixBirdsBH.Closure.Smoothness.NormalProgramme
