import SixBirdsBH.Closure.Smoothness.GuardedNormal

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.ProtectedReader
open scoped Matrix Kronecker Matrix.Norms.L2Operator InnerProductSpace
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Replica.Scrambling
open SixBirdsBH.Access SixBirdsBH.Recovery SixBirdsBH.Instruments
open CompleteSuffix CalibratedCommands JointWordErrors NormalRecordPrices ReadoutReplacements
  CalibratedPulses CompletedFlaggedBell GroupedBellRecords WholeRadiationChart
open SixBirdsBH.Closure.Approximate.SelectedEarlyEstimate
open Filter
open scoped Topology
set_option synthInstance.maxSize 2000
set_option maxHeartbeats 1650000
variable {F R J : Type} [Fintype F] [DecidableEq F] [Fintype R] [DecidableEq R]
    [Fintype J] [DecidableEq J] {n m : ℕ} {u d δ : ℝ}
variable {C I O K : Type} [Fintype C] [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    [Fintype K] {N : ℕ}

open FilteredPortSource AppendedHandler

namespace Mail
variable [DecidableEq K]

/-- At the simultaneous cut the diary and formation are still held.
R includes Ref and the original formation reference. -/
def face (R K : Type) :
    Port (R × K) ≃ (R × Basis Bool) × K × Flags where
  toFun x := ((x.1.1,fun b => if b then x.2.2.2 else x.2.1.2),x.1.2,x.2.1.1,x.2.2.1)
  invFun x := ((x.1.1,x.2.1),(x.2.2.1,x.1.2 false),(x.2.2.2,x.1.2 true))
  left_inv _ := rfl
  right_inv x := by
    rcases x with ⟨⟨r,z⟩,k,s⟩
    have hz : (fun b : Bool => if b then z true else z false) = z := by
      funext b; cases b <;> rfl
    exact congrArg (fun w => ((r,w),k,s)) hz

def received (X : Density (Port (R × K))) : CQ Delivered (R × Basis Bool) :=
  fun i => partialTraceRight (relocate (face R K)
    (appendIdeal (blocks (GroupedBellRecords.test (R × K)) X) i))

theorem receipt_total (X : Density (Port (R × K))) :
    (∑ i, (received X i).trace.re) = 1 := by
  simp only [received,matrix_trace]
  exact (normalized_append _).trans (GroupedBellRecords.normalized _ _)

theorem receipt_accepted (X : Density (Port (R × K))) (b : Bool) :
    mass (yes b) (received X) =
    mass completedRecords (blocks (GroupedBellRecords.test (R × K)) X) := by
  have hh : mass (yes b) (received X) =
      mass (yes b) (appendIdeal (blocks (GroupedBellRecords.test (R × K)) X)) := by
    simp only [mass,received,matrix_trace]
  exact hh.trans (ideal_result _ _)

/-- The receiver and the outward field are part of the same output
with no nominal recovery on the radiation branch of the experiment. -/
def OnBoth (X : Density (Port (R × K))) (m N : ℕ) (u d δ Dtot : ℝ)
    (Q : CQ Delivered (R × Basis Bool) → ℝ) (hu : 0 < u) (hs : u ≤ 1) :=
  ∀ ε : ℝ, 0 < ε → ∃ (n k : ℕ)
    (ρ : Density (Delivered × (R × ProtectedReader.Ports Bool n) × Far m k)),
    energy ρ ≤ m*δ ∧
    Executed.Working (dial N hu hs) N (d+ε) (native ρ) (printed n (received X)) ∧
    Dtot ≤ halfDistance (record ρ) (padded m k (printed n (received X)))+ε ∧
    ∀ T, (∀ i, Effect (T i)) → |Q T - prob (native ρ) (printed n T)| ≤ ε

theorem simultaneous {Dtot : ℝ} {Q : CQ Delivered (R × Basis Bool) → ℝ}
    {X : Density (Port (R × K))} {hu : 0 < u} {hs : u ≤ 1}
    (hspec : (m:ℝ)*δ ≤ (1/1025:ℝ)^2) (h : OnBoth X m N u d δ Dtot Q hu hs) :
    cost m δ < 1/1024 ∧ Dtot ≤ d+u+cost m δ ∧
    ∀ T, (∀ i, Effect (T i)) → |Q T - prob (received X) T| ≤ d+u := by
  have he (ε : ℝ) (hε : 0 < ε) : cost m δ < 1/1024 ∧
      Dtot ≤ d+u+cost m δ+ε ∧
      ∀ T, (∀ i, Effect (T i)) → |Q T - prob (received X) T| ≤ d+u+ε := by
    obtain ⟨n,k,ρ,hE,hw,hD,hQ⟩ := h (ε/2) (by linarith)
    have hp := record_bound (Executed.compiled hw)
    obtain ⟨hv,hr⟩ := enlarge ρ (printed n (received X)) hE hspec hp
    refine ⟨hv,by linarith,?_⟩
    intro T ht
    have hm := score (received X) (native ρ) T ht
      ((marginal_total ρ).trans (receipt_total X).symm) hp
    exact (abs_sub_le _ (prob (native ρ) (printed n T)) _).trans
      ((add_le_add (hQ T ht) hm).trans_eq (by ring))
  exact ⟨(he 1 one_pos).1,le_of_forall_pos_le_add (fun ε hp => (he ε hp).2.1),
    fun T ht => le_of_forall_pos_le_add (fun ε hp => (he ε hp).2.2 T ht)⟩

end Mail

#print axioms Mail.receipt_total
#print axioms Mail.receipt_accepted
#print axioms Mail.simultaneous
end SixBirdsBH.Closure.Smoothness.ProtectedReader
