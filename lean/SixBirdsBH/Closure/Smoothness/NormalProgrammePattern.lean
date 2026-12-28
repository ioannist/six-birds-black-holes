import SixBirdsBH.Closure.Smoothness.NormalProgrammeTransit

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
open CompleteSuffix
variable {D : J → Type} [∀ j, Fintype (D j)]

/-- Resolve only the initial independent classical mixture. There is
no physical observation, conditioning or rejection of faulty trials.
The all-ready summand is literally the nominal instrument M on the
*actual guarded source*. Other labels can have different hidden banks. -/
def sectors (μ : FiniteLaw J) (o : J) (M : Instrument I O C K)
    (B : ∀ j, Instrument I O C (D j)) (X : Density I) : CQ C O :=
  fun c => ∑ j, (μ.mass j:ℂ) •
    (if j = o then deliver M X.matrix c else deliver (B j) X.matrix c)

theorem driven (μ : FiniteLaw J) (o : J) (M : Instrument I O C K)
    (B : ∀ j, Instrument I O C (D j)) (X : Density I) :
    halfDistance (sectors μ o M B X) (deliver M X.matrix) ≤ 1 - μ.mass o := by
  apply dual
  intro T ht
  let v := prob (deliver M X.matrix) T
  let z (j : J) := prob (deliver (B j) X.matrix) T
  let L (j : J) := if j = o then v else z j
  have he : prob (sectors μ o M B X) T = ∑ j, μ.mass j * L j := by
    simp only [prob,sectors,Matrix.mul_sum,Matrix.trace_sum,Complex.re_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j = o <;>
      simp [L,hj,v,z,prob,Matrix.trace_smul,Complex.mul_re,Finset.mul_sum]
  have hv : |v| ≤ 1 := by
    unfold v
    rw [action]
    exact expectation X _ (pull_bound M T ht)
  have hz (j : J) : |z j| ≤ 1 := by
    unfold z
    rw [action]
    exact expectation X _ (pull_bound (B j) T ht)
  rw [he]
  change ∑ j, μ.mass j * L j - v ≤ _
  have hx : ∑ j, μ.mass j * (L j-v) ≤
      ∑ j, (2*μ.mass j - if j = o then 2*μ.mass j else 0) := by
    apply Finset.sum_le_sum
    intro j _
    by_cases hj : j = o
    · simp [L,hj]
    · have h : z j-v ≤ 2 := by linarith [(abs_le.mp (hz j)).2,(abs_le.mp hv).1]
      simpa only [L,if_neg hj,sub_zero,mul_comm] using mul_le_mul_of_nonneg_left h (μ.nonneg j)
  simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,← Finset.mul_sum,
    μ.total,one_mul,mul_one,Finset.sum_ite_eq',Finset.mem_univ,if_true] at hx
  linarith

end Console

#print axioms Console.driven
end SixBirdsBH.Closure.Smoothness.NormalProgramme
