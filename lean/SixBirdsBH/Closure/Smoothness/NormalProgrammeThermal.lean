import SixBirdsBH.Closure.Smoothness.NormalProgrammeReady
import SixBirdsBH.Closure.Smoothness.NormalProgrammeContexts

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
variable {D : Type} [Fintype D] [Nonempty D]
variable {E : F → Type} [∀ j, Fintype (E j)] [∀ j, Nonempty (E j)]

def loaded (μ : FiniteLaw J) (X : J → Density I) :=
  ∑ j, (μ.mass j:ℂ) • (X j).matrix

/-- Arbitrary response on every faulty pattern. The output includes
the complete visible history, the final data and any reference. -/
theorem wrong (μ : FiniteLaw J) (X : J → Density I)
    (M : Instrument I O C K) (j : J) :
    halfDistance (deliver M (loaded μ X)) (deliver M (X j).matrix) ≤ 1 - μ.mass j := by
  apply dual
  intro T ht
  let v (k : J) := ((pull M T * (X k).matrix).trace).re
  have ha (k : J) : |v k| ≤ 1 := expectation (X k) _ (pull_bound M T ht)
  have he : prob (deliver M (loaded μ X)) T = ∑ k, μ.mass k * v k := by
    rw [action,loaded,Matrix.mul_sum,Matrix.trace_sum,Complex.re_sum]
    simp [v,Matrix.trace_smul,Complex.mul_re]
  rw [he,action]
  change ∑ k, μ.mass k * v k - v j ≤ _
  have hx : ∑ k, μ.mass k * (v k - v j) ≤
      ∑ k, (2*μ.mass k - if k = j then 2*μ.mass k else 0) := by
    apply Finset.sum_le_sum
    intro k _
    split
    · subst k; simp
    · have h : v k - v j ≤ 2 := by linarith [(abs_le.mp (ha k)).2,(abs_le.mp (ha j)).1]
      simpa only [sub_zero,mul_comm] using mul_le_mul_of_nonneg_left h (μ.nonneg k)
  simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,← Finset.mul_sum,
    μ.total,one_mul,mul_one,Finset.sum_ite_eq',Finset.mem_univ,if_true] at hx
  linarith

open NormalProgrammeWord

theorem steady (slots pad : ℕ) (X : Cells E → Density I)
    (M : Instrument I O C K) (hn : Fintype.card F ≤ NormalProgrammeWord.cap pad slots) :
    halfDistance (deliver M (loaded (supply E (tune (NormalProgrammeWord.cap pad slots))) X))
      (deliver M (X (fun _ => none)).matrix) ≤ allowance := by
  classical
  let p := tune (NormalProgrammeWord.cap pad slots)
  have hc := (cover pad slots).2.2.2.2.2.2
  exact (wrong _ X M _).trans ((defects (E:=E) p).trans
    ((mul_le_mul_of_nonneg_right (by exact_mod_cast hn :
      (Fintype.card F : ℝ) ≤ NormalProgrammeWord.cap pad slots)
      (by linarith [p.pos] : 0 ≤ 6*p.b)).trans hc))

end Console

#print axioms Console.wrong
#print axioms Console.steady
end SixBirdsBH.Closure.Smoothness.NormalProgramme
