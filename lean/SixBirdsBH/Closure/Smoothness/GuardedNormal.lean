import SixBirdsBH.Closure.Smoothness.GuardedMark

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

open NormalProgramme NormalProgramme.Console
open SixBirdsBH.Closure SixBirdsBH.Decoding TemporalProgram TemporalSource
open SixBirdsBH.Architecture.SelectiveTomography
attribute [local instance] Classical.propDecidable
variable {f : ℕ} {L : Fin (f+5+1) → Type}
    [∀ t, Fintype (L t)] {cap : ℕ} {lim : Limits}

attribute [local instance] readSet readEq spentSet spentEq
variable (g : ∀ t, L t → inside f) (c : Contexts.Context (schedule f) cap (menu L) lim)
  {E : Fin (need c) → Type} [∀ i, Fintype (E i)] [∀ i, Nonempty (E i)]
  {D : Cells E → Type} [∀ j, Fintype (D j)]
  (B : ∀ j, Instrument (Inlet f R) (Inlet f R) (Records g c) (D j)) (X : Density (Inlet f R))


abbrev Visible := CQ (Records g c) (Kept f (endAt c) R)
def benchmark := exposed g c X (endAt c)

/-- Trace-class exhaustion on the actual mark. X is held fixed,
including the full old-port state and the original joint DF input.
The only variable cutoffs are those of the normal representations.
Q is the functional for arbitrary tests on the occupied columns. -/
def Exhausts (m N : ℕ) (u d δ Dtot : ℝ) (Q : Visible (R:=R) g c → ℝ)
    (hu : 0 < u) (hs : u ≤ 1) :=
  ∀ ε : ℝ, 0 < ε → ∃ (n k : ℕ)
    (ρ : Density (Records g c × Image f (endAt c) R n × Far m k)),
    energy ρ ≤ m*δ ∧
    Executed.Working (dial N hu hs) N (d+ε) (native ρ)
      (screen (endAt c) n (loaded g c B X (dial N hu hs))) ∧
    Dtot ≤ halfDistance (record ρ) (padded m k (original g c X (endAt c) n))+ε ∧
    ∀ T, (∀ i, Effect (T i)) → |Q T - prob (native ρ) (printed n T)| ≤ ε

theorem full {Dtot : ℝ} {Q : Visible (R:=R) g c → ℝ} {hu : 0 < u} {hs : u ≤ 1}
    (hN : pulseCount cap f lim ≤ N) (hspec : (m:ℝ)*δ ≤ (1/1025:ℝ)^2)
    (h : Exhausts g c B X m N u d δ Dtot Q hu hs) :
    cost m δ < 1/1024 ∧ Dtot ≤ d+2*u+cost m δ ∧
    ∀ T, (∀ i, Effect (T i)) → |Q T - prob (benchmark g c X) T| ≤ d+2*u := by
  have he (ε : ℝ) (hε : 0 < ε) : cost m δ < 1/1024 ∧
      Dtot ≤ d+2*u+cost m δ+ε ∧
      ∀ T, (∀ i, Effect (T i)) → |Q T - prob (benchmark g c X) T| ≤ d+2*u+ε := by
    obtain ⟨n,k,ρ,hE,hw,hD,hQ⟩ := h (ε/2) (by linarith)
    obtain ⟨hh,hp,ht⟩ := stop g c B X hu hs hN ρ hE hspec hw
    refine ⟨hh,by linarith,?_⟩
    intro T hT
    exact (abs_sub_le _ (prob (native ρ) (printed n T)) _).trans
      ((add_le_add (hQ T hT) (ht T hT)).trans_eq (by ring))
  exact ⟨(he 1 one_pos).1,le_of_forall_pos_le_add (fun ε hp => (he ε hp).2.1),
    fun T ht => le_of_forall_pos_le_add (fun ε hp => (he ε hp).2.2 T ht)⟩

#print axioms benchmark
#print axioms full
end SixBirdsBH.Closure.Smoothness.ProtectedReader
