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

/-- The projectors may depend on every eligible outcome. Extend by
identity on all other factors before using this estimate. -/
theorem scored {Dtot e : ℝ} {Q : Visible (R:=R) g c → ℝ} {hu : 0 < u} {hs : u ≤ 1}
    (hN : pulseCount cap f lim ≤ N) (hspec : (m:ℝ)*δ ≤ (1/1025:ℝ)^2)
    (h : Exhausts g c B X m N u d δ Dtot Q hu hs)
    (hc : d+2*u+cost m δ ≤ e) (hδ : 0 ≤ δ)
    (T : Visible (R:=R) g c) (ht : ∀ i, Effect (T i)) :
    Dtot ≤ e ∧
    (prob (benchmark g c X) T = 1 → 1-e ≤ Q T ∧ (e < 1/2 → 1/2 < Q T)) ∧
    (prob (benchmark g c X) T = 1/2 → Q T ≤ 1/2+e) := by
  obtain ⟨_,hd,hp⟩ := full g c B X hN hspec h
  have he : 0 ≤ cost m δ := by unfold cost; positivity
  have ha := abs_le.mp (hp T ht)
  refine ⟨hd.trans hc,fun h => ⟨by linarith,fun _ => by linarith⟩,fun _ => by linarith⟩

theorem separated {b i e : ℝ} (h : e < 1/4)
    (hb : 1-e ≤ b) (hi : i ≤ 1/2+e) : i < b := by linarith

open scoped ComplexOrder MatrixOrder
theorem orthogonal {A : CMatrix J J} (h : Aᴴ = A) (ha : A*A = A) : Effect A := by
  have hp := Matrix.posSemidef_conjTranspose_mul_self A
  have hn := Matrix.posSemidef_conjTranspose_mul_self (1-A)
  rw [h,ha] at hp
  rw [Matrix.conjTranspose_sub,Matrix.conjTranspose_one,h,Matrix.sub_mul,
      Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,ha,sub_self,sub_zero] at hn
  exact ⟨hp,hn⟩

#print axioms scored
#print axioms separated
#print axioms orthogonal
end SixBirdsBH.Closure.Smoothness.ProtectedReader
