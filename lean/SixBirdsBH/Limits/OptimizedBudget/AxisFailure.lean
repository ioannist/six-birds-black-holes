import SixBirdsBH.Limits.OptimizedBudget.Classical
import SixBirdsBH.Limits.OptimizedBudget.CleanReturn

/-! Earned finite upper tails for absence of an optimized logical support.
The physical ensemble is the actual CURRENT prefix, not the final radiation
channel. No final probability inequality is supplied as a premise. -/
noncomputable section
open scoped BigOperators
namespace SixBirdsBH.Limits.OptimizedBudget
attribute [local instance] Classical.propDecidable
open SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Decoding.PartialCut
open SixBirdsBH.Limits.EarlyClassical SixBirdsBH.Limits.RecoveryFailure
open SixBirdsBH.Evaporation.UniformNormalizerChannels
open SixBirdsBH.Evaporation.FinalChannelSource
universe u
variable {D F Z : Type u} [Fintype D] [DecidableEq D]
  [Fintype F] [DecidableEq F] [Fintype Z] [DecidableEq Z]

theorem corrected_count_zero_iff
    (C : PhysicalNormalizerChannel (ClassicalWires D F Z))
    (I : Finset (ClassicalWires D F Z)) (b : ℕ) (axis : Bool) (d : D) :
    targetCount (correctedAxisFor (F:=F) (Z:=Z) axis d) (ball I b) C = 0 ↔
      ¬ correctedBallEvent C I b axis d := by
  constructor
  · intro hz hex
    obtain ⟨eta, he⟩ := hex
    have hle : (1 : ℝ) ≤ targetCount (correctedAxisFor (F:=F) (Z:=Z) axis d) (ball I b) C := by
      unfold targetCount eventCount
      have h := Finset.single_le_sum
        (f := fun theta : Z → ZMod 2 =>
          @ite ℝ (labelImage C (correctedAxisFor axis d theta).val ∈ ball I b)
            (Classical.propDecidable _) 1 0)
        (a := eta) (fun _ _ => by dsimp only; split_ifs <;> norm_num) (Finset.mem_univ eta)
      simpa only [if_pos he] using h
    rw [hz] at hle
    norm_num at hle
  · intro hn
    have he : ∀ eta : Z → ZMod 2,
        ¬ labelImage C (correctedAxisFor axis d eta).val ∈ ball I b := by
      simpa only [correctedBallEvent, not_exists] using hn
    simp [targetCount, eventCount, he]

theorem corrected_axis_failure_bound
    (hn : 2 ≤ Fintype.card (ClassicalWires D F Z))
    (w z : ClassicalWires D F Z) (hwz : w ≠ z)
    (I : Finset (ClassicalWires D F Z)) (b : ℕ) (axis : Bool) (d : D)
    (hb : 0 < (ball I b).card) :
    eventMass uniformChannelLaw (fun C => ¬ correctedBallEvent C I b axis d) ≤
      2 / (((2 ^ Fintype.card Z : ℕ) : ℝ) * ((ball I b).card : ℝ) /
        ((4 ^ Fintype.card (ClassicalWires D F Z) - 1 : ℕ) : ℝ)) +
      3 / ((4 : ℝ) ^ Fintype.card (ClassicalWires D F Z) - 4) := by
  have hzero : 0 ∉ ball I b := by simp [mem_ball]
  have h := target_no_hit_clean_bound hn w z hwz
    (correctedAxisFor (F:=F) (Z:=Z) axis d) (correctedAxisFor_injective axis d)
    (correctedAxisFor_pairing_zero axis d) (ball I b) hzero hb
  simpa only [corrected_count_zero_iff, Fintype.card_fun, ZMod.card, Nat.cast_pow,
    Nat.cast_ofNat] using h

theorem original_axis_failure_bound {n : ℕ}
    {order : ClassicalWires D F Z ≃ Fin (n + 1)} (hn : 2 ≤ n + 1)
    (w z : ClassicalWires D F Z) (hwz : w ≠ z)
    (c : EvaporationClock (n + 1)) (hc : 0 < c.val)
    (b : ℕ) (axis : Bool) (d : D)
    (hb : 0 < (ball (interiorSet (order:=order) c) b).card) :
    eventMass (scheduleLaw (order:=order))
      (fun x => ¬ axisSmall (sampledSchedule x.1 x.2) c axis d b) ≤
      2 / (((2 ^ Fintype.card Z : ℕ) : ℝ) * (volume (n + 1) c.val b : ℝ) /
        ((4 ^ (n + 1) - 1 : ℕ) : ℝ)) + 3 / ((4 : ℝ) ^ (n + 1) - 4) := by
  rw [original_axis_failure_law c hc axis d b]
  have hN : Fintype.card (ClassicalWires D F Z) = n + 1 := by
    simpa only [Fintype.card_fin] using Fintype.card_congr order
  have hcut : c.val ≤ n + 1 := Nat.le_of_lt_succ c.isLt
  have h := corrected_axis_failure_bound (by omega) w z hwz
    (interiorSet (order:=order) c) b axis d hb
  simpa only [ball_card_volume, hN, interiorSet_card, Nat.sub_sub_self hcut] using h

end SixBirdsBH.Limits.OptimizedBudget
