import SixBirdsBH.Limits.OptimizedBudget.SecondMoment
import SixBirdsBH.Limits.OptimizedBudget.PairCard
import SixBirdsBH.Limits.OptimizedBudget.VarianceAlgebra

/-! A finite probability return with explicit inverse-mean and finite-size
costs. All moments, family-size and orbit-cardinality inputs are proved above. -/
noncomputable section
namespace SixBirdsBH.Limits.OptimizedBudget
open SixBirdsBH.Evaporation SixBirdsBH.Decoding.PartialCut
open SixBirdsBH.Evaporation.UniformNormalizerChannels
open SixBirdsBH.Limits.EarlyClassical SixBirdsBH.Limits.RecoveryFailure

theorem target_no_hit_clean_bound
    {W I : Type*} [Fintype W] [DecidableEq W]
    [Fintype I] [DecidableEq I] [Nonempty I]
    (hn : 2 ≤ Fintype.card W) (c d : W) (hcd : c ≠ d)
    (v : I → NonzeroLabel W) (hv : Function.Injective v)
    (hcomm : ∀ i j, labelPairing (v i).val (v j).val = 0)
    (B : Finset (BinaryLabel W)) (hB : 0 ∉ B) (hb : 0 < B.card) :
    eventMass uniformChannelLaw (fun C => targetCount v B C = 0) ≤
      2 / ((Fintype.card I : ℝ) * (B.card : ℝ) /
        ((4 ^ Fintype.card W - 1 : ℕ) : ℝ)) +
      3 / ((4 : ℝ) ^ Fintype.card W - 4) := by
  let s : ℝ := (2 : ℝ) ^ Fintype.card W
  let m : ℝ := Fintype.card I
  let b : ℝ := B.card
  let L : ℝ := ((4 ^ Fintype.card W - 1 : ℕ) : ℝ)
  let P : ℝ := Fintype.card (CommutingPair W)
  have hsq : s ^ 2 = (4 : ℝ) ^ Fintype.card W := by
    dsimp [s]
    rw [pow_two, ← mul_pow]
    norm_num
  have hs : 2 < s := by
    have h := pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) hn
    change (2 : ℝ) ^ 2 ≤ s at h
    norm_num at h
    linarith
  have hm : 0 < m := by dsimp [m]; exact_mod_cast Fintype.card_pos (α:=I)
  have hbR : 0 < b := by dsimp [b]; exact_mod_cast hb
  have hms : m ≤ s + 2 := by
    have h := input_family_card_le v hv hcomm
    change m ≤ s at h
    linarith
  have hL : L = s ^ 2 - 1 := by
    dsimp [L]
    rw [Nat.cast_sub (Nat.one_le_pow _ _ (by decide)), Nat.cast_pow, Nat.cast_one]
    norm_num only [Nat.cast_ofNat]
    rw [← hsq]
  have hP : P = (s ^ 2 - 1) * (s ^ 2 - 4) / 2 := pair_card_real hn
  have h1 : 0 < s ^ 2 - 1 := by nlinarith
  have h4 : 0 < s ^ 2 - 4 := by nlinarith
  have hraw : eventMass uniformChannelLaw (fun C => targetCount v B C = 0) ≤
      (m * b / L + m * (m - 1) * ((b ^ 2 / 2 + (s - 2) * b / 2) / P) -
        (m * b / L) ^ 2) / (m * b / L) ^ 2 :=
    target_no_hit_spectral_bound c d hcd v hv hcomm B hB hb
  rw [hL, hP] at hraw
  have halgebra :
      (m * b / (s ^ 2 - 1) + m * (m - 1) *
        ((b ^ 2 / 2 + (s - 2) * b / 2) / ((s ^ 2 - 1) * (s ^ 2 - 4) / 2)) -
        (m * b / (s ^ 2 - 1)) ^ 2) / (m * b / (s ^ 2 - 1)) ^ 2 =
      varianceEnvelope s m b := by
    unfold varianceEnvelope
    field_simp [ne_of_gt h1, ne_of_gt h4, ne_of_gt hm, ne_of_gt hbR]
    <;> ring
  rw [halgebra] at hraw
  have hclean := hraw.trans (variance_envelope_clean s m b hs hm hms hbR)
  rw [← hL, hsq] at hclean
  exact hclean

end SixBirdsBH.Limits.OptimizedBudget
