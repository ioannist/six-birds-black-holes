import SixBirdsBH.Evaporation.StabilizerReturn
import SixBirdsBH.Limits.UniformPurity.Original

/-! Actual conditioned-classical entropy and saturation at every original cut.

The ranks below are constructed from the operator-locality submodule of the
actual all-Z stabilizers, transported by a representative of ONE physical
channel. The representative is chosen independently of the input. The sampled
schedule return uses its actual finalChannel at every time, not a fresh channel
draw at each cut. Subtraction in signedDeficit is integer subtraction.

These statements include the one-diary/no-formation source used for the
ordering law. They also hold for every fixed conditioned classical d,f source;
they do not assert this entropy formula for formation-averaged mixed sources.
Identification with a separately defined label-space intersection requires its
own linear-equivalence return and is not silently built into these definitions.
-/
noncomputable section
open scoped Matrix Kronecker
namespace SixBirdsBH.Limits.OrderingRank
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Prediction
open SixBirdsBH.Evaporation.UniformNormalizerChannels
open SixBirdsBH.Evaporation.FinalChannelSource
open SixBirdsBH.Limits.UniformPurity

variable {W R H : Type*} [Fintype W] [DecidableEq W]
  [Fintype R] [DecidableEq R] [Fintype H] [DecidableEq H]

/-- Dimension of the actual transported all-Z coefficient space whose
operators are identity on the entire complementary wire set. -/
def cutRank (C : PhysicalNormalizerChannel W) (cut : W ≃ R ⊕ H) : ℕ :=
  Module.finrank (ZMod 2)
    (coefficientSupport ((channelWord C).map (CliffordGate.map cut.toEmbedding)))

private theorem cut_basis_swap (cut : W ≃ R ⊕ H) :
    cutBasisEquiv (cut.trans (Equiv.sumComm R H)) =
      (cutBasisEquiv cut).trans (Equiv.prodComm (Basis R) (Basis H)) := by
  apply Equiv.ext
  intro a
  rfl

/-- Purity of the actual Clifford-evolved zero source equates the two
complementary entropies, hence the two independently constructed support ranks.
No complementary-rank identity is supplied as a premise. -/
theorem cut_rank_complement (C : PhysicalNormalizerChannel W) (cut : W ≃ R ⊕ H) :
    (Fintype.card R : ℤ) - cutRank C cut =
      (Fintype.card H : ℤ) - cutRank C (cut.trans (Equiv.sumComm R H)) := by
  let ρ := evolvedAtCut cut (channelWord C) (basisState (zeroWord W))
  have hp : HasPureKet ρ :=
    ((basisState_hasPureKet (zeroWord W)).encode _
      (cliffordCircuit_isClifford (channelWord C)).1).reindex (cutBasisEquiv cut)
  have hs : evolvedAtCut (cut.trans (Equiv.sumComm R H)) (channelWord C)
      (basisState (zeroWord W)) = ρ.reindex (Equiv.prodComm (Basis R) (Basis H)) := by
    dsimp only [ρ, evolvedAtCut]
    rw [density_reindex_trans,cut_basis_swap]
  have he := hp.marginal_entropy
  rw [← hs] at he
  change renyiTwoBits (evolvedAtCut cut (channelWord C)
      (basisState (zeroWord W))).marginalRight = _ at he
  rw [evolved_zero_entropy_rank,evolved_zero_entropy_rank] at he
  change (Fintype.card R : ℝ) - (cutRank C cut : ℝ) =
    (Fintype.card H : ℝ) - (cutRank C (cut.trans (Equiv.sumComm R H)) : ℝ) at he
  exact_mod_cast he

variable {D F Z : Type*} [Fintype D] [DecidableEq D]
  [Fintype F] [DecidableEq F] [Fintype Z] [DecidableEq Z]

/-- The actual conditioned source is Pauli-related to the zero source. Thus
the rank is independent of both catalog labels without changing the circuit. -/
theorem classical_cut_entropy_rank
    (C : PhysicalNormalizerChannel (ClassicalWires D F Z))
    (cut : ClassicalWires D F Z ≃ R ⊕ H) (d : D → Bool) (f : F → Bool) :
    renyiTwoBits (cutRadiation cut C (classicalConditioned d f)) =
      (Fintype.card R : ℝ) - cutRank C cut := by
  change renyiTwoBits (evolvedAtCut cut (channelWord C)
    (classicalConditioned d f)).marginalRight = _
  exact (classical_catalog_entropy d f cut (channelWord C)).trans
    (evolved_zero_entropy_rank cut (channelWord C))

variable {n : ℕ}

def radiationRank (order : W ≃ Fin (n+1)) (C : PhysicalNormalizerChannel W) (t : ℕ) : ℕ :=
  cutRank C (physicalCut order t)

def holeRank (order : W ≃ Fin (n+1)) (C : PhysicalNormalizerChannel W) (t : ℕ) : ℕ :=
  cutRank C ((physicalCut order t).trans
    (Equiv.sumComm (Radiation order t) (Hole order t)))

def signedDeficit (order : W ≃ Fin (n+1)) (C : PhysicalNormalizerChannel W) (t : ℕ) : ℤ :=
  ((n+1 : ℕ) : ℤ) - 2*(t : ℤ) + radiationRank order C t

/-- The signed expression is an actual complementary support dimension;
there is no truncating natural subtraction, even beyond the midpoint. -/
theorem signedDeficit_eq_holeRank (order : W ≃ Fin (n+1))
    (C : PhysicalNormalizerChannel W) (t : ℕ) (ht : t ≤ n+1) :
    signedDeficit order C t = (holeRank order C t : ℤ) := by
  have he := cut_rank_complement C (physicalCut order t)
  rw [radiation_card order t ht,hole_card order t,Nat.cast_sub ht] at he
  change (t : ℤ) - (radiationRank order C t : ℤ) =
    ((n+1 : ℕ) : ℤ) - (t : ℤ) - (holeRank order C t : ℤ) at he
  unfold signedDeficit
  omega

theorem signedDeficit_nonneg (order : W ≃ Fin (n+1))
    (C : PhysicalNormalizerChannel W) (t : ℕ) (ht : t ≤ n+1) :
    0 ≤ signedDeficit order C t := by
  rw [signedDeficit_eq_holeRank order C t ht]
  exact Int.natCast_nonneg _

variable {order : ClassicalWires D F Z ≃ Fin (n+1)}

/-- The SAME actual final physical channel controls every original radiation
cut, including zero and terminal. Both original input labels remain arbitrary. -/
theorem sampled_classical_entropy_rank
    (C : PhysicalNormalizerChannel (ClassicalWires D F Z)) (tail : SuffixChannels order)
    (d : D → Bool) (f : F → Bool) (c : EvaporationClock (n+1)) :
    (sampledSchedule C tail).entropy (classicalScheduleInitial (Z:=Z) d f) c.val =
      (c.val : ℝ) - radiationRank order (finalChannel C tail) c.val := by
  have hc : c.val ≤ n+1 := Nat.le_of_lt_succ c.isLt
  rw [LegalSchedule.entropy_of_le _ _ c.val hc,
    sampled_original_radiation C tail (classicalScheduleInitial (Z:=Z) d f) c,
    classicalScheduleInitial,density_tensor_marginal,
    classical_cut_entropy_rank,radiation_card order c.val hc]
  rfl

/-- The equivalent hole-local expression has a nonnegative, actual rank. -/
theorem sampled_classical_entropy_hole_rank
    (C : PhysicalNormalizerChannel (ClassicalWires D F Z)) (tail : SuffixChannels order)
    (d : D → Bool) (f : F → Bool) (c : EvaporationClock (n+1)) :
    (sampledSchedule C tail).entropy (classicalScheduleInitial (Z:=Z) d f) c.val =
      ((n+1 : ℕ) : ℝ) - c.val - holeRank order (finalChannel C tail) c.val := by
  rw [sampled_classical_entropy_rank]
  have hi := signedDeficit_eq_holeRank order (finalChannel C tail) c.val
    (Nat.le_of_lt_succ c.isLt)
  have hr : ((n+1 : ℕ) : ℝ) - 2*(c.val : ℝ) +
      (radiationRank order (finalChannel C tail) c.val : ℝ) =
        (holeRank order (finalChannel C tail) c.val : ℝ) := by
    unfold signedDeficit at hi
    exact_mod_cast hi
  linarith

/-- This is the ORIGINAL saturation predicate, not a replacement definition. -/
theorem sampled_classical_saturated_iff_deficit
    (C : PhysicalNormalizerChannel (ClassicalWires D F Z)) (tail : SuffixChannels order)
    (d : D → Bool) (f : F → Bool) (c : EvaporationClock (n+1)) :
    Saturated (n+1) 0 ((sampledSchedule C tail).entropy
      (classicalScheduleInitial (Z:=Z) d f)) c.val ↔
        signedDeficit order (finalChannel C tail) c.val ≤ 1 := by
  unfold Saturated
  rw [sampled_classical_entropy_rank]
  have hc : ((signedDeficit order (finalChannel C tail) c.val : ℤ) : ℝ) =
      ((n+1 : ℕ) : ℝ) - 2*(c.val : ℝ) +
        (radiationRank order (finalChannel C tail) c.val : ℝ) := by
    simp only [signedDeficit,Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_natCast,
      Int.cast_ofNat]
  have he : ((n+1 : ℕ) : ℝ) - c.val + (0 : ℕ) - 1 ≤
      (c.val : ℝ) - radiationRank order (finalChannel C tail) c.val ↔
        ((signedDeficit order (finalChannel C tail) c.val : ℤ) : ℝ) ≤ 1 := by
    rw [hc]
    simp only [Nat.cast_zero, add_zero]
    constructor <;> intro h <;> linarith
  rw [he]
  norm_cast

theorem sampled_classical_saturated_iff_holeRank
    (C : PhysicalNormalizerChannel (ClassicalWires D F Z)) (tail : SuffixChannels order)
    (d : D → Bool) (f : F → Bool) (c : EvaporationClock (n+1)) :
    Saturated (n+1) 0 ((sampledSchedule C tail).entropy
      (classicalScheduleInitial (Z:=Z) d f)) c.val ↔
        holeRank order (finalChannel C tail) c.val ≤ 1 := by
  rw [sampled_classical_saturated_iff_deficit,
    signedDeficit_eq_holeRank order (finalChannel C tail) c.val
      (Nat.le_of_lt_succ c.isLt)]
  norm_cast

#print axioms cut_rank_complement
#print axioms classical_cut_entropy_rank
#print axioms signedDeficit_eq_holeRank
#print axioms signedDeficit_nonneg
#print axioms sampled_classical_entropy_rank
#print axioms sampled_classical_entropy_hole_rank
#print axioms sampled_classical_saturated_iff_deficit
#print axioms sampled_classical_saturated_iff_holeRank

end SixBirdsBH.Limits.OrderingRank
