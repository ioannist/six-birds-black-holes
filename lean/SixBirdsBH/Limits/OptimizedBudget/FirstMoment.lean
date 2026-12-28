import SixBirdsBH.Limits.OptimizedBudget.Ball
import SixBirdsBH.Limits.RecoveryFailure.Static
import SixBirdsBH.Recovery.InputKernel.CosetOptimization

/-! Optimized-axis first moment. The union is over ORIGINAL blank-Z
corrections, not over access subsets. No independence of corrections is used. -/
noncomputable section
open scoped BigOperators
namespace SixBirdsBH.Limits.OptimizedBudget
attribute [local instance] Classical.propDecidable
open SixBirdsBH.Evaporation SixBirdsBH.Decoding.PartialCut
open SixBirdsBH.Evaporation.UniformNormalizerChannels
open SixBirdsBH.Limits.EarlyClassical SixBirdsBH.Limits.RecoveryFailure
open SixBirdsBH.Recovery.InputKernel.Witnesses
variable {W : Type*} [Fintype W] [DecidableEq W]

private def ballSubtypeEquiv (I : Finset W) (b : ℕ) :
    {q : NonzeroLabel W // q.val ∈ ball I b} ≃ {v : BinaryLabel W // v ∈ ball I b} where
  toFun q := ⟨q.val.val,q.property⟩
  invFun v := ⟨⟨v.val,((mem_ball I b v.val).mp v.property).1⟩,v.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Uniformity comes from the actual signed physical single-label orbit. -/
theorem single_ball_probability (p : NonzeroLabel W) (I : Finset W) (b : ℕ) :
    eventMass (uniformChannelLaw (W:=W)) (fun C => labelImage C p.val ∈ ball I b) =
      ((ball I b).card : ℝ) / ((4^Fintype.card W-1 : ℕ) : ℝ) := by
  have he : eventMass (uniformChannelLaw (W:=W))
      (fun C => labelImage C p.val ∈ ball I b) =
      eventMass (singleLaw p) (fun q : NonzeroLabel W => q.val ∈ ball I b) :=
    (eventMass_push uniformChannelLaw (fun C => singleAction C p)
      (fun q : NonzeroLabel W => q.val ∈ ball I b)).symm
  rw [he,eventMass_constant _ _ _ (singleLaw_mass p)]
  have hc : Fintype.card {q : NonzeroLabel W // q.val ∈ ball I b} = (ball I b).card := by
    rw [Fintype.card_congr (ballSubtypeEquiv I b)]
    exact Fintype.card_coe _
  rw [nonzero_label_card,div_eq_mul_inv]
  simpa only [← Nat.card_eq_fintype_card] using
    congrArg (fun j : ℕ => (j : ℝ) * (((4^Fintype.card W-1 : ℕ) : ℝ))⁻¹) hc

universe u
variable {D F Z : Type u} [Fintype D] [DecidableEq D]
  [Fintype F] [DecidableEq F] [Fintype Z] [DecidableEq Z]

/-- Nonzero is earned on the actual diary coordinate, for BOTH axes. -/
def correctedAxisFor (axis : Bool) (d : D) (eta : Z → ZMod 2) :
    NonzeroLabel (ClassicalWires D F Z) :=
  ⟨diaryAxis (F:=F) (Z:=Z) axis d + blankCorrection (D:=D) (F:=F) eta,by
    intro h
    cases axis with
    | false =>
      have hv : (diaryAxis (F:=F) (Z:=Z) false d +
          blankCorrection (D:=D) (F:=F) eta).1 (.inl d) = 1 := by
        simp only [Prod.fst_add, Pi.add_apply]
        simp [diaryAxis, xLabel, blankCorrection]
      have he := congrArg (fun v : BinaryLabel (ClassicalWires D F Z) => v.1 (.inl d)) h
      change (diaryAxis (F:=F) (Z:=Z) false d +
        blankCorrection (D:=D) (F:=F) eta).1 (.inl d) = 0 at he
      rw [hv] at he
      exact one_ne_zero he
    | true =>
      have hv : (diaryAxis (F:=F) (Z:=Z) true d +
          blankCorrection (D:=D) (F:=F) eta).2 (.inl d) = 1 := by
        simp only [Prod.snd_add, Pi.add_apply]
        simp [diaryAxis, zLabel, blankCorrection]
      have he := congrArg (fun v : BinaryLabel (ClassicalWires D F Z) => v.2 (.inl d)) h
      change (diaryAxis (F:=F) (Z:=Z) true d +
        blankCorrection (D:=D) (F:=F) eta).2 (.inl d) = 0 at he
      rw [hv] at he
      exact one_ne_zero he⟩

/-- Distinct blank corrections give distinct actual input labels. -/
theorem correctedAxisFor_injective (axis : Bool) (d : D) :
    Function.Injective (correctedAxisFor (F:=F) (Z:=Z) axis d) := by
  intro eta theta h
  funext z
  have he := congrArg (fun v : NonzeroLabel (ClassicalWires D F Z) =>
    v.val.2 (.inr (.inr z))) h
  cases axis <;> simpa [correctedAxisFor,diaryAxis,xLabel,zLabel,blankCorrection,
    Pi.single_apply] using he

def correctedBallEvent (C : PhysicalNormalizerChannel (ClassicalWires D F Z))
    (I : Finset (ClassicalWires D F Z)) (b : ℕ) (axis : Bool) (d : D) : Prop :=
  ∃ eta : Z → ZMod 2, labelImage C (correctedAxisFor axis d eta).val ∈ ball I b

theorem corrected_ball_first_moment (I : Finset (ClassicalWires D F Z))
    (b : ℕ) (axis : Bool) (d : D) :
    eventMass uniformChannelLaw (fun C => correctedBallEvent C I b axis d) ≤
      min 1 (((2^Fintype.card Z : ℕ) : ℝ) *
        ((ball I b).card : ℝ) / ((4^Fintype.card (ClassicalWires D F Z)-1 : ℕ) : ℝ)) := by
  apply le_min (event_mass_le_one _ _)
  have hu := finite_union_bound (uniformChannelLaw (W:=ClassicalWires D F Z))
    (fun C (eta : Z → ZMod 2) => labelImage C (correctedAxisFor axis d eta).val ∈ ball I b)
  change eventMass uniformChannelLaw (fun C => correctedBallEvent C I b axis d) ≤ _ at hu
  simp_rw [single_ball_probability] at hu
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_fun,
    ZMod.card,Nat.cast_pow,Nat.cast_ofNat,mul_div_assoc] using hu

theorem corrected_ball_first_moment_volume (I : Finset (ClassicalWires D F Z))
    (b : ℕ) (axis : Bool) (d : D) :
    eventMass uniformChannelLaw (fun C => correctedBallEvent C I b axis d) ≤
      min 1 (((2^Fintype.card Z : ℕ) : ℝ) *
        (volume (Fintype.card (ClassicalWires D F Z))
          (Fintype.card (ClassicalWires D F Z)-I.card) b : ℝ) /
        ((4^Fintype.card (ClassicalWires D F Z)-1 : ℕ) : ℝ)) := by
  simpa only [ball_card_volume] using corrected_ball_first_moment I b axis d

end SixBirdsBH.Limits.OptimizedBudget
