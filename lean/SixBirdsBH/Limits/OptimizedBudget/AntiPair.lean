import SixBirdsBH.Limits.EarlyClassical.Counts
import SixBirdsBH.Limits.RecoveryFailure.Single

/-! The anticommuting-pair orbit of ONE actual physical normalizer channel.
Signed SAME-wire Clifford normalization supplies transitivity; neither
independent images nor the commuting-pair orbit is used. One wire is allowed.
Source construction only; Root owns focused compiler checks and acceptance. -/
noncomputable section
open scoped BigOperators Matrix CharTwo
namespace SixBirdsBH.Limits.OptimizedBudget
attribute [local instance] Classical.propDecidable
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Decoding.PartialCut
open SixBirdsBH.Evaporation.FrameSynthesis SixBirdsBH.Evaporation.NormalizerFrames
open SixBirdsBH.Evaporation.UniformNormalizerChannels
open SixBirdsBH.Evaporation.FinalChannelSource
open SixBirdsBH.Limits.EarlyClassical SixBirdsBH.Limits.RecoveryFailure
variable {W : Type*} [Fintype W] [DecidableEq W]

def AntiPair (W : Type*) [Fintype W] :=
  {pq : BinaryLabel W × BinaryLabel W // labelPairing pq.1 pq.2 = 1}
instance : Fintype (AntiPair W) := by
  classical
  unfold AntiPair
  infer_instance
instance : DecidableEq (AntiPair W) := Classical.decEq _

theorem anti_left_nonzero (p : AntiPair W) : p.val.1 ≠ 0 := by
  intro h
  have hp := p.property
  rw [h] at hp
  simpa using hp

theorem anti_right_nonzero (p : AntiPair W) : p.val.2 ≠ 0 := by
  intro h
  have hp := p.property
  rw [h] at hp
  simpa using hp

theorem anti_distinct (p : AntiPair W) : p.val.1 ≠ p.val.2 := by
  intro h
  have hp := p.property
  rw [h,pairing_self] at hp
  exact zero_ne_one hp

/-- Both signed rows are normalized by ONE SAME-wire word, including phases. -/
theorem signed_anti_pair_transitive (c : W) (p q a b : Pauli W)
    (hp : p.matrixᴴ = p.matrix) (hq : q.matrixᴴ = q.matrix)
    (ha : a.matrixᴴ = a.matrix) (hb : b.matrixᴴ = b.matrix)
    (hpq : labelPairing p.binary q.binary = 1)
    (hab : labelPairing a.binary b.binary = 1) :
    ∃ word : List (CliffordGate W), pauliAfter word p = a ∧ pauliAfter word q = b := by
  obtain ⟨u,hup,huq⟩ := signed_pair_to_zx c p q hp hq hpq
  obtain ⟨v,hva,hvb⟩ := signed_pair_to_zx c a b ha hb hab
  refine ⟨u ++ inverseWord v,?_,?_⟩
  · rw [pauliAfter_append,hup,←hva]
    exact inverseWord_return v a
  · rw [pauliAfter_append,huq,←hvb]
    exact inverseWord_return v b

def antiAction (C : PhysicalNormalizerChannel W) (p : AntiPair W) : AntiPair W :=
  ⟨(labelImage C p.val.1,labelImage C p.val.2),
    (wordBinary_pairing (channelWord C) _ _).trans p.property⟩

theorem antiAction_mul (A B : PhysicalNormalizerChannel W) (p : AntiPair W) :
    antiAction (channelMul A B) p = antiAction A (antiAction B p) := by
  apply Subtype.ext
  exact Prod.ext (labelImage_mul A B p.val.1) (labelImage_mul A B p.val.2)

theorem antiAction_injective (A : PhysicalNormalizerChannel W) :
    Function.Injective (antiAction A) := by
  intro p q h
  apply Subtype.ext
  have hh := congrArg Subtype.val h
  exact Prod.ext ((labelImage A).injective (congrArg Prod.fst hh))
    ((labelImage A).injective (congrArg Prod.snd hh))

/-- No N≥2 assumption: c is just one actual physical wire. -/
theorem actual_anti_action_transitive (c : W) (p q : AntiPair W) :
    ∃ A : PhysicalNormalizerChannel W, antiAction A p = q := by
  obtain ⟨word,hp,hq⟩ := signed_anti_pair_transitive c
    (hermitianLabel p.val.1) (hermitianLabel p.val.2)
    (hermitianLabel q.val.1) (hermitianLabel q.val.2)
    (hermitianLabel_hermitian _) (hermitianLabel_hermitian _)
    (hermitianLabel_hermitian _) (hermitianLabel_hermitian _)
    (by simpa only [hermitianLabel_binary] using p.property)
    (by simpa only [hermitianLabel_binary] using q.property)
  refine ⟨normalizerChannel (cliffordCircuitMatrix word) (cliffordCircuit_isClifford _),?_⟩
  apply Subtype.ext
  apply Prod.ext
  · change labelImage _ p.val.1 = q.val.1
    rw [labelImage_word,←hermitianLabel_binary p.val.1,wordBinary_actual,hp,hermitianLabel_binary]
  · change labelImage _ p.val.2 = q.val.2
    rw [labelImage_word,←hermitianLabel_binary p.val.2,wordBinary_actual,hq,hermitianLabel_binary]

def antiLaw (p : AntiPair W) : FiniteLaw (AntiPair W) :=
  uniformChannelLaw.push (fun C => antiAction C p)

theorem antiLaw_mass_equal (c : W) (p q r : AntiPair W) :
    (antiLaw p).mass q = (antiLaw p).mass r := by
  obtain ⟨A,hA⟩ := actual_anti_action_transitive c q r
  have hc (C : PhysicalNormalizerChannel W) :
      antiAction (channelMul A C) p = r ↔ antiAction C p = q := by
    rw [antiAction_mul,←hA]
    exact (antiAction_injective A).eq_iff
  change (∑ C : PhysicalNormalizerChannel W, if antiAction C p = q then _ else 0) =
    ∑ C : PhysicalNormalizerChannel W, if antiAction C p = r then _ else 0
  simp_rw [uniformChannel_mass]
  calc
    _ = (∑ C : PhysicalNormalizerChannel W, if antiAction (channelMul A C) p = r then
        (Fintype.card (PhysicalNormalizerChannel W) : ℝ)⁻¹ else 0) := by simp_rw [hc]
    _ = _ := Equiv.sum_comp (channelLeftEquiv A) (fun C : PhysicalNormalizerChannel W =>
      if antiAction C p = r then (Fintype.card (PhysicalNormalizerChannel W) : ℝ)⁻¹ else 0)

theorem antiLaw_mass (c : W) (p q : AntiPair W) :
    (antiLaw p).mass q = (Fintype.card (AntiPair W) : ℝ)⁻¹ := by
  letI : Nonempty (AntiPair W) := ⟨p⟩
  have h := (antiLaw p).total
  have he (r : AntiPair W) : (antiLaw p).mass r = (antiLaw p).mass q :=
    antiLaw_mass_equal c p r q
  simp_rw [he] at h
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at h
  have hn : (Fintype.card (AntiPair W) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [←one_div]
  apply (eq_div_iff hn).2
  simpa only [mul_comm] using h

private theorem anti_partner_card (p : BinaryLabel W) (hp : p ≠ 0) :
    Fintype.card {q : BinaryLabel W // labelPairing p q = 1} =
      Fintype.card (BinaryLabel W) / 2 := by
  obtain ⟨v,hv⟩ := nonzero_label_mate p hp
  have he : (fun q : BinaryLabel W => labelPairing p q = 1) =
      (fun q : BinaryLabel W => labelPairing p q ≠ 0) := by
    funext q
    apply propext
    constructor
    · intro h; rw [h]; exact one_ne_zero
    · intro h; exact (binary_scalar_zero_or_one _).resolve_left h
  have hc := Fintype.card_congr (Equiv.subtypeEquivRight
    (fun q : BinaryLabel W => Iff.of_eq (congrFun he q)))
  exact hc.trans ((Fintype.card_congr (kernelComplementEquiv p v hv)).symm.trans
    (pairing_kernel_card p hp))

private def antiSigmaEquiv : AntiPair W ≃
    Σ p : NonzeroLabel W, {q : BinaryLabel W // labelPairing p.val q = 1} where
  toFun p := ⟨⟨p.val.1,anti_left_nonzero p⟩,⟨p.val.2,p.property⟩⟩
  invFun p := ⟨(p.1.val,p.2.val),p.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Ordered anticommuting pairs; on ONE wire the count is exactly six. -/
theorem anti_pair_card : Fintype.card (AntiPair W) =
    (4^Fintype.card W - 1) * (4^Fintype.card W / 2) := by
  rw [Fintype.card_congr antiSigmaEquiv,Fintype.card_sigma]
  have hc (p : NonzeroLabel W) :
      Fintype.card {q : BinaryLabel W // labelPairing p.val q = 1} =
        Fintype.card (BinaryLabel W) / 2 := anti_partner_card p.val p.property
  simp_rw [hc]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  rw [nonzero_label_card,binary_label_card]
  norm_cast

end SixBirdsBH.Limits.OptimizedBudget
