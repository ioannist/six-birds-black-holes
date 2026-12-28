import SixBirdsBH.Limits.OptimizedBudget.SupportConcentration
import SixBirdsBH.Limits.RecoveryFailure.Static

/-! Return FULL-carrier support concentration through the already-earned
actual physical-channel orbit laws. A subtype event injects into the full
carrier event; exact finite normalization supplies the conditioning factors.
Both anticommuting axes are transported by ONE physical channel. No optimized
budget, asymptotic profile, or independent-image conclusion is asserted. -/
noncomputable section
open scoped BigOperators
namespace SixBirdsBH.Limits.OptimizedBudget.OrbitSupportConcentration
attribute [local instance] Classical.propDecidable
open SixBirdsBH.Evaporation SixBirdsBH.Decoding.PartialCut
open SixBirdsBH.Evaporation.UniformNormalizerChannels
open SixBirdsBH.Limits.EarlyClassical SixBirdsBH.Limits.RecoveryFailure
variable {W : Type*} [Fintype W] [DecidableEq W]

private theorem subtype_full_event_bound {T : Type*} [Fintype T] [Nonempty T]
    (P : T → Prop) [sFintype : Fintype {t : T // P t}] (hsub : Nonempty {t : T // P t})
    (law : FiniteLaw {t : T // P t})
    (hmass : ∀ t, law.mass t = (Fintype.card {t : T // P t} : ℝ)⁻¹)
    (Q : T → Prop) :
    eventMass law (fun t => Q t.val) ≤
      (Fintype.card T : ℝ)/(Fintype.card {t : T // P t} : ℝ) *
        eventMass (FiniteLaw.uniform T) Q := by
  letI : Nonempty {t : T // P t} := hsub
  let f : {t : {t : T // P t} // Q t.val} → {t : T // Q t} :=
    fun t => ⟨t.val.val,t.property⟩
  have hf : Function.Injective f := by
    intro a b h
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun t : {t : T // Q t}=>t.val) h
  have hcard := Fintype.card_le_of_injective f hf
  have hcardR : (Fintype.card {t : {t : T // P t} // Q t.val} : ℝ) ≤
      (Fintype.card {t : T // Q t} : ℝ) := by exact_mod_cast hcard
  have hT : (Fintype.card T : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hP : (Fintype.card {t : T // P t} : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [eventMass_constant law _ _ hmass,
    eventMass_constant (FiniteLaw.uniform T) Q ((Fintype.card T : ℝ)⁻¹) (fun _ => rfl)]
  calc
    _ ≤ (Fintype.card {t : T // Q t} : ℝ) *
        (Fintype.card {t : T // P t} : ℝ)⁻¹ :=
      mul_le_mul_of_nonneg_right hcardR (inv_nonneg.mpr (Nat.cast_nonneg _))
    _ = _ := by field_simp [hT,hP] <;> ring

private theorem four_pow_card_ge_four (c : W) : 4 ≤ 4^Fintype.card W := by
  letI : Nonempty W := ⟨c⟩
  have hn : 1 ≤ Fintype.card W := Fintype.card_pos
  simpa only [pow_one] using (pow_le_pow_right₀ (by decide : 1 ≤ (4 : ℕ)) hn)

private theorem single_card_ratio (c : W) :
    (Fintype.card (BinaryLabel W) : ℝ)/(Fintype.card (NonzeroLabel W) : ℝ) ≤ 4/3 := by
  have h4 := four_pow_card_ge_four c
  have h1 : 1 ≤ 4^Fintype.card W := by omega
  have hs : (4 : ℝ) ≤ (4^Fintype.card W : ℕ) := by exact_mod_cast h4
  rw [binary_label_card,nonzero_label_card,Nat.cast_sub h1,Nat.cast_one]
  apply (div_le_iff₀ (by linarith : (0 : ℝ) < (4^Fintype.card W : ℕ)-1)).mpr
  nlinarith

private theorem pair_full_card : Fintype.card (PairBall.PairLabel W) = 16^Fintype.card W := by
  rw [Fintype.card_prod,binary_label_card]
  rw [← Nat.mul_pow]

private theorem anti_card_ratio (c : W) :
    (Fintype.card (PairBall.PairLabel W) : ℝ)/(Fintype.card (AntiPair W) : ℝ) ≤ 8/3 := by
  letI : Nonempty W := ⟨c⟩
  have hn : Fintype.card W ≠ 0 := Fintype.card_ne_zero
  have h4 := four_pow_card_ge_four c
  have h1 : 1 ≤ 4^Fintype.card W := by omega
  have hs : (4 : ℝ) ≤ (4^Fintype.card W : ℕ) := by exact_mod_cast h4
  have heven : 2 ∣ 4^Fintype.card W := dvd_pow (by decide : 2 ∣ (4 : ℕ)) hn
  have hhalf : ((4^Fintype.card W/2 : ℕ) : ℝ) = (4^Fintype.card W : ℕ)/2 := by
    have hm : ((4^Fintype.card W/2 : ℕ) : ℝ)*2 = (4^Fintype.card W : ℕ) := by
      exact_mod_cast Nat.div_mul_cancel heven
    linarith
  have h16 : (16 : ℕ)^Fintype.card W = (4^Fintype.card W)^2 := by
    calc
      _ = ((4 : ℕ)*4)^Fintype.card W := by norm_num
      _ = _ := by rw [mul_pow,pow_two]
  rw [pair_full_card,anti_pair_card,Nat.cast_mul,h16,Nat.cast_pow,
    Nat.cast_sub h1,Nat.cast_one,hhalf]
  have hpos : (0 : ℝ) < (4^Fintype.card W : ℕ) := by linarith
  have hden : (0 : ℝ) < ((4^Fintype.card W : ℕ)-1)*((4^Fintype.card W : ℕ)/2) :=
    mul_pos (by linarith) (div_pos hpos (by norm_num))
  apply (div_le_iff₀ hden).mpr
  have hquad : (0 : ℝ) ≤ (4^Fintype.card W : ℕ)*((4^Fintype.card W : ℕ)-4) :=
    mul_nonneg hpos.le (by linarith)
  nlinarith

private theorem single_full_event_bound (p : NonzeroLabel W) (Q : BinaryLabel W → Prop) :
    eventMass (uniformChannelLaw (W:=W)) (fun C => Q (labelImage C p.val)) ≤
      (Fintype.card (BinaryLabel W) : ℝ)/(Fintype.card (NonzeroLabel W) : ℝ) *
        eventMass (FiniteLaw.uniform (BinaryLabel W)) Q := by
  letI : Nonempty (NonzeroLabel W) := ⟨p⟩
  have he : eventMass (uniformChannelLaw (W:=W)) (fun C => Q (labelImage C p.val)) =
      eventMass (singleLaw p) (fun q => Q q.val) :=
    (eventMass_push uniformChannelLaw (fun C => singleAction C p)
      (fun q : NonzeroLabel W => Q q.val)).symm
  rw [he]
  exact subtype_full_event_bound (sFintype:=(inferInstance : Fintype (NonzeroLabel W)))
    (fun v : BinaryLabel W => v ≠ 0) ⟨p⟩
    (singleLaw p) (singleLaw_mass p) Q

private theorem anti_full_event_bound (c : W) (p : AntiPair W)
    (Q : PairBall.PairLabel W → Prop) :
    eventMass (uniformChannelLaw (W:=W)) (fun C => Q (antiAction C p).val) ≤
      (Fintype.card (PairBall.PairLabel W) : ℝ)/(Fintype.card (AntiPair W) : ℝ) *
        eventMass (FiniteLaw.uniform (PairBall.PairLabel W)) Q := by
  letI : Nonempty (AntiPair W) := ⟨p⟩
  have he : eventMass (uniformChannelLaw (W:=W)) (fun C => Q (antiAction C p).val) =
      eventMass (antiLaw p) (fun q => Q q.val) :=
    (eventMass_push uniformChannelLaw (fun C => antiAction C p)
      (fun q : AntiPair W => Q q.val)).symm
  rw [he]
  exact subtype_full_event_bound (sFintype:=(inferInstance : Fintype (AntiPair W)))
    (fun v : PairBall.PairLabel W => labelPairing v.1 v.2 = 1) ⟨p⟩
    (antiLaw p) (antiLaw_mass c p) Q

/-- Actual uniform physical-channel single-label concentration. The full-carrier
center is retained; the finite conditioning cost is earned and bounded by 4/3. -/
theorem single_orbit_support_tail (c : W) (p : NonzeroLabel W) (I : Finset W)
    (epsilon : ℝ) (hepsilon : 0 < epsilon) :
    eventMass (uniformChannelLaw (W:=W)) (fun C =>
      epsilon ≤ |(interiorSupport I (labelImage C p.val)).card-(I.card : ℝ)*3/4|) ≤
        (4/3 : ℝ)*((I.card : ℝ)*3/16)/epsilon^2 := by
  let Q : BinaryLabel W → Prop := fun v =>
    epsilon ≤ |(interiorSupport I v).card-(I.card : ℝ)*3/4|
  have hu := single_full_event_bound p Q
  have htail := SupportConcentration.pauli_support_tail I epsilon hepsilon
  have hnonneg : 0 ≤ eventMass (FiniteLaw.uniform (BinaryLabel W)) Q :=
    event_mass_nonneg _ _
  calc
    _ ≤ (Fintype.card (BinaryLabel W) : ℝ)/(Fintype.card (NonzeroLabel W) : ℝ) *
        eventMass (FiniteLaw.uniform (BinaryLabel W)) Q := hu
    _ ≤ (4/3 : ℝ)*eventMass (FiniteLaw.uniform (BinaryLabel W)) Q :=
      mul_le_mul_of_nonneg_right (single_card_ratio c) hnonneg
    _ ≤ (4/3 : ℝ)*(((I.card : ℝ)*3/16)/epsilon^2) :=
      mul_le_mul_of_nonneg_left htail (by norm_num)
    _ = _ := by ring

/-- ONE actual channel acts on BOTH anticommuting axes. Finite normalization
costs at most 8/3, without any independent-images or commuting-pair argument. -/
theorem anti_orbit_support_tail (c : W) (p : AntiPair W) (I : Finset W)
    (epsilon : ℝ) (hepsilon : 0 < epsilon) :
    eventMass (uniformChannelLaw (W:=W)) (fun C =>
      epsilon ≤ |(PairBall.unionSupport I (antiAction C p).val).card-(I.card : ℝ)*15/16|) ≤
        (8/3 : ℝ)*((I.card : ℝ)*15/256)/epsilon^2 := by
  let Q : PairBall.PairLabel W → Prop := fun v =>
    epsilon ≤ |(PairBall.unionSupport I v).card-(I.card : ℝ)*15/16|
  have hu := anti_full_event_bound c p Q
  have htail := SupportConcentration.pair_support_tail I epsilon hepsilon
  have hnonneg : 0 ≤ eventMass (FiniteLaw.uniform (PairBall.PairLabel W)) Q :=
    event_mass_nonneg _ _
  calc
    _ ≤ (Fintype.card (PairBall.PairLabel W) : ℝ)/(Fintype.card (AntiPair W) : ℝ) *
        eventMass (FiniteLaw.uniform (PairBall.PairLabel W)) Q := hu
    _ ≤ (8/3 : ℝ)*eventMass (FiniteLaw.uniform (PairBall.PairLabel W)) Q :=
      mul_le_mul_of_nonneg_right (anti_card_ratio c) hnonneg
    _ ≤ (8/3 : ℝ)*(((I.card : ℝ)*15/256)/epsilon^2) :=
      mul_le_mul_of_nonneg_left htail (by norm_num)
    _ = _ := by ring

end SixBirdsBH.Limits.OptimizedBudget.OrbitSupportConcentration
