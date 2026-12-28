import SixBirdsBH.Limits.EarlyClassical.Incidence

/-! UNCHECKED until focused receipt. Genuine actual SINGLE-label orbit law;
no independent commuting partner, two-wire premise, or empty normalized law. -/
noncomputable section
open scoped BigOperators Matrix CharTwo
namespace SixBirdsBH.Limits.RecoveryFailure
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2000000
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
open SixBirdsBH.Decoding.PartialCut SixBirdsBH.Evaporation.UniformNormalizerChannels
open SixBirdsBH.Evaporation.FinalChannelSource
open SixBirdsBH.Limits.EarlyClassical SixBirdsBH.Limits.UniformPurity
variable {W : Type*} [Fintype W] [DecidableEq W]

def NonzeroLabel (W : Type*) [Fintype W] := {v : BinaryLabel W // v≠0}
instance : Fintype (NonzeroLabel W) := by
  classical
  unfold NonzeroLabel
  infer_instance
instance : DecidableEq (NonzeroLabel W) := Classical.decEq _

def singleAction (C : PhysicalNormalizerChannel W) (p : NonzeroLabel W) : NonzeroLabel W :=
  ⟨labelImage C p.val,by
    intro h
    exact p.property ((labelImage C).injective (by simpa only [map_zero] using h))⟩

theorem singleAction_mul (A B : PhysicalNormalizerChannel W) (p : NonzeroLabel W) :
    singleAction (channelMul A B) p=singleAction A (singleAction B p) :=
  Subtype.ext (labelImage_mul A B p.val)

theorem singleAction_injective (A : PhysicalNormalizerChannel W) : Function.Injective (singleAction A) := by
  intro p q h
  exact Subtype.ext ((labelImage A).injective (congrArg Subtype.val h))

/-- Actual signed single-Pauli transitivity earns the binary action. The
physical wire is obtained from the nonzero input itself; N=1 is permitted. -/
theorem actual_single_action_transitive (p q : NonzeroLabel W) :
    ∃A : PhysicalNormalizerChannel W,singleAction A p=q := by
  have hW : Nonempty W := by
    by_contra h
    apply p.property
    apply Prod.ext <;> funext w <;> exact (h ⟨w⟩).elim
  let c : W := Classical.choice hW
  obtain ⟨word,hw⟩ := signed_noncentral_transitive c (hermitianLabel p.val) (hermitianLabel q.val)
    (hermitianLabel_hermitian _) (hermitianLabel_hermitian _)
    (by rw [hermitianLabel_binary]; exact p.property)
    (by rw [hermitianLabel_binary]; exact q.property)
  refine ⟨normalizerChannel (cliffordCircuitMatrix word) (cliffordCircuit_isClifford _),?_⟩
  apply Subtype.ext
  change labelImage _ p.val=q.val
  rw [labelImage_word,←hermitianLabel_binary p.val,wordBinary_actual,hw,hermitianLabel_binary]

def singleLaw (p : NonzeroLabel W) : FiniteLaw (NonzeroLabel W) :=
  uniformChannelLaw.push (fun C=>singleAction C p)

theorem singleLaw_mass_equal (p q r : NonzeroLabel W) :
    (singleLaw p).mass q=(singleLaw p).mass r := by
  obtain ⟨A,hA⟩ := actual_single_action_transitive q r
  have hc (C : PhysicalNormalizerChannel W) : singleAction (channelMul A C) p=r ↔ singleAction C p=q := by
    rw [singleAction_mul,←hA]
    exact (singleAction_injective A).eq_iff
  change (∑C : PhysicalNormalizerChannel W,if singleAction C p=q then _ else 0)=
    ∑C : PhysicalNormalizerChannel W,if singleAction C p=r then _ else 0
  simp_rw [uniformChannel_mass]
  calc
    _=(∑C : PhysicalNormalizerChannel W,if singleAction (channelMul A C) p=r then
        (Fintype.card (PhysicalNormalizerChannel W) : ℝ)⁻¹ else 0) := by simp_rw [hc]
    _=_ := Equiv.sum_comp (channelLeftEquiv A) (fun C : PhysicalNormalizerChannel W=>
      if singleAction C p=r then (Fintype.card (PhysicalNormalizerChannel W) : ℝ)⁻¹ else 0)

theorem singleLaw_mass (p q : NonzeroLabel W) :
    (singleLaw p).mass q=(Fintype.card (NonzeroLabel W) : ℝ)⁻¹ := by
  letI : Nonempty (NonzeroLabel W) := ⟨p⟩
  have h := (singleLaw p).total
  have he (r : NonzeroLabel W) : (singleLaw p).mass r=(singleLaw p).mass q := singleLaw_mass_equal p r q
  simp_rw [he] at h
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at h
  have hn : (Fintype.card (NonzeroLabel W) : ℝ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  rw [←one_div]
  apply (eq_div_iff hn).2
  simpa only [mul_comm] using h

theorem nonzero_label_card : Fintype.card (NonzeroLabel W)=4^Fintype.card W-1 := by
  change Fintype.card {v : BinaryLabel W // v≠0}=4^Fintype.card W-1
  have h : Fintype.card {v : BinaryLabel W // v≠0}=Fintype.card (BinaryLabel W)-1 := by
    simpa only [Fintype.card_subtype_eq] using
      Fintype.card_subtype_compl (fun v : BinaryLabel W=>v=0)
  rw [h,binary_label_card]

def singleSupportedEquiv (B : Finset W) :
    {p : NonzeroLabel W // p.val∈supportedOn B} ≃
      {v : BinaryLabel W // v≠0 ∧ v∈supportedOn B} where
  toFun p := ⟨p.val.val,p.val.property,p.property⟩
  invFun p := ⟨⟨p.val,p.property.1⟩,p.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Exact support incidence of ONE actual nonzero input under the actual
uniform physical channel law, including a genuine one-wire carrier. -/
theorem actual_single_support_probability (p : NonzeroLabel W) (B : Finset W) :
    eventMass (uniformChannelLaw (W:=W)) (fun C=>labelImage C p.val∈supportedOn B)=
      ((4^B.card-1 : ℕ) : ℝ)/((4^Fintype.card W-1 : ℕ) : ℝ) := by
  have he : eventMass (uniformChannelLaw (W:=W)) (fun C=>labelImage C p.val∈supportedOn B)=
      eventMass (singleLaw p) (fun q : NonzeroLabel W=>q.val∈supportedOn B) :=
    (eventMass_push uniformChannelLaw (fun C=>singleAction C p)
      (fun q : NonzeroLabel W=>q.val∈supportedOn B)).symm
  rw [he,eventMass_constant _ _ _ (singleLaw_mass p)]
  have hc : (Fintype.card {q : NonzeroLabel W // q.val∈supportedOn B} : ℝ)=
      ((4^B.card-1 : ℕ) : ℝ) := by
    have h := (Fintype.card_congr (singleSupportedEquiv B)).trans (nonzero_supported_card B)
    exact_mod_cast h
  rw [nonzero_label_card]
  convert congrArg (fun x : ℝ=>x*(((4^Fintype.card W-1 : ℕ) : ℝ))⁻¹) hc using 1 <;> congr!

/-- Three actual unsigned noncentral labels at N=1, with no partner row. -/
theorem one_wire_single_mass (p q : NonzeroLabel (Fin 1)) : (singleLaw p).mass q=1/3 := by
  rw [singleLaw_mass,nonzero_label_card]
  norm_num

/-- At N=0 the nonzero carrier is EMPTY, rather than a probability carrier. -/
theorem empty_wire_nonzero_card [IsEmpty W] : Fintype.card (NonzeroLabel W)=0 := by
  rw [nonzero_label_card]
  simp

#print axioms singleAction_mul
#print axioms actual_single_action_transitive
#print axioms singleLaw_mass
#print axioms nonzero_label_card
#print axioms actual_single_support_probability
#print axioms one_wire_single_mass
#print axioms empty_wire_nonzero_card
end SixBirdsBH.Limits.RecoveryFailure
