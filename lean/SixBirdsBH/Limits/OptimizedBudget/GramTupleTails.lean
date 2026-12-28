import SixBirdsBH.Limits.OptimizedBudget.GramTupleCompletion
import SixBirdsBH.Limits.OptimizedBudget.TupleSupport
import SixBirdsBH.Limits.RecoveryFailure.Static

/-! Actual SAME-channel conditioning bounds for the two original Gram types.
The density factor is derived from the independent prescribed-Gram count.
The full row-tuple law is only an auxiliary finite counting law; physical
row independence, source success, and original-prefix returns are not assumed. -/
noncomputable section
open scoped BigOperators
namespace SixBirdsBH.Limits.OptimizedBudget
attribute [local instance] Classical.propDecidable
open SixBirdsBH.Evaporation SixBirdsBH.Decoding.PartialCut
open SixBirdsBH.Evaporation.UniformNormalizerChannels
open SixBirdsBH.Limits.EarlyClassical SixBirdsBH.Limits.RecoveryFailure
variable {W : Type*} [Fintype W] [DecidableEq W]

private theorem subtype_full_event_bound {T : Type*} [Fintype T] [Nonempty T]
    (P : T→Prop) [sFintype : Fintype {t : T // P t}] (hsub : Nonempty {t : T // P t})
    (law : FiniteLaw {t : T // P t})
    (hmass : ∀t,law.mass t=(Fintype.card {t : T // P t} : ℝ)⁻¹) (Q : T→Prop) :
    eventMass law (fun t=>Q t.val) ≤
      (Fintype.card T : ℝ)/(Fintype.card {t : T // P t} : ℝ)*
        eventMass (FiniteLaw.uniform T) Q := by
  letI : Nonempty {t : T // P t} := hsub
  let f : {t : {t : T // P t} // Q t.val} → {t : T // Q t} := fun t=>⟨t.val.val,t.property⟩
  have hf : Function.Injective f := by
    intro a b h
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun t : {t : T // Q t}=>t.val) h
  have hc : (Fintype.card {t : {t : T // P t} // Q t.val} : ℝ) ≤
      (Fintype.card {t : T // Q t} : ℝ) := by exact_mod_cast Fintype.card_le_of_injective f hf
  have hT : (Fintype.card T : ℝ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  have hP : (Fintype.card {t : T // P t} : ℝ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  rw [eventMass_constant law _ _ hmass,
    eventMass_constant (FiniteLaw.uniform T) Q ((Fintype.card T : ℝ)⁻¹) (fun _=>rfl)]
  calc
    _ ≤ (Fintype.card {t : T // Q t} : ℝ)*(Fintype.card {t : T // P t} : ℝ)⁻¹ :=
      mul_le_mul_of_nonneg_right hc (inv_nonneg.mpr (Nat.cast_nonneg _))
    _ = _ := by field_simp [hT,hP] <;> ring

/-- An input tuple itself earns alternating Gram data and nonempty carrier.
No count or positive-density field is supplied to this exact ratio bound. -/
theorem gram_tuple_conditioning_cost {ell : ℕ} {G : Fin ell→Fin ell→ZMod 2}
    (p : GramTuple W ell G) (hN : ell≤Fintype.card W) :
    (Fintype.card (TupleSupport.RowTuple W ell) : ℝ)/
      (Fintype.card (GramTuple W ell G) : ℝ) ≤ (2 : ℝ)^(ell*(ell+1)/2) := by
  letI : Nonempty (GramTuple W ell G) := ⟨p⟩
  have hG : AlternatingGram G := by
    constructor
    · intro i
      exact (p.property.2 i i).symm.trans (pairing_self (p.val i))
    · intro i j
      exact (p.property.2 i j).symm.trans ((pairing_symm (p.val i) (p.val j)).trans (p.property.2 j i))
  have hc := gram_tuple_card_lower ell G hG hN
  have hcR : (((4^Fintype.card W)^ell : ℕ) : ℝ) ≤
      (2 : ℝ)^(ell*(ell+1)/2)*(Fintype.card (GramTuple W ell G) : ℝ) := by exact_mod_cast hc
  have hp : (0 : ℝ)<Fintype.card (GramTuple W ell G) := by exact_mod_cast Fintype.card_pos
  apply (div_le_iff₀ hp).mpr
  simpa only [TupleSupport.row_tuple_card] using hcR

/-- Arbitrary events of the ACTUAL original isotropic image tuple. -/
theorem isotropic_tuple_event_le_full (m : ℕ) (sites : Fin m ↪ W)
    (p : GramTuple W m (isotropicGram m)) (hN : m≤Fintype.card W)
    (Q : TupleSupport.RowTuple W m→Prop) :
    eventMass (uniformChannelLaw (W:=W)) (fun C=>Q (gramTupleAction C p).val) ≤
      (2 : ℝ)^(m*(m+1)/2)*eventMass (FiniteLaw.uniform (TupleSupport.RowTuple W m)) Q := by
  have he : eventMass (uniformChannelLaw (W:=W)) (fun C=>Q (gramTupleAction C p).val)=
      eventMass (gramTupleLaw p) (fun q=>Q q.val) :=
    (eventMass_push uniformChannelLaw (fun C=>gramTupleAction C p)
      (fun q : GramTuple W m (isotropicGram m)=>Q q.val)).symm
  rw [he]
  have hr := subtype_full_event_bound
    (sFintype:=(inferInstance : Fintype (GramTuple W m (isotropicGram m))))
    (P:=fun rows : TupleSupport.RowTuple W m=>LinearIndependent (ZMod 2) rows ∧
      ∀i j,labelPairing (rows i) (rows j)=isotropicGram m i j)
    ⟨p⟩ (gramTupleLaw p) (isotropic_tuple_law_mass m sites p) Q
  exact hr.trans (mul_le_mul_of_nonneg_right (gram_tuple_conditioning_cost p hN)
    (event_mass_nonneg _ _))

/-- One physical channel acts on ALL 2m original coherent rows. -/
theorem hyperbolic_tuple_event_le_full (m : ℕ) (sites : Fin m ↪ W)
    (p : GramTuple W (2*m) (hyperbolicGram m)) (hN : 2*m≤Fintype.card W)
    (Q : TupleSupport.RowTuple W (2*m)→Prop) :
    eventMass (uniformChannelLaw (W:=W)) (fun C=>Q (gramTupleAction C p).val) ≤
      (2 : ℝ)^((2*m)*(2*m+1)/2)*
        eventMass (FiniteLaw.uniform (TupleSupport.RowTuple W (2*m))) Q := by
  have he : eventMass (uniformChannelLaw (W:=W)) (fun C=>Q (gramTupleAction C p).val)=
      eventMass (gramTupleLaw p) (fun q=>Q q.val) :=
    (eventMass_push uniformChannelLaw (fun C=>gramTupleAction C p)
      (fun q : GramTuple W (2*m) (hyperbolicGram m)=>Q q.val)).symm
  rw [he]
  have hr := subtype_full_event_bound
    (sFintype:=(inferInstance : Fintype (GramTuple W (2*m) (hyperbolicGram m))))
    (P:=fun rows : TupleSupport.RowTuple W (2*m)=>LinearIndependent (ZMod 2) rows ∧
      ∀i j,labelPairing (rows i) (rows j)=hyperbolicGram m i j)
    ⟨p⟩ (gramTupleLaw p) (hyperbolic_tuple_law_mass m sites p) Q
  exact hr.trans (mul_le_mul_of_nonneg_right (gram_tuple_conditioning_cost p hN)
    (event_mass_nonneg _ _))

theorem isotropic_tuple_support_tail (m : ℕ) (sites : Fin m ↪ W)
    (p : GramTuple W m (isotropicGram m)) (hN : m≤Fintype.card W)
    (I : Finset W) (epsilon : ℝ) (hepsilon : 0<epsilon) :
    eventMass (uniformChannelLaw (W:=W)) (fun C=>
      epsilon≤|((TupleSupport.unionSupport m I (gramTupleAction C p).val).card : ℝ)-
        (I.card : ℝ)*((4 : ℝ)^m-1)/(4 : ℝ)^m|) ≤
      (2 : ℝ)^(m*(m+1)/2)*
        (((I.card : ℝ)*((4 : ℝ)^m-1)/((4 : ℝ)^m)^2)/epsilon^2) := by
  have h := isotropic_tuple_event_le_full m sites p hN (fun rows=>
    epsilon≤|((TupleSupport.unionSupport m I rows).card : ℝ)-
      (I.card : ℝ)*((4 : ℝ)^m-1)/(4 : ℝ)^m|)
  exact h.trans (mul_le_mul_of_nonneg_left (TupleSupport.full_support_tail m I epsilon hepsilon)
    (by positivity))

theorem hyperbolic_tuple_support_tail (m : ℕ) (sites : Fin m ↪ W)
    (p : GramTuple W (2*m) (hyperbolicGram m)) (hN : 2*m≤Fintype.card W)
    (I : Finset W) (epsilon : ℝ) (hepsilon : 0<epsilon) :
    eventMass (uniformChannelLaw (W:=W)) (fun C=>
      epsilon≤|((TupleSupport.unionSupport (2*m) I (gramTupleAction C p).val).card : ℝ)-
        (I.card : ℝ)*((4 : ℝ)^(2*m)-1)/(4 : ℝ)^(2*m)|) ≤
      (2 : ℝ)^((2*m)*(2*m+1)/2)*
        (((I.card : ℝ)*((4 : ℝ)^(2*m)-1)/((4 : ℝ)^(2*m))^2)/epsilon^2) := by
  have h := hyperbolic_tuple_event_le_full m sites p hN (fun rows=>
    epsilon≤|((TupleSupport.unionSupport (2*m) I rows).card : ℝ)-
      (I.card : ℝ)*((4 : ℝ)^(2*m)-1)/(4 : ℝ)^(2*m)|)
  exact h.trans (mul_le_mul_of_nonneg_left (TupleSupport.full_support_tail (2*m) I epsilon hepsilon)
    (by positivity))

theorem full_tuple_ball_probability (ell : ℕ) (I : Finset W) (b : ℕ) :
    eventMass (FiniteLaw.uniform (TupleSupport.RowTuple W ell))
      (fun rows=>rows∈TupleSupport.ball ell I b) =
      ((TupleSupport.ball ell I b).card : ℝ)/(((4^Fintype.card W)^ell : ℕ) : ℝ) := by
  rw [eventMass_constant _ _ _ (fun _=>rfl)]
  have hc : Fintype.card {rows : TupleSupport.RowTuple W ell // rows∈TupleSupport.ball ell I b}=
      (TupleSupport.ball ell I b).card := Fintype.card_coe _
  have hcN : Nat.card {rows : TupleSupport.RowTuple W ell // rows∈TupleSupport.ball ell I b}=
      (TupleSupport.ball ell I b).card := by
    simpa only [Nat.card_eq_fintype_card] using hc
  have hfull : Nat.card (TupleSupport.RowTuple W ell)=(4^Fintype.card W)^ell := by
    simpa only [Nat.card_eq_fintype_card] using TupleSupport.row_tuple_card (W:=W) ell
  simp only [←Nat.card_eq_fintype_card,hcN,hfull,div_eq_mul_inv]
  <;> rfl

theorem isotropic_tuple_ball_probability (m : ℕ) (sites : Fin m ↪ W)
    (p : GramTuple W m (isotropicGram m)) (hN : m≤Fintype.card W) (I : Finset W) (b : ℕ) :
    eventMass (uniformChannelLaw (W:=W))
      (fun C=>(TupleSupport.unionSupport m I (gramTupleAction C p).val).card≤b) ≤
      (2 : ℝ)^(m*(m+1)/2)*((TupleSupport.ball m I b).card : ℝ)/
        (((4^Fintype.card W)^m : ℕ) : ℝ) := by
  have h := isotropic_tuple_event_le_full m sites p hN (fun rows=>rows∈TupleSupport.ball m I b)
  rw [full_tuple_ball_probability] at h
  have he (rows : TupleSupport.RowTuple W m) : rows∈TupleSupport.ball m I b ↔
      (TupleSupport.unionSupport m I rows).card≤b := by simp [TupleSupport.ball]
  simpa only [he,mul_div_assoc] using h

theorem hyperbolic_tuple_ball_probability (m : ℕ) (sites : Fin m ↪ W)
    (p : GramTuple W (2*m) (hyperbolicGram m)) (hN : 2*m≤Fintype.card W) (I : Finset W) (b : ℕ) :
    eventMass (uniformChannelLaw (W:=W))
      (fun C=>(TupleSupport.unionSupport (2*m) I (gramTupleAction C p).val).card≤b) ≤
      (2 : ℝ)^((2*m)*(2*m+1)/2)*((TupleSupport.ball (2*m) I b).card : ℝ)/
        (((4^Fintype.card W)^(2*m) : ℕ) : ℝ) := by
  have h := hyperbolic_tuple_event_le_full m sites p hN (fun rows=>rows∈TupleSupport.ball (2*m) I b)
  rw [full_tuple_ball_probability] at h
  have he (rows : TupleSupport.RowTuple W (2*m)) : rows∈TupleSupport.ball (2*m) I b ↔
      (TupleSupport.unionSupport (2*m) I rows).card≤b := by simp [TupleSupport.ball]
  simpa only [he,mul_div_assoc] using h

end SixBirdsBH.Limits.OptimizedBudget
