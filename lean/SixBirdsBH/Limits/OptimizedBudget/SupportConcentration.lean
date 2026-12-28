import SixBirdsBH.Foundation.ClockLaw
import SixBirdsBH.Limits.EarlyClassical.Second
import SixBirdsBH.Limits.OptimizedBudget.PairBall
import Mathlib.Logic.Equiv.Prod

/-! Finite FULL-carrier support concentration. Coordinate moments are earned
by splitting the actual function carrier at one or two distinct sites. The
Pauli and ordered-pair conclusions use explicit coordinate equivalences.
No conditioning to nonzero labels or anticommuting pairs, no optimized-budget
or asymptotic conclusion, and no physical-channel independence is asserted. -/
noncomputable section
open scoped BigOperators
namespace SixBirdsBH.Limits.OptimizedBudget.SupportConcentration
attribute [local instance] Classical.propDecidable
open SixBirdsBH.Evaporation SixBirdsBH.Decoding.PartialCut
open SixBirdsBH.Limits.EarlyClassical
variable {W A : Type*} [Fintype W] [DecidableEq W]
  [Fintype A] [DecidableEq A] [Nonempty A]

/-- The actual number of occupied sites in I, viewed as a real random variable. -/
def supportCount (zero : A) (I : Finset W) (f : W → A) : ℝ :=
  eventCount (fun f (w : I) => f w.val ≠ zero) f

private theorem supportCount_card (zero : A) (I : Finset W) (f : W → A) :
    supportCount zero I f = ((I.filter (fun w => f w ≠ zero)).card : ℝ) := by
  unfold supportCount eventCount
  dsimp only
  calc
    _ = ∑ i : I, (if f i.val≠zero then (1 : ℝ) else 0) := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : f i.val=zero <;> simp [h]
    _ = ∑ w ∈ I, (if f w≠zero then (1 : ℝ) else 0) :=
      Finset.sum_coe_sort I (fun w : W=>if f w≠zero then (1 : ℝ) else 0)
    _ = _ := by
      rw [Finset.card_filter,Nat.cast_sum]
      apply Finset.sum_congr rfl
      intro w _
      by_cases h : f w=zero <;> simp [h]

/-- Splitting at a site earns its average from the full finite carrier. -/
private theorem coordinate_average (w : W) (g : A → ℝ) :
    (∑ f : W → A, (FiniteLaw.uniform (W → A)).mass f * g (f w)) =
      (∑ a : A, g a) / (Fintype.card A : ℝ) := by
  let R := {v : W // v ≠ w} → A
  let e : (W → A) ≃ A × R := Equiv.funSplitAt w A
  have hc : Fintype.card (W → A) = Fintype.card A * Fintype.card R := by
    simpa only [Fintype.card_prod] using Fintype.card_congr e
  have hs : (∑ f : W → A, g (f w)) =
      (Fintype.card R : ℝ) * ∑ a : A, g a := by
    calc
      _ = ∑ p : A × R, g p.1 := e.sum_comp (fun p : A × R => g p.1)
      _ = _ := by
        simp only [Fintype.sum_prod_type,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
        rw [← Finset.mul_sum]
  have hq : (Fintype.card A : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hr : (Fintype.card R : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  change (∑ f : W → A, (Fintype.card (W → A) : ℝ)⁻¹ * g (f w)) = _
  rw [← Finset.mul_sum,hs,hc,Nat.cast_mul]
  field_simp [hq,hr]
  <;> ring

/-- A second split earns the two-site law; this is not an independence premise. -/
private theorem two_coordinate_average (i j : W) (hij : i ≠ j) (g h : A → ℝ) :
    (∑ f : W → A, (FiniteLaw.uniform (W → A)).mass f * (g (f i) * h (f j))) =
      ((∑ a : A, g a) / (Fintype.card A : ℝ)) *
        ((∑ a : A, h a) / (Fintype.card A : ℝ)) := by
  let V := {w : W // w ≠ i}
  let jj : V := ⟨j,Ne.symm hij⟩
  let R := {w : V // w ≠ jj} → A
  let e : (W → A) ≃ A × (V → A) := Equiv.funSplitAt i A
  have hcard1 : Fintype.card (W → A) = Fintype.card A * Fintype.card (V → A) := by
    simpa only [Fintype.card_prod] using Fintype.card_congr e
  have hcard2 : Fintype.card (V → A) = Fintype.card A * Fintype.card R := by
    simpa only [Fintype.card_prod] using Fintype.card_congr (Equiv.funSplitAt jj A)
  have hrest : (∑ f : V → A, h (f jj)) =
      (Fintype.card R : ℝ) * ∑ a : A, h a := by
    calc
      _ = ∑ p : A × R, h p.1 :=
        (Equiv.funSplitAt jj A).sum_comp (fun p : A × R => h p.1)
      _ = _ := by
        simp only [Fintype.sum_prod_type,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
        rw [← Finset.mul_sum]
  have hs : (∑ f : W → A, g (f i) * h (f j)) =
      (∑ a : A, g a) * ((Fintype.card R : ℝ) * ∑ a : A, h a) := by
    calc
      _ = ∑ p : A × (V → A), g p.1 * h (p.2 jj) :=
        e.sum_comp (fun p : A × (V → A) => g p.1 * h (p.2 jj))
      _ = _ := by
        simp only [Fintype.sum_prod_type]
        simp_rw [← Finset.mul_sum,hrest]
        rw [← Finset.sum_mul]
  have hq : (Fintype.card A : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hr : (Fintype.card R : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  change (∑ f : W → A, (Fintype.card (W → A) : ℝ)⁻¹ * (g (f i) * h (f j))) = _
  rw [← Finset.mul_sum,hs,hcard1,hcard2,Nat.cast_mul,Nat.cast_mul]
  field_simp [hq,hr]
  <;> ring

private theorem occupied_letter_sum (zero : A) :
    (∑ a : A, if a ≠ zero then (1 : ℝ) else 0) = (Fintype.card A : ℝ)-1 := by
  have he (a : A) : (if a ≠ zero then (1 : ℝ) else 0) =
      1 - (if a = zero then 1 else 0) := by by_cases h : a = zero <;> simp [h]
  simp_rw [he,Finset.sum_sub_distrib]
  simp

private theorem coordinate_probability (zero : A) (w : W) :
    eventMass (FiniteLaw.uniform (W → A)) (fun f => f w ≠ zero) =
      ((Fintype.card A : ℝ)-1)/(Fintype.card A : ℝ) := by
  have h := coordinate_average w (fun a => if a ≠ zero then (1 : ℝ) else 0)
  rw [occupied_letter_sum] at h
  calc
    _ = ∑ f : W → A, (FiniteLaw.uniform (W → A)).mass f *
        (if f w ≠ zero then (1 : ℝ) else 0) := by
      unfold eventMass
      apply Finset.sum_congr rfl
      intro f _
      by_cases hf : f w=zero <;> simp [hf]
    _ = _ := h

private theorem two_coordinate_probability (zero : A) (i j : W) (hij : i ≠ j) :
    eventMass (FiniteLaw.uniform (W → A)) (fun f => f i ≠ zero ∧ f j ≠ zero) =
      (((Fintype.card A : ℝ)-1)/(Fintype.card A : ℝ))^2 := by
  have h := two_coordinate_average i j hij
    (fun a => if a ≠ zero then (1 : ℝ) else 0)
    (fun a => if a ≠ zero then (1 : ℝ) else 0)
  rw [occupied_letter_sum,← pow_two] at h
  have he (f : W → A) : (if f i ≠ zero then (1 : ℝ) else 0) *
      (if f j ≠ zero then 1 else 0) = if f i ≠ zero ∧ f j ≠ zero then 1 else 0 := by
    by_cases hi : f i = zero <;> by_cases hj : f j = zero <;> simp [hi,hj]
  simp_rw [he] at h
  calc
    _ = ∑ f : W → A, (FiniteLaw.uniform (W → A)).mass f *
        (if f i ≠ zero ∧ f j ≠ zero then (1 : ℝ) else 0) := by
      unfold eventMass
      apply Finset.sum_congr rfl
      intro f _
      by_cases hi : f i=zero <;> by_cases hj : f j=zero <;> simp [hi,hj]
    _ = _ := h

/-- Exact mean on the full uniform function carrier, including q=1 and I=empty. -/
theorem support_mean (zero : A) (I : Finset W) :
    (∑ f : W → A, (FiniteLaw.uniform (W → A)).mass f * supportCount zero I f) =
      (I.card : ℝ) * ((Fintype.card A : ℝ)-1) / (Fintype.card A : ℝ) := by
  have h := eventCount_mean (FiniteLaw.uniform (W → A))
    (fun f (w : I) => f w.val ≠ zero)
    (((Fintype.card A : ℝ)-1)/(Fintype.card A : ℝ))
    (fun w => coordinate_probability zero w.val)
  simpa only [supportCount,Fintype.card_coe,mul_div_assoc] using h

private theorem support_second (zero : A) (I : Finset W) :
    (∑ f : W → A, (FiniteLaw.uniform (W → A)).mass f * (supportCount zero I f)^2) =
      (I.card : ℝ) * (((Fintype.card A : ℝ)-1)/(Fintype.card A : ℝ)) +
      (I.card : ℝ)*((I.card : ℝ)-1)*
        ((((Fintype.card A : ℝ)-1)/(Fintype.card A : ℝ))^2) := by
  have h := eventCount_second (FiniteLaw.uniform (W → A))
    (fun f (w : I) => f w.val ≠ zero)
    (((Fintype.card A : ℝ)-1)/(Fintype.card A : ℝ))
    ((((Fintype.card A : ℝ)-1)/(Fintype.card A : ℝ))^2)
    (fun w => coordinate_probability zero w.val)
    (fun i j hij => two_coordinate_probability zero i.val j.val
      (fun h => hij (Subtype.ext h)))
  simpa only [supportCount,Fintype.card_coe] using h

/-- Exact centered-square expectation, derived from the earned two-site counts. -/
theorem support_centered_square (zero : A) (I : Finset W) :
    (∑ f : W → A, (FiniteLaw.uniform (W → A)).mass f *
      (supportCount zero I f - (I.card : ℝ)*((Fintype.card A : ℝ)-1)/(Fintype.card A : ℝ))^2) =
      (I.card : ℝ)*((Fintype.card A : ℝ)-1)/(Fintype.card A : ℝ)^2 := by
  let law := FiniteLaw.uniform (W → A)
  let m : ℝ := (I.card : ℝ)*((Fintype.card A : ℝ)-1)/(Fintype.card A : ℝ)
  have hmean : (∑ f : W → A, law.mass f * supportCount zero I f) = m := support_mean zero I
  have heach (f : W → A) : law.mass f * (supportCount zero I f-m)^2 =
      law.mass f*(supportCount zero I f)^2 -
        2*m*(law.mass f*supportCount zero I f) + m^2*law.mass f := by ring
  have hv : (∑ f : W → A, law.mass f*(supportCount zero I f-m)^2) =
      (∑ f : W → A, law.mass f*(supportCount zero I f)^2)-m^2 := by
    simp_rw [heach,Finset.sum_add_distrib,Finset.sum_sub_distrib]
    rw [← Finset.mul_sum,← Finset.mul_sum,hmean,law.total]
    ring
  change (∑ f : W → A, law.mass f*(supportCount zero I f-m)^2) = _
  rw [hv]
  change (∑ f : W → A, (FiniteLaw.uniform (W → A)).mass f*(supportCount zero I f)^2)-m^2 = _
  rw [support_second]
  have hq : (Fintype.card A : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  dsimp only [m]
  field_simp [hq]
  <;> ring

/-- Finite Chebyshev on the full carrier. epsilon is any positive real radius. -/
theorem support_tail (zero : A) (I : Finset W) (epsilon : ℝ) (hepsilon : 0 < epsilon) :
    eventMass (FiniteLaw.uniform (W → A)) (fun f =>
      epsilon ≤ |supportCount zero I f -
        (I.card : ℝ)*((Fintype.card A : ℝ)-1)/(Fintype.card A : ℝ)|) ≤
      ((I.card : ℝ)*((Fintype.card A : ℝ)-1)/(Fintype.card A : ℝ)^2) / epsilon^2 := by
  let law := FiniteLaw.uniform (W → A)
  let m : ℝ := (I.card : ℝ)*((Fintype.card A : ℝ)-1)/(Fintype.card A : ℝ)
  have hpoint (f : W → A) :
      (if epsilon ≤ |supportCount zero I f-m| then law.mass f else 0)*epsilon^2 ≤
        law.mass f*(supportCount zero I f-m)^2 := by
    by_cases h : epsilon ≤ |supportCount zero I f-m|
    · rw [if_pos h]
      have hs : epsilon^2 ≤ (supportCount zero I f-m)^2 := by
        simpa only [sq_abs] using
          (sq_le_sq₀ hepsilon.le (abs_nonneg (supportCount zero I f-m))).mpr h
      exact mul_le_mul_of_nonneg_left hs (law.nonneg f)
    · rw [if_neg h,zero_mul]
      exact mul_nonneg (law.nonneg f) (sq_nonneg _)
  have hsum := Finset.sum_le_sum (fun f (_ : f ∈ Finset.univ) => hpoint f)
  rw [← Finset.sum_mul] at hsum
  change eventMass law (fun f => epsilon ≤ |supportCount zero I f-m|)*epsilon^2 ≤ _ at hsum
  have hv := support_centered_square zero I
  change (∑ f : W → A, law.mass f*(supportCount zero I f-m)^2) = _ at hv
  rw [hv] at hsum
  exact (le_div_iff₀ (sq_pos_of_pos hepsilon)).mpr hsum

private theorem uniform_average_equiv {T U : Type*} [Fintype T] [Fintype U]
    [Nonempty T] [Nonempty U] (e : T ≃ U) (g : U → ℝ) :
    (∑ t : T, (FiniteLaw.uniform T).mass t * g (e t)) =
      ∑ u : U, (FiniteLaw.uniform U).mass u * g u := by
  change (∑ t : T, (Fintype.card T : ℝ)⁻¹*g (e t)) =
    ∑ u : U, (Fintype.card U : ℝ)⁻¹*g u
  rw [Fintype.card_congr e]
  exact e.sum_comp (fun u => (Fintype.card U : ℝ)⁻¹*g u)

private theorem uniform_event_equiv {T U : Type*} [Fintype T] [Fintype U]
    [Nonempty T] [Nonempty U] (e : T ≃ U) (P : U → Prop) :
    eventMass (FiniteLaw.uniform T) (fun t => P (e t)) =
      eventMass (FiniteLaw.uniform U) P := by
  unfold eventMass
  change (∑ t : T, if P (e t) then (Fintype.card T : ℝ)⁻¹ else 0) =
    ∑ u : U, if P u then (Fintype.card U : ℝ)⁻¹ else 0
  rw [Fintype.card_congr e]
  exact e.sum_comp (fun u => if P u then (Fintype.card U : ℝ)⁻¹ else 0)

private abbrev Local4 := ZMod 2 × ZMod 2
private abbrev Local16 := Local4 × Local4

private def pauliCoordinates : BinaryLabel W ≃ (W → Local4) where
  toFun v w := (v.1 w,v.2 w)
  invFun f := (fun w => (f w).1,fun w => (f w).2)
  left_inv v := by cases v; rfl
  right_inv f := by funext w; exact Prod.eta _

private def pairCoordinates : PairBall.PairLabel W ≃ (W → Local16) where
  toFun v w := ((v.1.1 w,v.1.2 w),(v.2.1 w,v.2.2 w))
  invFun f := ((fun w => (f w).1.1,fun w => (f w).1.2),
    (fun w => (f w).2.1,fun w => (f w).2.2))
  left_inv v := by rcases v with ⟨⟨a,b⟩,⟨c,d⟩⟩; rfl
  right_inv f := by funext w; rfl

private theorem pauli_support_chart (I : Finset W) (v : BinaryLabel W) :
    supportCount (0 : Local4) I (pauliCoordinates v) = (interiorSupport I v).card := by
  rw [supportCount_card]
  apply congrArg (fun S : Finset W=>(S.card : ℝ))
  ext w
  simp [pauliCoordinates,interiorSupport,Prod.mk.injEq,not_and_or] <;> tauto

private theorem pair_support_chart (I : Finset W) (v : PairBall.PairLabel W) :
    supportCount (0 : Local16) I (pairCoordinates v) = (PairBall.unionSupport I v).card := by
  rw [supportCount_card]
  apply congrArg (fun S : Finset W=>(S.card : ℝ))
  ext w
  simp only [Finset.mem_filter,PairBall.unionSupport,Finset.mem_union,interiorSupport]
  simp [pairCoordinates,Prod.mk.injEq,not_and_or] <;> tauto

/-- FULL Pauli labels: both X/Z coordinates at every wire are uniformly counted. -/
theorem pauli_support_moments (I : Finset W) :
    (∑ v : BinaryLabel W, (FiniteLaw.uniform (BinaryLabel W)).mass v *
      (interiorSupport I v).card) = (I.card : ℝ)*3/4 ∧
    (∑ v : BinaryLabel W, (FiniteLaw.uniform (BinaryLabel W)).mass v *
      ((interiorSupport I v).card - (I.card : ℝ)*3/4)^2) = (I.card : ℝ)*3/16 := by
  have hm := uniform_average_equiv (pauliCoordinates (W:=W))
    (fun f => supportCount (0 : Local4) I f)
  have hv := uniform_average_equiv (pauliCoordinates (W:=W))
    (fun f => (supportCount (0 : Local4) I f-(I.card : ℝ)*3/4)^2)
  simp_rw [pauli_support_chart] at hm hv
  constructor
  · rw [hm]
    convert support_mean (0 : Local4) I using 1 <;> norm_num [Local4,Fintype.card_prod,ZMod.card]
  · rw [hv]
    convert support_centered_square (0 : Local4) I using 1 <;>
      norm_num [Local4,Fintype.card_prod,ZMod.card]

/-- FULL ordered label pairs: a site is occupied when ANY of its four bits is nonzero. -/
theorem pair_support_moments (I : Finset W) :
    (∑ v : PairBall.PairLabel W, (FiniteLaw.uniform (PairBall.PairLabel W)).mass v *
      (PairBall.unionSupport I v).card) = (I.card : ℝ)*15/16 ∧
    (∑ v : PairBall.PairLabel W, (FiniteLaw.uniform (PairBall.PairLabel W)).mass v *
      ((PairBall.unionSupport I v).card - (I.card : ℝ)*15/16)^2) =
        (I.card : ℝ)*15/256 := by
  have hm := uniform_average_equiv (pairCoordinates (W:=W))
    (fun f => supportCount (0 : Local16) I f)
  have hv := uniform_average_equiv (pairCoordinates (W:=W))
    (fun f => (supportCount (0 : Local16) I f-(I.card : ℝ)*15/16)^2)
  simp_rw [pair_support_chart] at hm hv
  constructor
  · rw [hm]
    convert support_mean (0 : Local16) I using 1 <;>
      norm_num [Local16,Local4,Fintype.card_prod,ZMod.card]
  · rw [hv]
    convert support_centered_square (0 : Local16) I using 1 <;>
      norm_num [Local16,Local4,Fintype.card_prod,ZMod.card]

theorem pauli_support_tail (I : Finset W) (epsilon : ℝ) (hepsilon : 0 < epsilon) :
    eventMass (FiniteLaw.uniform (BinaryLabel W)) (fun v =>
      epsilon ≤ |(interiorSupport I v).card-(I.card : ℝ)*3/4|) ≤
        ((I.card : ℝ)*3/16)/epsilon^2 := by
  have he := uniform_event_equiv (pauliCoordinates (W:=W))
    (fun f => epsilon ≤ |supportCount (0 : Local4) I f-(I.card : ℝ)*3/4|)
  simp_rw [pauli_support_chart] at he
  rw [he]
  convert support_tail (0 : Local4) I epsilon hepsilon using 1 <;>
    norm_num [Local4,Fintype.card_prod,ZMod.card]

theorem pair_support_tail (I : Finset W) (epsilon : ℝ) (hepsilon : 0 < epsilon) :
    eventMass (FiniteLaw.uniform (PairBall.PairLabel W)) (fun v =>
      epsilon ≤ |(PairBall.unionSupport I v).card-(I.card : ℝ)*15/16|) ≤
        ((I.card : ℝ)*15/256)/epsilon^2 := by
  have he := uniform_event_equiv (pairCoordinates (W:=W))
    (fun f => epsilon ≤ |supportCount (0 : Local16) I f-(I.card : ℝ)*15/16|)
  simp_rw [pair_support_chart] at he
  rw [he]
  convert support_tail (0 : Local16) I epsilon hepsilon using 1 <;>
    norm_num [Local16,Local4,Fintype.card_prod,ZMod.card]

end SixBirdsBH.Limits.OptimizedBudget.SupportConcentration
