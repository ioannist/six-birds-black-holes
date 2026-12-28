import SixBirdsBH.Limits.OptimizedBudget.TupleSupport
import SixBirdsBH.Limits.OptimizedBudget.BinomialEntropy

/-! Exact finite full-tuple support balls in their ACTUAL 4^ell-letter chart.
Every support fiber is a product of local choices. Zero and all Gram types
remain in this upper carrier; no independent physical row law is asserted.
Entropy is in nats. The entropy estimate explicitly requires ell>0, while
the exact cardinality includes ell=0 and arbitrary radius. -/
noncomputable section
open scoped BigOperators
namespace SixBirdsBH.Limits.OptimizedBudget.TupleBallEntropy
attribute [local instance] Classical.propDecidable
open SixBirdsBH.Evaporation SixBirdsBH.Decoding.PartialCut
open TupleSupport
variable {W : Type*} [Fintype W] [DecidableEq W]

private def Allowed (ell : ℕ) (I S : Finset W) (w : W) (v : Letter ell) : Prop :=
  (w∈S → v≠0) ∧ (w∈I → w∉S → v=0)

private theorem support_mem (ell : ℕ) (I : Finset W) (rows : RowTuple W ell) (w : W) :
    w∈unionSupport ell I rows ↔ w∈I ∧ coordinates ell rows w≠0 := by
  simp only [unionSupport,Finset.mem_filter]

private theorem support_eq_iff_allowed (ell : ℕ) (I S : Finset W) (hSI : S⊆I)
    (rows : RowTuple W ell) :
    unionSupport ell I rows=S ↔ ∀w,Allowed ell I S w (coordinates ell rows w) := by
  constructor
  · intro he w
    constructor
    · intro hw
      exact ((support_mem ell I rows w).mp (he.symm ▸ hw)).2
    · intro hwI hwS
      by_contra hn
      exact hwS (he ▸ (support_mem ell I rows w).mpr ⟨hwI,hn⟩)
  · intro h
    ext w
    rw [support_mem]
    constructor
    · rintro ⟨hwI,hn⟩
      by_contra hwS
      exact hn ((h w).2 hwI hwS)
    · intro hwS
      exact ⟨hSI hwS,(h w).1 hwS⟩

private def supportFiberEquiv (ell : ℕ) (I S : Finset W) (hSI : S⊆I) :
    {rows : RowTuple W ell // unionSupport ell I rows=S} ≃
      ((w : W) → {v : Letter ell // Allowed ell I S w v}) :=
  ((coordinates (W:=W) ell).subtypeEquiv (support_eq_iff_allowed ell I S hSI)).trans
    Equiv.subtypePiEquivPi

private theorem local_nonzero_card (ell : ℕ) :
    Fintype.card {v : Letter ell // v≠0}=4^ell-1 := by
  have h := Fintype.card_subtype_compl (fun v : Letter ell=>v=0)
  simpa only [letter_card,Fintype.card_subtype_eq] using h

private theorem allowed_card (ell : ℕ) (I S : Finset W) (hSI : S⊆I) (w : W) :
    Fintype.card {v : Letter ell // Allowed ell I S w v}=
      if w∈I then (if w∈S then 4^ell-1 else 1) else 4^ell := by
  by_cases hi : w∈I
  · by_cases hs : w∈S
    · simpa [Allowed,hi,hs] using local_nonzero_card ell
    · simp [Allowed,hi,hs]
  · have hs : w∉S := fun h=>hi (hSI h)
    simp [Allowed,hi,hs,letter_card]

private theorem exact_support_card (ell : ℕ) (I S : Finset W) (hSI : S⊆I) :
    Fintype.card {rows : RowTuple W ell // unionSupport ell I rows=S}=
      (4^ell)^(Iᶜ.card)*(4^ell-1)^S.card := by
  rw [Fintype.card_congr (supportFiberEquiv ell I S hSI),Fintype.card_pi]
  simp_rw [allowed_card ell I S hSI]
  have hI : Finset.univ.filter (fun w : W=>w∈I)=I := by ext w; simp
  have hIc : Finset.univ.filter (fun w : W=>w∉I)=Iᶜ := by ext w; simp
  have hS : I.filter (fun w=>w∈S)=S := by
    ext w
    simp only [Finset.mem_filter]
    exact ⟨And.right,fun hw=>⟨hSI hw,hw⟩⟩
  rw [Finset.prod_ite,hI,hIc,Finset.prod_ite,hS]
  simp [mul_comm]

private abbrev BoundedSupports (I : Finset W) (b : ℕ) :=
  {S : Finset W // S⊆I ∧ S.card≤b}

private def fullBallFiberEquiv (ell : ℕ) (I : Finset W) (b : ℕ) :
    (Σ S : BoundedSupports I b,{rows : RowTuple W ell // unionSupport ell I rows=S.val}) ≃
      {rows : RowTuple W ell // (unionSupport ell I rows).card≤b} :=
  Equiv.sigmaSubtypeFiberEquivSubtype (unionSupport ell I) (fun rows=>
    ⟨fun h=>⟨unionSupport_subset ell I rows,h⟩,fun h=>h.2⟩)

private theorem truncate_choose_sum (m b c : ℕ) :
    (∑ j ∈ Finset.range (m+1),if j≤b then m.choose j*c^j else 0)=
      ∑ j ∈ Finset.range (b+1),m.choose j*c^j := by
  by_cases hb : b ≤ m
  · have hs : Finset.range (b+1)⊆Finset.range (m+1) :=
      Finset.range_mono (Nat.succ_le_succ hb)
    calc
      _=∑ j ∈ Finset.range (b+1),if j≤b then m.choose j*c^j else 0 := by
        symm
        apply Finset.sum_subset hs
        intro j hj hjb
        have hn : ¬j≤b := by simpa only [Finset.mem_range,Nat.lt_succ_iff] using hjb
        simp [hn]
      _=_ := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [if_pos (Nat.le_of_lt_succ (Finset.mem_range.mp hj))]
  · have hm : m≤b := by omega
    have hs : Finset.range (m+1)⊆Finset.range (b+1) :=
      Finset.range_mono (Nat.succ_le_succ hm)
    calc
      _=∑ j ∈ Finset.range (m+1),m.choose j*c^j := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [if_pos ((Nat.le_of_lt_succ (Finset.mem_range.mp hj)).trans hm)]
      _=_ := by
        apply Finset.sum_subset hs
        intro j hj hjm
        have hlt : m<j := by simpa only [Finset.mem_range,Nat.lt_succ_iff,not_le] using hjm
        simp [Nat.choose_eq_zero_of_lt hlt]

private theorem bounded_support_sum (ell : ℕ) (I : Finset W) (b : ℕ) :
    (∑ S : BoundedSupports I b,(4^ell-1)^S.val.card)=
      ∑ j ∈ Finset.range (b+1),I.card.choose j*(4^ell-1)^j := by
  calc
    _=∑ S ∈ I.powerset.filter (fun S=>S.card≤b),(4^ell-1)^S.card :=
      (Finset.sum_subtype _ (fun S : Finset W=>by simp)
        (fun S : Finset W=>(4^ell-1)^S.card)).symm
    _=∑ S ∈ I.powerset,if S.card≤b then (4^ell-1)^S.card else 0 := by rw [Finset.sum_filter]
    _=∑ j ∈ Finset.range (I.card+1),I.card.choose j*
        (if j≤b then (4^ell-1)^j else 0) := by
      simpa only [nsmul_eq_mul] using (Finset.sum_powerset_apply_card (x:=I)
        (fun j=>if j≤b then (4^ell-1)^j else 0))
    _=_ := by
      simp_rw [mul_ite,mul_zero]
      exact truncate_choose_sum I.card b (4^ell-1)

/-- Exact full tuple ball, including the zero tuple and arbitrary Gram type.
This formula holds even at ell=0 and for radii larger than the interior. -/
theorem full_tuple_ball_card (ell : ℕ) (I : Finset W) (b : ℕ) :
    (TupleSupport.ball ell I b).card=(4^ell)^(Fintype.card W-I.card)*
      (∑ j ∈ Finset.range (b+1),I.card.choose j*(4^ell-1)^j) := by
  have he : Fintype.card {rows : RowTuple W ell // (unionSupport ell I rows).card≤b}=
      (4^ell)^(Fintype.card W-I.card)*
        (∑ j ∈ Finset.range (b+1),I.card.choose j*(4^ell-1)^j) := by
    rw [←Fintype.card_congr (fullBallFiberEquiv ell I b),Fintype.card_sigma]
    have hf (S : BoundedSupports I b) :
        Fintype.card {rows : RowTuple W ell // unionSupport ell I rows=S.val}=
          (4^ell)^(Iᶜ.card)*(4^ell-1)^S.val.card := exact_support_card ell I S.val S.property.1
    simp_rw [hf]
    rw [←Finset.mul_sum,bounded_support_sum,Finset.card_compl]
  simpa only [TupleSupport.ball,Fintype.card_subtype] using he

private def qaryPartialSum (q h b : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (b+1),h.choose j*(q-1)^j

private theorem qary_exp_identity (q h b : ℕ) (hq : 2≤q) (hh : 0<h) :
    Real.exp ((h : ℝ)*Real.qaryEntropy q ((b : ℝ)/h))=
      Real.exp ((h : ℝ)*Real.binEntropy ((b : ℝ)/h))*((q-1 : ℕ) : ℝ)^b := by
  have hn : (h : ℝ)≠0 := by exact_mod_cast Nat.ne_of_gt hh
  have hcast : ((q-1 : ℤ) : ℝ)=((q-1 : ℕ) : ℝ) := by
    rw [Int.cast_sub,Int.cast_natCast,Int.cast_one,Nat.cast_sub (by omega : 1≤q)] <;> norm_num
  have he : (h : ℝ)*Real.qaryEntropy q ((b : ℝ)/h)=
      (h : ℝ)*Real.binEntropy ((b : ℝ)/h)+(b : ℝ)*Real.log ((q-1 : ℕ) : ℝ) := by
    unfold Real.qaryEntropy
    rw [hcast]
    field_simp [hn]
    <;> ring
  rw [he,Real.exp_add,Real.exp_nat_mul (Real.log ((q-1 : ℕ) : ℝ)) b,
    Real.exp_log (by exact_mod_cast (show 0<q-1 by omega))]

private theorem weighted_layer_upper (q h b : ℕ) (hq : 2≤q) (hh : 0<h) (hb : b≤h) :
    ((h.choose b*(q-1)^b : ℕ) : ℝ)≤Real.exp ((h : ℝ)*Real.qaryEntropy q ((b : ℝ)/h)) := by
  have hc := (choose_entropy_bounds h b hh hb).2
  have hu := mul_le_mul_of_nonneg_right hc (by positivity : (0 : ℝ)≤((q-1 : ℕ) : ℝ)^b)
  rw [qary_exp_identity q h b hq hh]
  simpa only [Nat.cast_mul,Nat.cast_pow] using hu

private theorem qary_entropy_mono (q h j b : ℕ) (hq : 2≤q) (hh : 0<h) (hj : j≤b)
    (hfrac : (b : ℝ)/h≤1-1/(q : ℝ)) :
    Real.qaryEntropy q ((j : ℝ)/h)≤Real.qaryEntropy q ((b : ℝ)/h) := by
  have hr : (j : ℝ)/h≤(b : ℝ)/h :=
    div_le_div_of_nonneg_right (by exact_mod_cast hj) (Nat.cast_nonneg h)
  exact (Real.qaryEntropy_strictMonoOn (q:=q) hq).monotoneOn
    ⟨by positivity,hr.trans hfrac⟩ ⟨by positivity,hfrac⟩ hr

private theorem qary_partial_sum_upper (q h b : ℕ) (hq : 2≤q) (hh : 0<h) (hb : b≤h)
    (hfrac : (b : ℝ)/h≤1-1/(q : ℝ)) :
    (qaryPartialSum q h b : ℝ)≤
      (h+1)*Real.exp ((h : ℝ)*Real.qaryEntropy q ((b : ℝ)/h)) := by
  have hjbound (j : ℕ) (hj : j∈Finset.range (b+1)) :
      ((h.choose j*(q-1)^j : ℕ) : ℝ)≤Real.exp ((h : ℝ)*Real.qaryEntropy q ((b : ℝ)/h)) := by
    have hjb : j≤b := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    exact (weighted_layer_upper q h j hq hh (hjb.trans hb)).trans
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (qary_entropy_mono q h j b hq hh hjb hfrac) (Nat.cast_nonneg h)))
  calc
    (qaryPartialSum q h b : ℝ)=∑ j ∈ Finset.range (b+1),((h.choose j*(q-1)^j : ℕ) : ℝ) := by
      simp only [qaryPartialSum,Nat.cast_sum]
    _≤∑ _j ∈ Finset.range (b+1),Real.exp ((h : ℝ)*Real.qaryEntropy q ((b : ℝ)/h)) :=
      Finset.sum_le_sum hjbound
    _=(b+1)*Real.exp ((h : ℝ)*Real.qaryEntropy q ((b : ℝ)/h)) := by
      simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
    _≤(h+1)*Real.exp ((h : ℝ)*Real.qaryEntropy q ((b : ℝ)/h)) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_succ hb) (Real.exp_nonneg _)

/-- Full tuple count upper bound on the increasing qary branch. The physical
correction-tuple orbit is a separate return: this counts the entire carrier. -/
theorem tuple_ball_entropy_upper (ell : ℕ) (hell : 0<ell) (I : Finset W) (b : ℕ)
    (hh : 0<I.card) (hb : b≤I.card)
    (hfrac : (b : ℝ)/I.card≤1-1/(4 : ℝ)^ell) :
    ((TupleSupport.ball ell I b).card : ℝ)≤
      ((4 : ℝ)^ell)^(Fintype.card W-I.card)*(I.card+1)*
        Real.exp ((I.card : ℝ)*Real.qaryEntropy (4^ell) ((b : ℝ)/I.card)) := by
  have hq : 2≤(4 : ℕ)^ell := by
    have h4 : (4 : ℕ)≤4^ell := by
      simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 1≤(4 : ℕ)) (by omega : 1≤ell)
    omega
  have hs := qary_partial_sum_upper (4^ell) I.card b hq hh hb
    (by simpa only [Nat.cast_pow,Nat.cast_ofNat] using hfrac)
  rw [full_tuple_ball_card,Nat.cast_mul,Nat.cast_pow]
  have hu := mul_le_mul_of_nonneg_left hs
    (by positivity : (0 : ℝ)≤((4^ell : ℕ) : ℝ)^(Fintype.card W-I.card))
  convert hu using 1 <;> simp only [Nat.cast_pow,Nat.cast_ofNat,qaryPartialSum] <;> ring

end SixBirdsBH.Limits.OptimizedBudget.TupleBallEntropy
