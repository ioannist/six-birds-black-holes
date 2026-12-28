import SixBirdsBH.Limits.OptimizedBudget.GramTupleCard
import Mathlib.Analysis.SpecificLimits.Basic

/-! Sharp finite density bounds for independent tuples with their ACTUAL
prescribed alternating Gram matrix. Prefix/snoc is an exact equivalence;
next-row bounds use the earned pairing fiber and actual previous span.
The normalized density tends to one for fixed length, uniformly over the
choice of alternating Gram matrices. No count, rank, fiber or limit premise
is supplied. This file does not change GramTupleCard or any physical law. -/
noncomputable section
open scoped BigOperators Topology
open Filter
namespace SixBirdsBH.Limits.OptimizedBudget
attribute [local instance] Classical.propDecidable
open SixBirdsBH.Evaporation SixBirdsBH.Decoding.PartialCut
open SixBirdsBH.Limits.EarlyClassical
variable {W : Type*} [Fintype W] [DecidableEq W]

/-- The exact number of pairing equations accumulated along a tuple. -/
def gramTriangle (ell : ℕ) : ℕ := ∑ i ∈ Finset.range ell,i

/-- Integral lower product; no rational or negative natural powers. -/
def gramLowerProduct (q ell : ℕ) : ℕ :=
  ∏ i ∈ Finset.range ell,(q-2^(2*i))

theorem gramTriangle_eq (ell : ℕ) : gramTriangle ell=ell*(ell-1)/2 :=
  Finset.sum_range_id ell

private theorem gramTriangle_succ (ell : ℕ) :
    gramTriangle (ell+1)=gramTriangle ell+ell := by
  simp only [gramTriangle,Finset.sum_range_succ]

private def refinedSnoc {ell : ℕ} (G : Fin (ell+1) → Fin (ell+1) → ZMod 2)
    (hG : AlternatingGram G) :
    (Σ p : GramTuple W ell (prefixGram G),NextGramRow p.val (nextGramColumn G)) →
      GramTuple W (ell+1) G := fun s =>
  ⟨Fin.snoc s.1.val s.2.val,by
    constructor
    · exact linearIndependent_fin_snoc.mpr ⟨s.1.property.1,s.2.property.2⟩
    · intro i j
      cases i using Fin.lastCases with
      | last =>
        cases j using Fin.lastCases with
        | last => simpa only [Fin.snoc_last,pairing_self] using (hG.1 (Fin.last ell)).symm
        | cast j =>
          rw [Fin.snoc_last,Fin.snoc_castSucc,pairing_symm]
          exact (congrFun s.2.property.1 j).trans (hG.2 j.castSucc (Fin.last ell))
      | cast i =>
        cases j using Fin.lastCases with
        | last =>
          rw [Fin.snoc_castSucc,Fin.snoc_last]
          exact congrFun s.2.property.1 i
        | cast j =>
          rw [Fin.snoc_castSucc,Fin.snoc_castSucc]
          exact s.1.property.2 i j⟩

private theorem refinedSnoc_injective {ell : ℕ}
    (G : Fin (ell+1) → Fin (ell+1) → ZMod 2) (hG : AlternatingGram G) :
    Function.Injective (refinedSnoc (W:=W) G hG) := by
  rintro ⟨p,x⟩ ⟨q,y⟩ h
  have hrows := congrArg (fun t : GramTuple W (ell+1) G=>t.val) h
  have hpq : p=q := by
    apply Subtype.ext
    funext i
    simpa only [refinedSnoc,Fin.snoc_castSucc] using congrFun hrows i.castSucc
  cases hpq
  have hxy : x=y := by
    apply Subtype.ext
    simpa only [refinedSnoc,Fin.snoc_last] using congrFun hrows (Fin.last ell)
  cases hxy
  rfl

private theorem refinedSnoc_surjective {ell : ℕ}
    (G : Fin (ell+1) → Fin (ell+1) → ZMod 2) (hG : AlternatingGram G) :
    Function.Surjective (refinedSnoc (W:=W) G hG) := by
  intro q
  have hli := linearIndependent_fin_succ'.mp q.property.1
  let p : GramTuple W ell (prefixGram G) :=
    ⟨Fin.init q.val,hli.1,fun i j=>q.property.2 i.castSucc j.castSucc⟩
  let x : NextGramRow p.val (nextGramColumn G) :=
    ⟨q.val (Fin.last ell),by
      constructor
      · funext i
        exact q.property.2 i.castSucc (Fin.last ell)
      · exact hli.2⟩
  refine ⟨⟨p,x⟩,?_⟩
  apply Subtype.ext
  change Fin.snoc (Fin.init q.val) (q.val (Fin.last ell))=q.val
  exact Fin.snoc_init_self q.val

/-- Every original independent Gram tuple has exactly its own prefix and
last row. This is a bijection, not just the earlier lower-count injection. -/
def gram_tuple_snoc_equiv {ell : ℕ}
    (G : Fin (ell+1) → Fin (ell+1) → ZMod 2) (hG : AlternatingGram G) :
    (Σ p : GramTuple W ell (prefixGram G),NextGramRow p.val (nextGramColumn G)) ≃
      GramTuple W (ell+1) G :=
  Equiv.ofBijective (refinedSnoc G hG)
    ⟨refinedSnoc_injective G hG,refinedSnoc_surjective G hG⟩

private theorem refined_fiber_le_next_add_span {ell : ℕ}
    (rows : Fin ell → BinaryLabel W) (target : Fin ell → ZMod 2) :
    Fintype.card {x : BinaryLabel W // pairingMap rows x=target} ≤
      Fintype.card (NextGramRow rows target)+
        Fintype.card (Submodule.span (ZMod 2) (Set.range rows)) := by
  let P := Submodule.span (ZMod 2) (Set.range rows)
  let f : {x : BinaryLabel W // pairingMap rows x=target} → NextGramRow rows target ⊕ P :=
    fun x=>if h : x.val∈P then Sum.inr ⟨x.val,h⟩ else Sum.inl ⟨x.val,x.property,h⟩
  have hr (x : {x : BinaryLabel W // pairingMap rows x=target}) :
      Sum.elim (fun y : NextGramRow rows target=>y.val) (fun y : P=>y.val) (f x)=x.val := by
    dsimp only [f]
    split_ifs <;> rfl
  have hi : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    exact (hr x).symm.trans ((congrArg (Sum.elim (fun y : NextGramRow rows target=>y.val)
      (fun y : P=>y.val)) h).trans (hr y))
  simpa only [Fintype.card_sum] using Fintype.card_le_of_injective f hi

/-- Each next-row fiber loses at most the actual 2^ell previous-span labels;
it cannot exceed the full exact affine fiber. No size hypothesis is needed. -/
theorem next_gram_row_card_sandwich {ell : ℕ} (rows : Fin ell → BinaryLabel W)
    (hli : LinearIndependent (ZMod 2) rows) (target : Fin ell → ZMod 2) :
    4^Fintype.card W-2^(2*ell) ≤ 2^ell*Fintype.card (NextGramRow rows target) ∧
      2^ell*Fintype.card (NextGramRow rows target) ≤ 4^Fintype.card W := by
  have hf := pairing_fiber_card_mul rows hli target
  constructor
  · have hs := refined_fiber_le_next_add_span rows target
    rw [independent_span_card rows hli] at hs
    have hm := Nat.mul_le_mul_left (2^ell) hs
    rw [Nat.mul_add,hf] at hm
    have he : (2 : ℕ)^ell*2^ell=2^(2*ell) := by
      rw [←pow_add]
      congr 1
      omega
    rw [he] at hm
    omega
  · let f : NextGramRow rows target → {x : BinaryLabel W // pairingMap rows x=target} :=
      fun x=>⟨x.val,x.property.1⟩
    have hi : Function.Injective f := by
      intro x y h
      exact Subtype.ext (congrArg
        (fun a : {x : BinaryLabel W // pairingMap rows x=target}=>a.val) h)
    exact (Nat.mul_le_mul_left (2^ell) (Fintype.card_le_of_injective f hi)).trans_eq hf

private theorem refined_step_card {ell : ℕ}
    (G : Fin (ell+1) → Fin (ell+1) → ZMod 2) (hG : AlternatingGram G) :
    (4^Fintype.card W-2^(2*ell))*Fintype.card (GramTuple W ell (prefixGram G)) ≤
      2^ell*Fintype.card (GramTuple W (ell+1) G) ∧
    2^ell*Fintype.card (GramTuple W (ell+1) G) ≤
      (4^Fintype.card W)*Fintype.card (GramTuple W ell (prefixGram G)) := by
  have hc := Fintype.card_congr (gram_tuple_snoc_equiv (W:=W) G hG)
  rw [Fintype.card_sigma] at hc
  constructor
  · calc
      _ = ∑ _p : GramTuple W ell (prefixGram G),(4^Fintype.card W-2^(2*ell)) := by
        simp [Nat.mul_comm]
      _ ≤ ∑ p : GramTuple W ell (prefixGram G),2^ell*Fintype.card (NextGramRow p.val (nextGramColumn G)) :=
        Finset.sum_le_sum (fun p _=>(next_gram_row_card_sandwich p.val p.property.1 _).1)
      _ = _ := by rw [←Finset.mul_sum,hc]
  · calc
      _ = ∑ p : GramTuple W ell (prefixGram G),2^ell*Fintype.card (NextGramRow p.val (nextGramColumn G)) := by
        rw [←hc,Finset.mul_sum]
      _ ≤ ∑ _p : GramTuple W ell (prefixGram G),(4^Fintype.card W) :=
        Finset.sum_le_sum (fun p _=>(next_gram_row_card_sandwich p.val p.property.1 _).2)
      _ = _ := by simp [Nat.mul_comm]

private theorem refined_empty_card (G : Fin 0 → Fin 0 → ZMod 2) :
    Fintype.card (GramTuple W 0 G)=1 := by
  let p : GramTuple W 0 G := ⟨Fin.elim0,linearIndependent_empty_type,fun i=>Fin.elim0 i⟩
  letI : Unique (GramTuple W 0 G) := ⟨⟨p⟩,fun q=>Subtype.ext (funext (fun i=>Fin.elim0 i))⟩
  exact Fintype.card_unique

/-- Sharp all-Gram finite density bounds, including the empty tuple.
All subtraction is natural subtraction; in the declared range its factors
are positive. The proof counts the actual independent tuple carrier. -/
theorem gram_tuple_card_sandwich (ell : ℕ) (G : Fin ell → Fin ell → ZMod 2)
    (hG : AlternatingGram G) (hN : ell≤Fintype.card W) :
    gramLowerProduct (4^Fintype.card W) ell ≤
      2^(gramTriangle ell)*Fintype.card (GramTuple W ell G) ∧
    2^(gramTriangle ell)*Fintype.card (GramTuple W ell G) ≤ (4^Fintype.card W)^ell := by
  have hb : ∀ell : ℕ,∀G : Fin ell → Fin ell → ZMod 2,
      AlternatingGram G → ell≤Fintype.card W →
      gramLowerProduct (4^Fintype.card W) ell ≤
        2^(gramTriangle ell)*Fintype.card (GramTuple W ell G) ∧
      2^(gramTriangle ell)*Fintype.card (GramTuple W ell G) ≤ (4^Fintype.card W)^ell := by
    intro ell
    induction ell with
    | zero =>
      intro G _ _
      simp [gramLowerProduct,gramTriangle,refined_empty_card]
    | succ ell ih =>
      intro G hG hN
      have hprev : AlternatingGram (prefixGram G) :=
        ⟨fun i=>hG.1 i.castSucc,fun i j=>hG.2 i.castSucc j.castSucc⟩
      have hp := ih (prefixGram G) hprev (by omega)
      have hs := refined_step_card (W:=W) G hG
      constructor
      · calc
          _ = gramLowerProduct (4^Fintype.card W) ell*(4^Fintype.card W-2^(2*ell)) := by
            simp only [gramLowerProduct,Finset.prod_range_succ]
          _ ≤ (2^(gramTriangle ell)*Fintype.card (GramTuple W ell (prefixGram G)))*
              (4^Fintype.card W-2^(2*ell)) := Nat.mul_le_mul_right _ hp.1
          _ = 2^(gramTriangle ell)*((4^Fintype.card W-2^(2*ell))*
              Fintype.card (GramTuple W ell (prefixGram G))) := by ring
          _ ≤ 2^(gramTriangle ell)*(2^ell*Fintype.card (GramTuple W (ell+1) G)) :=
            Nat.mul_le_mul_left _ hs.1
          _ = _ := by rw [gramTriangle_succ,pow_add]; ring
      · calc
          _ = 2^(gramTriangle ell)*(2^ell*Fintype.card (GramTuple W (ell+1) G)) := by
            rw [gramTriangle_succ,pow_add]; ring
          _ ≤ 2^(gramTriangle ell)*((4^Fintype.card W)*Fintype.card (GramTuple W ell (prefixGram G))) :=
            Nat.mul_le_mul_left _ hs.2
          _ = (4^Fintype.card W)*(2^(gramTriangle ell)*Fintype.card (GramTuple W ell (prefixGram G))) := by ring
          _ ≤ (4^Fintype.card W)*(4^Fintype.card W)^ell := Nat.mul_le_mul_left _ hp.2
          _ = _ := (pow_succ' _ _).symm
  exact hb ell G hG hN

private theorem refined_factor_le (ell i : ℕ) (hN : ell≤Fintype.card W)
    (hi : i∈Finset.range ell) : 2^(2*i)≤(4 : ℕ)^Fintype.card W := by
  have hi' := Finset.mem_range.mp hi
  have he : (4 : ℕ)^Fintype.card W=2^(2*Fintype.card W) := by
    rw [show (4 : ℕ)=2^2 by decide,←pow_mul]
  rw [he]
  exact Nat.pow_le_pow_right (by decide : 1≤(2 : ℕ)) (by omega)

/-- Normalized finite sandwich. Its lower product tends to one; the Gram
matrix can vary arbitrarily subject to the actual alternating equations. -/
theorem gram_tuple_density_sandwich (ell : ℕ) (G : Fin ell → Fin ell → ZMod 2)
    (hG : AlternatingGram G) (hN : ell≤Fintype.card W) :
    (∏ i ∈ Finset.range ell,(1-(2 : ℝ)^(2*i)/(4 : ℝ)^Fintype.card W)) ≤
      (2 : ℝ)^(gramTriangle ell)*(Fintype.card (GramTuple W ell G) : ℝ)/
        ((4 : ℝ)^Fintype.card W)^ell ∧
    (2 : ℝ)^(gramTriangle ell)*(Fintype.card (GramTuple W ell G) : ℝ)/
        ((4 : ℝ)^Fintype.card W)^ell ≤ 1 := by
  have hs := gram_tuple_card_sandwich (W:=W) ell G hG hN
  have hl : (gramLowerProduct (4^Fintype.card W) ell : ℝ) ≤
      (2 : ℝ)^(gramTriangle ell)*(Fintype.card (GramTuple W ell G) : ℝ) := by
    exact_mod_cast hs.1
  have hu : (2 : ℝ)^(gramTriangle ell)*(Fintype.card (GramTuple W ell G) : ℝ) ≤
      ((4 : ℝ)^Fintype.card W)^ell := by exact_mod_cast hs.2
  have hq : (0 : ℝ)<(4 : ℝ)^Fintype.card W := by positivity
  have hden : (0 : ℝ)<((4 : ℝ)^Fintype.card W)^ell := pow_pos hq _
  have hcast : (gramLowerProduct (4^Fintype.card W) ell : ℝ)=
      ∏ i ∈ Finset.range ell,((4 : ℝ)^Fintype.card W-(2 : ℝ)^(2*i)) := by
    simp only [gramLowerProduct,Nat.cast_prod]
    apply Finset.prod_congr rfl
    intro i hi
    rw [Nat.cast_sub (refined_factor_le ell i hN hi)]
    simp only [Nat.cast_pow,Nat.cast_ofNat]
  have heq : (∏ i ∈ Finset.range ell,(1-(2 : ℝ)^(2*i)/(4 : ℝ)^Fintype.card W)) =
      (gramLowerProduct (4^Fintype.card W) ell : ℝ)/((4 : ℝ)^Fintype.card W)^ell := by
    calc
      _ = ∏ i ∈ Finset.range ell,
          (((4 : ℝ)^Fintype.card W-(2 : ℝ)^(2*i))/(4 : ℝ)^Fintype.card W) := by
        apply Finset.prod_congr rfl
        intro i _
        field_simp [ne_of_gt hq]
        <;> ring
      _ = (∏ i ∈ Finset.range ell,((4 : ℝ)^Fintype.card W-(2 : ℝ)^(2*i)))/
          ((4 : ℝ)^Fintype.card W)^ell := by
        rw [Finset.prod_div_distrib]
        simp only [Finset.prod_const,Finset.card_range]
      _ = _ := by rw [hcast]
  constructor
  · rw [heq]
    exact div_le_div_of_nonneg_right hl hden.le
  · exact (div_le_one hden).mpr hu

/-- Fixed-length normalized density tends to ONE for any actual growing
wire carriers and any sequence of actual alternating Gram matrices. There
is no supplied cardinality-limit or asymptotic-rank premise. -/
theorem gram_tuple_density_limit (ell : ℕ) (W : ℕ → Type*)
    [∀j,Fintype (W j)] [∀j,DecidableEq (W j)]
    (G : ℕ → Fin ell → Fin ell → ZMod 2) (hG : ∀j,AlternatingGram (G j))
    (hN : Tendsto (fun j=>Fintype.card (W j)) atTop atTop) :
    Tendsto (fun j=>(2 : ℝ)^(gramTriangle ell)*
      (Fintype.card (GramTuple (W j) ell (G j)) : ℝ)/
        ((4 : ℝ)^Fintype.card (W j))^ell) atTop (𝓝 1) := by
  have hq : Tendsto (fun j=>(4 : ℝ)^Fintype.card (W j)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ)<4)).comp hN
  have hi : Tendsto (fun j=>((4 : ℝ)^Fintype.card (W j))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hq
  have hp : Tendsto
      (fun j=>∏ i ∈ Finset.range ell,(1-(2 : ℝ)^(2*i)/(4 : ℝ)^Fintype.card (W j)))
      atTop (𝓝 (∏ _i ∈ Finset.range ell,(1 : ℝ))) := by
    apply tendsto_finset_prod
    intro i _
    have hc : Tendsto (fun _j : ℕ=>(1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    simpa only [mul_zero,sub_zero,div_eq_mul_inv] using hc.sub (hi.const_mul ((2 : ℝ)^(2*i)))
  simp only [Finset.prod_const_one] at hp
  have hlarge : ∀ᶠj in atTop,ell≤Fintype.card (W j) := hN.eventually (eventually_ge_atTop ell)
  have hs : ∀ᶠj in atTop,
      (∏ i ∈ Finset.range ell,(1-(2 : ℝ)^(2*i)/(4 : ℝ)^Fintype.card (W j))) ≤
        (2 : ℝ)^(gramTriangle ell)*(Fintype.card (GramTuple (W j) ell (G j)) : ℝ)/
          ((4 : ℝ)^Fintype.card (W j))^ell ∧
      (2 : ℝ)^(gramTriangle ell)*(Fintype.card (GramTuple (W j) ell (G j)) : ℝ)/
          ((4 : ℝ)^Fintype.card (W j))^ell≤1 := by
    filter_upwards [hlarge] with j hj
    exact gram_tuple_density_sandwich (W:=W j) ell (G j) (hG j) hj
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hp tendsto_const_nhds
    (hs.mono fun _ h=>h.1) (hs.mono fun _ h=>h.2)

end SixBirdsBH.Limits.OptimizedBudget
