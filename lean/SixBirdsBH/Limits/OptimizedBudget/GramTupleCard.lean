import SixBirdsBH.Limits.OptimizedBudget.GramTuple
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Data.Finsupp.Fintype
import Mathlib.Algebra.BigOperators.Intervals

/-! Coarse positive density of independent tuples with their ACTUAL prescribed
alternating Gram matrix. Pairing constraints are surjective by independence
and nondegeneracy; affine fibers and span exclusions are counted internally.
The final bound is integral and includes ell=0. No rank, fiber, count, orbit
or probability conclusion is carried as an input field. -/
noncomputable section
open scoped BigOperators
namespace SixBirdsBH.Limits.OptimizedBudget
attribute [local instance] Classical.propDecidable
open SixBirdsBH.Evaporation SixBirdsBH.Decoding.PartialCut
open SixBirdsBH.Limits.EarlyClassical
variable {W : Type*} [Fintype W] [DecidableEq W]

/-- The ACTUAL next-row pairing equations, not an abstract constraint map. -/
def pairingMap {ell : ℕ} (rows : Fin ell → BinaryLabel W) :
    BinaryLabel W →ₗ[ZMod 2] (Fin ell → ZMod 2) :=
  LinearMap.pi (fun i => labelPairing (rows i))

private def coefficientMap {ell : ℕ} (rows : Fin ell → BinaryLabel W) :
    (Fin ell → ZMod 2) →ₗ[ZMod 2] BinaryLabel W where
  toFun a := ∑ i,a i • rows i
  map_add' a b := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' a b := by simp [Finset.smul_sum,smul_smul]

/-- Every prescribed next column is realized on the same physical label space. -/
theorem pairingMap_surjective {ell : ℕ} (rows : Fin ell → BinaryLabel W)
    (hli : LinearIndependent (ZMod 2) rows) : Function.Surjective (pairingMap rows) := by
  have hinj : Function.Injective (coefficientMap rows) := by
    intro a b hab
    funext i
    have hz : (∑ j,(a j-b j) • rows j)=0 := by
      simp only [sub_smul,Finset.sum_sub_distrib]
      change coefficientMap rows a-coefficientMap rows b=0
      rw [hab,sub_self]
    exact sub_eq_zero.mp ((Fintype.linearIndependent_iff.mp hli) _ hz i)
  intro target
  let f : Module.Dual (ZMod 2) (Fin ell → ZMod 2) :=
    dotProductBilin (ZMod 2) (ZMod 2) target
  obtain ⟨phi,hphi⟩ := LinearMap.dualMap_surjective_of_injective hinj f
  let x := ((labelPairing (W:=W)).toDual pairing_nondegenerate).symm phi
  refine ⟨x,?_⟩
  funext i
  have hs : coefficientMap rows (Pi.single i 1)=rows i := by
    simp [coefficientMap,Pi.single_apply]
  have he := congrArg (fun f : Module.Dual (ZMod 2) (Fin ell → ZMod 2) => f (Pi.single i 1)) hphi
  change phi (coefficientMap rows (Pi.single i 1))=f (Pi.single i 1) at he
  rw [hs] at he
  have ht : f (Pi.single i 1)=target i := by simp [f,dotProduct,Pi.single_apply]
  change labelPairing (rows i) x=target i
  rw [pairing_symm]
  exact (LinearMap.BilinForm.apply_toDual_symm_apply
    (B:=labelPairing (W:=W)) (hB:=pairing_nondegenerate) phi (rows i)).trans (he.trans ht)

private def affineFiberEquiv {ell : ℕ} (rows : Fin ell → BinaryLabel W)
    (target : Fin ell → ZMod 2) (x0 : BinaryLabel W) (hx0 : pairingMap rows x0=target) :
    LinearMap.ker (pairingMap rows) ≃ {x : BinaryLabel W // pairingMap rows x=target} where
  toFun x := ⟨x0+x.val,by rw [map_add,hx0,x.property,add_zero]⟩
  invFun x := ⟨x.val-x0,by
    change pairingMap rows (x.val-x0)=0
    rw [map_sub,x.property,hx0,sub_self]⟩
  left_inv x := by apply Subtype.ext; dsimp only; abel
  right_inv x := by apply Subtype.ext; dsimp only; abel

/-- Exact integral affine-fiber count, including an empty constraint list. -/
theorem pairing_fiber_card_mul {ell : ℕ} (rows : Fin ell → BinaryLabel W)
    (hli : LinearIndependent (ZMod 2) rows) (target : Fin ell → ZMod 2) :
    2^ell * Fintype.card {x : BinaryLabel W // pairingMap rows x=target}=4^Fintype.card W := by
  have hf (c : Fin ell → ZMod 2) :
      Fintype.card {x : BinaryLabel W // pairingMap rows x=c}=
        Fintype.card (LinearMap.ker (pairingMap rows)) := by
    obtain ⟨x0,hx0⟩ := pairingMap_surjective rows hli c
    exact (Fintype.card_congr (affineFiberEquiv rows c x0 hx0)).symm
  have hc := Fintype.card_congr (Equiv.sigmaFiberEquiv (pairingMap rows))
  rw [Fintype.card_sigma] at hc
  simp_rw [hf] at hc
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_fun,
    ZMod.card,Fintype.card_fin] at hc
  rw [hf]
  simpa only [binary_label_card] using hc

theorem pairing_fiber_card {ell : ℕ} (rows : Fin ell → BinaryLabel W)
    (hli : LinearIndependent (ZMod 2) rows) (target : Fin ell → ZMod 2) :
    Fintype.card {x : BinaryLabel W // pairingMap rows x=target}=
      4^Fintype.card W/2^ell := by
  have h := pairing_fiber_card_mul rows hli target
  rw [←h,Nat.mul_div_cancel_left _ (pow_pos (by decide : 0<(2 : ℕ)) _)]

/-- The excluded previous span has its earned 2^ell elements. -/
theorem independent_span_card {ell : ℕ} (rows : Fin ell → BinaryLabel W)
    (hli : LinearIndependent (ZMod 2) rows) :
    Fintype.card (Submodule.span (ZMod 2) (Set.range rows))=2^ell := by
  have hc := (Fintype.card_congr hli.linearCombinationEquiv.toEquiv).symm
  rw [Fintype.card_finsupp,Fintype.card_fin,ZMod.card] at hc
  exact hc

def NextGramRow {ell : ℕ} (rows : Fin ell → BinaryLabel W) (target : Fin ell → ZMod 2) :=
  {x : BinaryLabel W // pairingMap rows x=target ∧ x∉Submodule.span (ZMod 2) (Set.range rows)}
instance {ell : ℕ} (rows : Fin ell → BinaryLabel W) (target : Fin ell → ZMod 2) :
    Fintype (NextGramRow rows target) := by unfold NextGramRow; infer_instance

private theorem fiber_le_next_add_span {ell : ℕ} (rows : Fin ell → BinaryLabel W)
    (target : Fin ell → ZMod 2) :
    Fintype.card {x : BinaryLabel W // pairingMap rows x=target} ≤
      Fintype.card (NextGramRow rows target)+
        Fintype.card (Submodule.span (ZMod 2) (Set.range rows)) := by
  let P := Submodule.span (ZMod 2) (Set.range rows)
  let f : {x : BinaryLabel W // pairingMap rows x=target} → NextGramRow rows target ⊕ P :=
    fun x => if h : x.val∈P then Sum.inr ⟨x.val,h⟩ else Sum.inl ⟨x.val,x.property,h⟩
  have hr (x : {x : BinaryLabel W // pairingMap rows x=target}) :
      Sum.elim (fun y : NextGramRow rows target => y.val) (fun y : P => y.val) (f x)=x.val := by
    dsimp only [f]
    split_ifs <;> rfl
  have hi : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    exact (hr x).symm.trans ((congrArg (Sum.elim (fun y : NextGramRow rows target => y.val)
      (fun y : P => y.val)) h).trans (hr y))
  simpa only [Fintype.card_sum] using Fintype.card_le_of_injective f hi

private theorem two_span_square_le {ell : ℕ} (hN : ell+1≤Fintype.card W) :
    2*(2^ell)^2 ≤ 4^Fintype.card W := by
  have hs : ((2 : ℕ)^ell)^2=2^(2*ell) := by
    rw [←pow_mul]
    congr 1
    omega
  have hq : (4 : ℕ)^Fintype.card W=2^(2*Fintype.card W) := by
    rw [show (4 : ℕ)=2^2 by decide,←pow_mul]
  calc
    _ = 2^(2*ell+1) := by rw [hs,pow_succ]; ring
    _ ≤ 2^(2*Fintype.card W) := pow_le_pow_right₀ (by decide : 1≤(2 : ℕ)) (by omega)
    _ = _ := hq.symm

/-- Surjective pairing fibers minus the actual old span supply at least
q/2^(ell+1) next rows, in division-free integral form. -/
theorem next_gram_row_card_lower {ell : ℕ} (rows : Fin ell → BinaryLabel W)
    (hli : LinearIndependent (ZMod 2) rows) (target : Fin ell → ZMod 2)
    (hN : ell+1≤Fintype.card W) :
    4^Fintype.card W ≤ 2^(ell+1)*Fintype.card (NextGramRow rows target) := by
  have hf := pairing_fiber_card_mul rows hli target
  have hs := fiber_le_next_add_span rows target
  rw [independent_span_card rows hli] at hs
  have hm := Nat.mul_le_mul_left (2^ell) hs
  have hp := two_span_square_le (W:=W) hN
  rw [hf] at hm
  rw [pow_succ]
  nlinarith

/-- In characteristic two, these are precisely the alternating Gram data. -/
def AlternatingGram {ell : ℕ} (G : Fin ell → Fin ell → ZMod 2) : Prop :=
  (∀i,G i i=0) ∧ ∀i j,G i j=G j i

def prefixGram {ell : ℕ} (G : Fin (ell+1) → Fin (ell+1) → ZMod 2) :
    Fin ell → Fin ell → ZMod 2 := fun i j => G i.castSucc j.castSucc

def nextGramColumn {ell : ℕ} (G : Fin (ell+1) → Fin (ell+1) → ZMod 2) :
    Fin ell → ZMod 2 := fun i => G i.castSucc (Fin.last ell)

private def snocGramTuple {ell : ℕ} (G : Fin (ell+1) → Fin (ell+1) → ZMod 2)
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

private theorem snocGramTuple_injective {ell : ℕ} (G : Fin (ell+1) → Fin (ell+1) → ZMod 2)
    (hG : AlternatingGram G) : Function.Injective (snocGramTuple (W:=W) G hG) := by
  rintro ⟨p,x⟩ ⟨q,y⟩ h
  have hrows := congrArg (fun t : GramTuple W (ell+1) G => t.val) h
  have hpq : p=q := by
    apply Subtype.ext
    funext i
    have hh := congrFun hrows i.castSucc
    simpa only [snocGramTuple,Fin.snoc_castSucc] using hh
  cases hpq
  have hxy : x=y := by
    apply Subtype.ext
    have hh := congrFun hrows (Fin.last ell)
    simpa only [snocGramTuple,Fin.snoc_last] using hh
  cases hxy
  rfl

private theorem gram_tuple_step_card {ell : ℕ} (G : Fin (ell+1) → Fin (ell+1) → ZMod 2)
    (hG : AlternatingGram G) (hN : ell+1≤Fintype.card W) :
    (4^Fintype.card W)*Fintype.card (GramTuple W ell (prefixGram G)) ≤
      2^(ell+1)*Fintype.card (GramTuple W (ell+1) G) := by
  have hinj := Fintype.card_le_of_injective (snocGramTuple (W:=W) G hG)
    (snocGramTuple_injective G hG)
  rw [Fintype.card_sigma] at hinj
  calc
    _ = ∑ p : GramTuple W ell (prefixGram G),(4^Fintype.card W) := by simp [Nat.mul_comm]
    _ ≤ ∑ p : GramTuple W ell (prefixGram G),
        2^(ell+1)*Fintype.card (NextGramRow p.val (nextGramColumn G)) :=
      Finset.sum_le_sum (fun p _ => next_gram_row_card_lower p.val p.property.1 _ hN)
    _ = 2^(ell+1)*∑ p : GramTuple W ell (prefixGram G),
        Fintype.card (NextGramRow p.val (nextGramColumn G)) := (Finset.mul_sum _ _ _).symm
    _ ≤ _ := Nat.mul_le_mul_left _ hinj

private theorem empty_gram_tuple_card (G : Fin 0 → Fin 0 → ZMod 2) :
    Fintype.card (GramTuple W 0 G)=1 := by
  let p : GramTuple W 0 G := ⟨Fin.elim0,linearIndependent_empty_type,
    fun i => Fin.elim0 i⟩
  letI : Unique (GramTuple W 0 G) := ⟨⟨p⟩,fun q => Subtype.ext (funext (fun i => Fin.elim0 i))⟩
  exact Fintype.card_unique

/-- Actual independent prescribed-Gram tuples have fixed positive coarse
density. This integral form never divides Nat powers or normalizes an empty law. -/
theorem gram_tuple_card_lower (ell : ℕ) (G : Fin ell → Fin ell → ZMod 2)
    (hG : AlternatingGram G) (hN : ell≤Fintype.card W) :
    (4^Fintype.card W)^ell ≤
      2^(ell*(ell+1)/2)*Fintype.card (GramTuple W ell G) := by
  have hbound : ∀ell : ℕ,∀G : Fin ell → Fin ell → ZMod 2,
      AlternatingGram G → ell≤Fintype.card W →
      (4^Fintype.card W)^ell ≤ 2^(ell*(ell+1)/2)*Fintype.card (GramTuple W ell G) := by
    intro ell
    induction ell with
    | zero =>
      intro G _ _
      simpa only [empty_gram_tuple_card,pow_zero,Nat.zero_mul,Nat.zero_div,one_mul] using
        (le_rfl : (1 : ℕ)≤1)
    | succ ell ih =>
      intro G hG hN
      have hprev : AlternatingGram (prefixGram G) :=
        ⟨fun i => hG.1 i.castSucc,fun i j => hG.2 i.castSucc j.castSucc⟩
      have hb := ih (prefixGram G) hprev (by omega)
      have hs := gram_tuple_step_card G hG hN
      have ht : (ell+1)*(ell+2)/2=ell*(ell+1)/2+(ell+1) := by
        simpa [Nat.add_assoc,Nat.mul_comm] using Nat.triangle_succ (ell+1)
      calc
        _ = (4^Fintype.card W)*(4^Fintype.card W)^ell := pow_succ' _ _
        _ ≤ (4^Fintype.card W)*(2^(ell*(ell+1)/2)*
            Fintype.card (GramTuple W ell (prefixGram G))) := Nat.mul_le_mul_left _ hb
        _ = 2^(ell*(ell+1)/2)*((4^Fintype.card W)*
            Fintype.card (GramTuple W ell (prefixGram G))) := by ring
        _ ≤ 2^(ell*(ell+1)/2)*(2^(ell+1)*Fintype.card (GramTuple W (ell+1) G)) :=
          Nat.mul_le_mul_left _ hs
        _ = _ := by rw [ht,pow_add 2 (ell*(ell+1)/2) (ell+1)]; ring
  exact hbound ell G hG hN

end SixBirdsBH.Limits.OptimizedBudget
