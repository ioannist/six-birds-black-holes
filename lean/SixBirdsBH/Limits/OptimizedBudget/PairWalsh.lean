import SixBirdsBH.Limits.OptimizedBudget.Bias
import SixBirdsBH.Limits.OptimizedBudget.PairBall

/-! Sixteen actual symplectic characters of the four cross-Gram constraints.
The 9 factored (rank-one coefficient) kernels and 6 invertible (rank-two)
kernels are bounded from finite orthogonality, not supplied Fourier estimates.
B is any finite set of ordered label pairs; anti-pair restriction is optional. -/
noncomputable section
open scoped BigOperators CharTwo
namespace SixBirdsBH.Limits.OptimizedBudget.PairWalsh
attribute [local instance] Classical.propDecidable
open SixBirdsBH.Evaporation SixBirdsBH.Decoding.PartialCut
open SixBirdsBH.Limits.EarlyClassical
variable {W : Type*} [Fintype W] [DecidableEq W]
abbrev Pair := PairBall.PairLabel W

private theorem char_symm (a b : BinaryLabel W) : walsh a b=walsh b a := by
  simp only [walsh,pairing_symm]

private theorem char_right_add (a b c : BinaryLabel W) :
    walsh a (b+c)=walsh a b*walsh a c := by
  rw [char_symm,walsh_add,char_symm b a,char_symm c a]

private theorem label_twice (a : BinaryLabel W) : a+a=0 := by
  apply Prod.ext <;> funext w <;> exact CharTwo.add_self_eq_zero _

private theorem label_cancel (a b : BinaryLabel W) : a+(a+b)=b := by
  rw [←add_assoc,label_twice,zero_add]

def projection (a : Fin 3) (p : Pair (W:=W)) : BinaryLabel W := ![p.1,p.2,p.1+p.2] a

def fiberCount (B : Finset (Pair (W:=W))) (a : Fin 3) (x : BinaryLabel W) : ℝ :=
  ∑ p∈B,if projection a p=x then 1 else 0

def fiberEnergy (B : Finset (Pair (W:=W))) (a : Fin 3) : ℝ :=
  ∑ x : BinaryLabel W,(fiberCount B a x)^2

private theorem energy_nonneg (B : Finset (Pair (W:=W))) (a : Fin 3) :
    0≤fiberEnergy B a := Finset.sum_nonneg (fun _ _=>sq_nonneg _)

/-- Weighted Parseval on the ACTUAL symplectic label transform. -/
theorem weighted_walsh_energy (f : BinaryLabel W→ℝ) :
    (∑ x : BinaryLabel W,(∑ y : BinaryLabel W,f y*walsh y x)^2)=
      (Fintype.card (BinaryLabel W) : ℝ)*(∑ y : BinaryLabel W,(f y)^2) := by
  calc
    _=(∑ y : BinaryLabel W,∑ z : BinaryLabel W,
        f y*f z*(∑ x : BinaryLabel W,walsh y x*walsh z x)) := by
      simp_rw [pow_two,Finset.sum_mul,Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y hy
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro z hz
      apply Finset.sum_congr rfl
      intro x hx
      ring
    _=_ := by
      simp_rw [walsh_orthogonality]
      simp [mul_ite,pow_two,Finset.mul_sum,mul_comm,mul_left_comm,mul_assoc]

/-- Exact L2 bilinear bound; no sign or density hypothesis on f,g. -/
theorem weighted_walsh_bound (f g : BinaryLabel W→ℝ) :
    |∑ x : BinaryLabel W,f x*(∑ y : BinaryLabel W,g y*walsh y x)|≤
      Real.sqrt (Fintype.card (BinaryLabel W) : ℝ)*
        Real.sqrt (∑ x : BinaryLabel W,(f x)^2)*Real.sqrt (∑ y : BinaryLabel W,(g y)^2) := by
  have hc := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f
    (fun x=>∑ y : BinaryLabel W,g y*walsh y x)
  rw [weighted_walsh_energy] at hc
  have hf : 0≤∑ x : BinaryLabel W,(f x)^2 := Finset.sum_nonneg (fun _ _=>sq_nonneg _)
  have hg : 0≤∑ x : BinaryLabel W,(g x)^2 := Finset.sum_nonneg (fun _ _=>sq_nonneg _)
  have hq : 0≤(Fintype.card (BinaryLabel W) : ℝ) := Nat.cast_nonneg _
  have hs : (Real.sqrt (Fintype.card (BinaryLabel W) : ℝ)*
      Real.sqrt (∑ x : BinaryLabel W,(f x)^2)*Real.sqrt (∑ y : BinaryLabel W,(g y)^2))^2=
      (∑ x : BinaryLabel W,(f x)^2)*
        ((Fintype.card (BinaryLabel W) : ℝ)*(∑ y : BinaryLabel W,(g y)^2)) := by
    rw [mul_pow,mul_pow,Real.sq_sqrt hq,Real.sq_sqrt hf,Real.sq_sqrt hg]
    ring
  have hn : 0≤Real.sqrt (Fintype.card (BinaryLabel W) : ℝ)*
      Real.sqrt (∑ x : BinaryLabel W,(f x)^2)*Real.sqrt (∑ y : BinaryLabel W,(g y)^2) := by positivity
  nlinarith [sq_abs (∑ x : BinaryLabel W,f x*(∑ y : BinaryLabel W,g y*walsh y x)),
    abs_nonneg (∑ x : BinaryLabel W,f x*(∑ y : BinaryLabel W,g y*walsh y x))]

private theorem group_fibers (B : Finset (Pair (W:=W))) (a : Fin 3) (f : BinaryLabel W→ℝ) :
    (∑ p∈B,f (projection a p))=∑ x : BinaryLabel W,fiberCount B a x*f x := by
  classical
  unfold fiberCount
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p hp
  simp [ite_mul]

def oneTerm (B : Finset (Pair (W:=W))) (a b : Fin 3) : ℝ :=
  ∑ p∈B,∑ q∈B,walsh (projection a p) (projection b q)

/-- The nine rank-one terms use the three ACTUAL marginal fiber energies. -/
theorem one_term_bound (B : Finset (Pair (W:=W))) (a b : Fin 3) :
    |oneTerm B a b|≤Real.sqrt (Fintype.card (BinaryLabel W) : ℝ)*
      Real.sqrt (fiberEnergy B a)*Real.sqrt (fiberEnergy B b) := by
  have he : oneTerm B a b=
      ∑ x : BinaryLabel W,fiberCount B a x*
        (∑ y : BinaryLabel W,fiberCount B b y*walsh y x) := by
    unfold oneTerm
    rw [group_fibers B a (fun x=>∑ q∈B,walsh x (projection b q))]
    apply Finset.sum_congr rfl
    intro x hx
    congr 1
    rw [group_fibers B b (fun y=>walsh x y)]
    simp_rw [char_symm x]
  rw [he]
  exact weighted_walsh_bound _ _

def pairCharacter (p q : Pair (W:=W)) : ℝ := walsh p.1 q.1*walsh p.2 q.2

private theorem pair_character_symm (p q : Pair (W:=W)) : pairCharacter p q=pairCharacter q p := by
  simp only [pairCharacter,char_symm]

/-- Tensor-product orthogonality is earned from the actual one-label identity. -/
theorem pair_character_orthogonality (p q : Pair (W:=W)) :
    (∑ x : Pair (W:=W),pairCharacter p x*pairCharacter q x)=
      if p=q then (Fintype.card (BinaryLabel W) : ℝ)^2 else 0 := by
  have he : (∑ x : Pair (W:=W),pairCharacter p x*pairCharacter q x)=
      (∑ x : BinaryLabel W,walsh p.1 x*walsh q.1 x)*
        (∑ y : BinaryLabel W,walsh p.2 y*walsh q.2 y) := by
    rw [Fintype.sum_prod_type]
    simp only [pairCharacter,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x hx
    apply Finset.sum_congr rfl
    intro y hy
    ring
  rw [he,walsh_orthogonality,walsh_orthogonality]
  by_cases h1:p.1=q.1 <;> by_cases h2:p.2=q.2 <;>
    simp [Prod.ext_iff,h1,h2,pow_two]

/-- Six invertible coefficient matrices, in order I,swap,upper,lower,cycle,cycle^-1. -/
def pairMap (g : Fin 6) (p : Pair (W:=W)) : Pair (W:=W) :=
  ![p,(p.2,p.1),(p.1+p.2,p.2),(p.1,p.1+p.2),(p.2,p.1+p.2),(p.1+p.2,p.1)] g

def pairInverse (g : Fin 6) (p : Pair (W:=W)) : Pair (W:=W) :=
  ![p,(p.2,p.1),(p.1+p.2,p.2),(p.1,p.1+p.2),(p.1+p.2,p.1),(p.2,p.1+p.2)] g

def pairEquiv (g : Fin 6) : Pair (W:=W) ≃ Pair (W:=W) where
  toFun := pairMap g
  invFun := pairInverse g
  left_inv p := by
    fin_cases g <;> rcases p with ⟨x,z⟩ <;> apply Prod.ext <;>
      simp [pairMap,pairInverse,label_twice,label_cancel,add_assoc,add_left_comm,add_comm]
  right_inv p := by
    fin_cases g <;> rcases p with ⟨x,z⟩ <;> apply Prod.ext <;>
      simp [pairMap,pairInverse,label_twice,label_cancel,add_assoc,add_left_comm,add_comm]

def twoTerm (B : Finset (Pair (W:=W))) (g : Fin 6) : ℝ :=
  ∑ p∈B,∑ q∈B,pairCharacter p (pairEquiv g q)

private theorem pair_set_energy (B : Finset (Pair (W:=W))) (T : Pair (W:=W) ≃ Pair (W:=W)) :
    (∑ p : Pair (W:=W),(∑ q∈B,pairCharacter p (T q))^2)=
      (Fintype.card (BinaryLabel W) : ℝ)^2*(B.card : ℝ) := by
  calc
    _=(∑ q∈B,∑ r∈B,∑ p : Pair (W:=W),pairCharacter (T q) p*pairCharacter (T r) p) := by
      simp_rw [pow_two,Finset.sum_mul,Finset.mul_sum,pair_character_symm]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro q hq
      exact Finset.sum_comm
    _=_ := by
      simp_rw [pair_character_orthogonality,T.injective.eq_iff]
      simp [mul_comm]

/-- Each invertible coefficient matrix has norm q, with q=4^|W|. -/
theorem two_term_bound (B : Finset (Pair (W:=W))) (g : Fin 6) :
    |twoTerm B g|≤(Fintype.card (BinaryLabel W) : ℝ)*(B.card : ℝ) := by
  let f : Pair (W:=W)→ℝ := fun p=>∑ q∈B,pairCharacter p (pairEquiv g q)
  have hc : (∑ p∈B,f p)^2≤(B.card : ℝ)*(∑ p∈B,(f p)^2) := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq B (fun _=>(1 : ℝ)) f
  have hs : (∑ p∈B,(f p)^2)≤∑ p : Pair (W:=W),(f p)^2 :=
    Finset.sum_le_univ_sum_of_nonneg (fun p=>sq_nonneg (f p))
  have hm := hc.trans (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg B.card))
  change (twoTerm B g)^2≤(B.card : ℝ)*(∑ p : Pair (W:=W),(∑ q∈B,pairCharacter p (pairEquiv g q))^2) at hm
  rw [pair_set_energy] at hm
  have hn : 0≤(Fintype.card (BinaryLabel W) : ℝ)*(B.card : ℝ) := by positivity
  nlinarith [sq_abs (twoTerm B g),abs_nonneg (twoTerm B g)]

/-- Actual four cross-Gram equations, with the SAME ordered target J. -/
def CrossGram (p q : Pair (W:=W)) : Prop :=
  labelPairing p.1 q.1=0 ∧ labelPairing p.1 q.2=1 ∧
    labelPairing p.2 q.1=1 ∧ labelPairing p.2 q.2=0

def signOne (a b : Fin 3) : ℝ := if a=b then 1 else -1

def signTwo (g : Fin 6) : ℝ := ![1,1,-1,-1,1,1] g

private theorem indicator_product (p q : Pair (W:=W)) :
    16*(if CrossGram p q then (1 : ℝ) else 0)=
      (1+walsh p.1 q.1)*(1-walsh p.1 q.2)*(1-walsh p.2 q.1)*(1+walsh p.2 q.2) := by
  rcases binary_scalar_zero_or_one (labelPairing p.1 q.1) with h00|h00 <;>
    rcases binary_scalar_zero_or_one (labelPairing p.1 q.2) with h01|h01 <;>
    rcases binary_scalar_zero_or_one (labelPairing p.2 q.1) with h10|h10 <;>
    rcases binary_scalar_zero_or_one (labelPairing p.2 q.2) with h11|h11 <;>
    simp [CrossGram,walsh,h00,h01,h10,h11] <;> norm_num

/-- Exact partition of ALL16 characters: zero +3*3 factored +6 invertible.
The signs encode the two REQUIRED cross anticommutators, not a zero Gram target. -/
private theorem product_expansion (p q : Pair (W:=W)) :
    (1+walsh p.1 q.1)*(1-walsh p.1 q.2)*(1-walsh p.2 q.1)*(1+walsh p.2 q.2)=
      1+(∑ a : Fin 3,∑ b : Fin 3,signOne a b*walsh (projection a p) (projection b q))+
        ∑ g : Fin 6,signTwo g*pairCharacter p (pairEquiv g q) := by
  simp [projection,signOne,signTwo,pairCharacter,pairEquiv,pairMap,
    Fin.sum_univ_succ,walsh_add,char_right_add] <;> ring

def pairSum (B : Finset (Pair (W:=W))) (f : Pair (W:=W)→Pair (W:=W)→ℝ) : ℝ :=
  ∑ p∈B,∑ q∈B,f p q

private theorem pairSum_add (B : Finset (Pair (W:=W))) (f g : Pair (W:=W)→Pair (W:=W)→ℝ) :
    pairSum B (fun p q=>f p q+g p q)=pairSum B f+pairSum B g := by
  simp [pairSum,Finset.sum_add_distrib]

private theorem pairSum_mul (B : Finset (Pair (W:=W))) (c : ℝ) (f : Pair (W:=W)→Pair (W:=W)→ℝ) :
    pairSum B (fun p q=>c*f p q)=c*pairSum B f := by
  simp [pairSum,Finset.mul_sum]

private theorem pairSum_sum {I : Type*} [Fintype I] (B : Finset (Pair (W:=W)))
    (f : I→Pair (W:=W)→Pair (W:=W)→ℝ) :
    pairSum B (fun p q=>∑ i,f i p q)=∑ i,pairSum B (f i) := by
  unfold pairSum
  calc
    _=(∑ p∈B,∑ i,∑ q∈B,f i p q) := by
      apply Finset.sum_congr rfl
      intro p hp
      exact Finset.sum_comm
    _=_ := Finset.sum_comm

def crossCount (B : Finset (Pair (W:=W))) : ℝ :=
  pairSum B (fun p q=>if CrossGram p q then 1 else 0)

/-- The exact cross-Gram count, before any Fourier absolute-value inequality. -/
theorem sixteen_character_expansion (B : Finset (Pair (W:=W))) :
    16*crossCount B=(B.card : ℝ)^2+
      (∑ a : Fin 3,∑ b : Fin 3,signOne a b*oneTerm B a b)+
      ∑ g : Fin 6,signTwo g*twoTerm B g := by
  have hp : (fun p q : Pair (W:=W)=>16*(if CrossGram p q then (1 : ℝ) else 0))=
      (fun p q=>1+(∑ a : Fin 3,∑ b : Fin 3,signOne a b*walsh (projection a p) (projection b q))+
        ∑ g : Fin 6,signTwo g*pairCharacter p (pairEquiv g q)) := by
    funext p q
    exact (indicator_product p q).trans (product_expansion p q)
  have hs := congrArg (pairSum B) hp
  simp only [pairSum_add,pairSum_mul,pairSum_sum] at hs
  simpa only [crossCount,oneTerm,twoTerm,pairSum,Finset.sum_const,nsmul_eq_mul,pow_two,
    mul_one] using hs

/-- General finite target bound; no anti-pair, orbit or moment hypothesis. -/
theorem cross_gram_count_bound (B : Finset (Pair (W:=W))) :
    crossCount B≤((B.card : ℝ)^2+
      Real.sqrt (Fintype.card (BinaryLabel W) : ℝ)*
        (Real.sqrt (fiberEnergy B 0)+Real.sqrt (fiberEnergy B 1)+Real.sqrt (fiberEnergy B 2))^2+
      6*(Fintype.card (BinaryLabel W) : ℝ)*(B.card : ℝ))/16 := by
  have h1 : (∑ a : Fin 3,∑ b : Fin 3,signOne a b*oneTerm B a b)≤
      Real.sqrt (Fintype.card (BinaryLabel W) : ℝ)*
        (∑ a : Fin 3,Real.sqrt (fiberEnergy B a))^2 := by
    calc
      _≤∑ a : Fin 3,∑ b : Fin 3,
          Real.sqrt (Fintype.card (BinaryLabel W) : ℝ)*
            Real.sqrt (fiberEnergy B a)*Real.sqrt (fiberEnergy B b) := by
        apply Finset.sum_le_sum
        intro a ha
        apply Finset.sum_le_sum
        intro b hb
        have hs : |signOne a b|=1 := by by_cases h:a=b <;> simp [signOne,h]
        exact (le_abs_self _).trans (by simpa only [abs_mul,hs,one_mul] using one_term_bound B a b)
      _=_ := by
        simp only [pow_two,Finset.mul_sum,Finset.sum_mul,mul_assoc]
        apply Finset.sum_congr rfl
        intro a _
        apply Finset.sum_congr rfl
        intro b _
        ring
  have h2 : (∑ g : Fin 6,signTwo g*twoTerm B g)≤
      6*(Fintype.card (BinaryLabel W) : ℝ)*(B.card : ℝ) := by
    calc
      _≤∑ _g : Fin 6,(Fintype.card (BinaryLabel W) : ℝ)*(B.card : ℝ) := by
        apply Finset.sum_le_sum
        intro g hg
        have hs : |signTwo g|=1 := by fin_cases g <;> norm_num [signTwo]
        exact (le_abs_self _).trans (by simpa only [abs_mul,hs,one_mul] using two_term_bound B g)
      _=_ := by simp <;> ring
  have hsum : (∑ a : Fin 3,Real.sqrt (fiberEnergy B a))=
      Real.sqrt (fiberEnergy B 0)+Real.sqrt (fiberEnergy B 1)+Real.sqrt (fiberEnergy B 2) := by
    simp [Fin.sum_univ_succ] <;> ring
  rw [hsum] at h1
  have he := sixteen_character_expansion B
  linarith

end SixBirdsBH.Limits.OptimizedBudget.PairWalsh
