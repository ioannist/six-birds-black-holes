import SixBirdsBH.Limits.OptimizedBudget.TupleSupport
import SixBirdsBH.Limits.OptimizedBudget.GramTupleCompletion
import SixBirdsBH.Limits.OptimizedBudget.WordTypeCounts

/-! Concrete classical/isotropic and quantum/hyperbolic histogram targets.
Radiation is balanced in ALL letters. The interior is balanced in ALL nonzero
letters, with remainder at pure X. Quantum makes precisely m distinct unit
moves from X_j to X_j+Z_mate(j). Counts alone earn support, Gram and independence;
no success, Gram, linear-independence or nonempty-target field is supplied. -/
noncomputable section
open scoped BigOperators Matrix CharTwo
namespace SixBirdsBH.Limits.OptimizedBudget.TupleType
attribute [local instance] Classical.propDecidable
open SixBirdsBH.Evaporation SixBirdsBH.Decoding.PartialCut
open SixBirdsBH.Evaporation.NormalizerFrames
open SixBirdsBH.Limits.EarlyClassical
open TupleSupport

def pureX {ell : ℕ} (i : Fin ell) : Letter ell := Pi.single i (1,0)
def pureZ {ell : ℕ} (i : Fin ell) : Letter ell := Pi.single i (0,1)
def firstX (ell : ℕ) : Letter ell := fun i=>if i.val=0 then (1,0) else 0

def localGram {ell : ℕ} (a : Letter ell) (i j : Fin ell) : ZMod 2 :=
  (a i).1*(a j).2+(a i).2*(a j).1

def radiationCounts (ell t : ℕ) (a : Letter ell) : ℕ :=
  t/(4^ell)+if a=0 then t%(4^ell) else 0

def interiorBase (ell h b : ℕ) (a : Letter ell) : ℕ :=
  (if a=0 then h-b else b/(4^ell-1))+
    if a=firstX ell then b%(4^ell-1) else 0

def xIndex (m : ℕ) (j : Fin m) : Fin (2*m) := (hyperbolicIndex m).symm (false,j)
def zIndex (m : ℕ) (j : Fin m) : Fin (2*m) := (hyperbolicIndex m).symm (true,j)
def editedLetter (m : ℕ) (j : Fin m) : Letter (2*m) := pureX (xIndex m j)+pureZ (zIndex m j)
def sourceLetters (m : ℕ) : Finset (Letter (2*m)) := Finset.univ.image (fun j=>pureX (xIndex m j))
def editedLetters (m : ℕ) : Finset (Letter (2*m)) := Finset.univ.image (editedLetter m)

def quantumCounts (m h b : ℕ) (a : Letter (2*m)) : ℕ :=
  (interiorBase (2*m) h b a-if a∈sourceLetters m then 1 else 0)+
    if a∈editedLetters m then 1 else 0

private theorem pureX_fst {ell : ℕ} (i j : Fin ell) : (pureX i j).1=if j=i then 1 else 0 := by
  by_cases h : j=i
  · subst j; simp [pureX]
  · simp [pureX,Pi.single_apply,h,Ne.symm h]
private theorem pureX_snd {ell : ℕ} (i j : Fin ell) : (pureX i j).2=0 := by
  by_cases h : j=i
  · subst j; simp [pureX]
  · simp [pureX,Pi.single_apply,h,Ne.symm h]
private theorem pureZ_fst {ell : ℕ} (i j : Fin ell) : (pureZ i j).1=0 := by
  by_cases h : j=i
  · subst j; simp [pureZ]
  · simp [pureZ,Pi.single_apply,h,Ne.symm h]
private theorem pureZ_snd {ell : ℕ} (i j : Fin ell) : (pureZ i j).2=if j=i then 1 else 0 := by
  by_cases h : j=i
  · subst j; simp [pureZ]
  · simp [pureZ,Pi.single_apply,h,Ne.symm h]
private theorem firstX_snd {ell : ℕ} (i : Fin ell) : (firstX ell i).2=0 := by
  by_cases h : i.val=0 <;> simp [firstX,h]
attribute [local simp] pureX_fst pureX_snd pureZ_fst pureZ_snd firstX_snd

private theorem pureX_ne_zero {ell : ℕ} (i : Fin ell) : pureX i≠0 := by
  intro h
  have hh := congrArg (fun a : Letter ell=>(a i).1) h
  simpa [pureX] using hh

private theorem pureX_injective (ell : ℕ) : Function.Injective (pureX (ell:=ell)) := by
  intro i j h
  by_contra hn
  have hh := congrArg (fun a : Letter ell=>(a i).1) h
  simp [pureX,Pi.single_apply,hn,Ne.symm hn] at hh

private theorem firstX_ne_zero (ell : ℕ) (hell : 0 < ell) : firstX ell≠0 := by
  intro h
  have hh := congrArg (fun a : Letter ell=>(a ⟨0,hell⟩).1) h
  simpa [firstX] using hh

private theorem xIndex_injective (m : ℕ) : Function.Injective (xIndex m) := by
  intro i j h
  exact congrArg Prod.snd ((hyperbolicIndex m).symm.injective h)

private theorem xIndex_ne_zIndex (m : ℕ) (i j : Fin m) : xIndex m i≠zIndex m j := by
  intro h
  have hh := congrArg (hyperbolicIndex m) h
  simp [xIndex,zIndex] at hh

private theorem edited_ne_pureX (m : ℕ) (j : Fin m) (i : Fin (2*m)) : editedLetter m j≠pureX i := by
  intro h
  have hh := congrArg (fun a : Letter (2*m)=>(a (zIndex m j)).2) h
  simp [editedLetter] at hh

private theorem edited_ne_zero (m : ℕ) (j : Fin m) : editedLetter m j≠0 := by
  intro h
  have hh := congrArg (fun a : Letter (2*m)=>(a (zIndex m j)).2) h
  simp [editedLetter] at hh

private theorem edited_injective (m : ℕ) : Function.Injective (editedLetter m) := by
  intro i j h
  have he : pureX (xIndex m i)=pureX (xIndex m j) := by
    funext k
    have hh := congrArg (fun a : Letter (2*m)=>(a k).1) h
    apply Prod.ext
    · simpa [editedLetter] using hh
    · simp
  exact xIndex_injective m (pureX_injective (2*m) he)

private theorem source_card (m : ℕ) : (sourceLetters m).card=m := by
  have hinj : Function.Injective (fun j : Fin m=>pureX (xIndex m j)) :=
    (pureX_injective (2*m)).comp (xIndex_injective m)
  rw [sourceLetters,Finset.card_image_of_injective _ hinj]
  simp
private theorem edited_card (m : ℕ) : (editedLetters m).card=m := by
  rw [editedLetters,Finset.card_image_of_injective _ (edited_injective m)]
  simp
private theorem source_zero (m : ℕ) : (0 : Letter (2*m))∉sourceLetters m := by
  simp only [sourceLetters,Finset.mem_image,not_exists,not_and]
  intro j hj h
  exact pureX_ne_zero _ h
private theorem edited_zero (m : ℕ) : (0 : Letter (2*m))∉editedLetters m := by
  simp only [editedLetters,Finset.mem_image,not_exists,not_and]
  intro j hj h
  exact edited_ne_zero _ _ h

private theorem source_edited_disjoint (m : ℕ) : Disjoint (sourceLetters m) (editedLetters m) := by
  apply Finset.disjoint_left.mpr
  intro a ha hb
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨j,hj,he⟩ := Finset.mem_image.mp hb
  exact edited_ne_pureX m j _ he

private theorem pureX_gram {ell : ℕ} (k i j : Fin ell) : localGram (pureX k) i j=0 := by
  simp [localGram]
private theorem firstX_gram {ell : ℕ} (i j : Fin ell) : localGram (firstX ell) i j=0 := by
  simp [localGram]

private def swapLetter (ell : ℕ) : Letter ell ≃ Letter ell where
  toFun a i := ((a i).2,(a i).1)
  invFun a i := ((a i).2,(a i).1)
  left_inv a := by funext i; exact Prod.eta (a i)
  right_inv a := by funext i; exact Prod.eta (a i)

/-- The balanced alphabet Gram is zero by an ACTUAL letter permutation,
not by a guessed parity of a high-dimensional letter count. -/
private theorem balanced_gram_zero (ell : ℕ) (i j : Fin ell) :
    (∑ a : Letter ell,localGram a i j)=0 := by
  have hs := (swapLetter ell).sum_comp (fun a : Letter ell=>(a i).1*(a j).2)
  change (∑ a : Letter ell,(a i).2*(a j).1)=∑ a : Letter ell,(a i).1*(a j).2 at hs
  unfold localGram
  rw [Finset.sum_add_distrib,hs]
  exact CharTwo.add_self_eq_zero _

theorem radiation_total (ell t : ℕ) : (∑ a : Letter ell,radiationCounts ell t a)=t := by
  have hd := Nat.mod_add_div t (4^ell)
  simp only [radiationCounts,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul,Nat.cast_id,letter_card,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  omega

private theorem radiation_gram (ell t : ℕ) (i j : Fin ell) :
    (∑ a : Letter ell,(radiationCounts ell t a : ZMod 2)*localGram a i j)=0 := by
  simp only [radiationCounts,Nat.cast_add,Nat.cast_ite,Nat.cast_zero,add_mul,
    Finset.sum_add_distrib,ite_mul,zero_mul]
  rw [←Finset.mul_sum]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true]
  rw [balanced_gram_zero]
  simp [localGram]

theorem classical_interior_total (ell h b : ℕ) (hell : 0 < ell) (hb : b ≤ h) :
    (∑ a : Letter ell,interiorBase ell h b a)=h := by
  have hfirst := firstX_ne_zero ell hell
  have hletter : Fintype.card {a : Letter ell // a≠0}=4^ell-1 := by
    simpa only [letter_card,Fintype.card_subtype_eq] using
      Fintype.card_subtype_compl (fun a : Letter ell=>a=0)
  have hdiv := Nat.mod_add_div b (4^ell-1)
  have hs : (∑ a : Letter ell,interiorBase ell h b a)=
      (h-b)+(4^ell-1)*(b/(4^ell-1))+b%(4^ell-1) := by
    have hzero : ((Finset.univ : Finset (Letter ell)).filter (fun a=>a=0)).card=1 := by
      have heq : ((Finset.univ : Finset (Letter ell)).filter (fun a=>a=0))={0} := by ext a; simp
      rw [heq,Finset.card_singleton]
    have hnonzero : ((Finset.univ : Finset (Letter ell)).filter (fun a=>a≠0)).card=4^ell-1 := by
      simpa only [Fintype.card_subtype] using hletter
    simp [interiorBase,Finset.sum_add_distrib,Finset.sum_ite,hzero,hnonzero]
  rw [hs]
  omega

private theorem interior_base_zero (ell h b : ℕ) (hell : 0 < ell) : interiorBase ell h b 0=h-b := by
  simp [interiorBase,Ne.symm (firstX_ne_zero ell hell)]

private theorem interior_base_positive (ell h b : ℕ) (hell : 0 < ell)
    (hb : 4^ell-1 ≤ b) (a : Letter ell) (ha : a≠0) : 0 < interiorBase ell h b a := by
  have hd : 0 < 4^ell-1 := by
    have he : (4 : ℕ) ≤ 4^ell := by
      simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 1 ≤ (4 : ℕ)) (by omega : 1 ≤ ell)
    omega
  have hk : 1 ≤ b/(4^ell-1) := (Nat.le_div_iff_mul_le hd).mpr (by simpa using hb)
  simp only [interiorBase,if_neg ha]
  omega

private theorem interior_base_gram (ell h b : ℕ) (i j : Fin ell) :
    (∑ a : Letter ell,(interiorBase ell h b a : ZMod 2)*localGram a i j)=0 := by
  have hf (a : Letter ell) :
      ((if a=0 then h-b else b/(4^ell-1) : ℕ) : ZMod 2)*localGram a i j=
        ((b/(4^ell-1) : ℕ) : ZMod 2)*localGram a i j := by
    by_cases ha : a=0 <;> simp [ha,localGram]
  simp only [interiorBase,Nat.cast_add,add_mul,Finset.sum_add_distrib]
  simp_rw [hf]
  rw [←Finset.mul_sum,balanced_gram_zero,mul_zero]
  simp [Nat.cast_ite,ite_mul,firstX_gram]

private theorem quantum_balance (m h b : ℕ) (hm : 0 < m) (hb : 4^(2*m)-1 ≤ b) (a : Letter (2*m)) :
    quantumCounts m h b a+(if a∈sourceLetters m then 1 else 0)=
      interiorBase (2*m) h b a+(if a∈editedLetters m then 1 else 0) := by
  have hs : (if a∈sourceLetters m then 1 else 0) ≤ interiorBase (2*m) h b a := by
    by_cases ha : a∈sourceLetters m
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
      rw [if_pos ha]
      exact interior_base_positive (2*m) h b (by omega) hb _ (pureX_ne_zero _)
    · simp [ha]
  unfold quantumCounts
  omega

theorem quantum_interior_total (m h b : ℕ) (hm : 0 < m) (hb : 4^(2*m)-1 ≤ b) (hbh : b ≤ h) :
    (∑ a : Letter (2*m),quantumCounts m h b a)=h := by
  have he : (∑ a : Letter (2*m),quantumCounts m h b a)+
      (∑ a : Letter (2*m),if a∈sourceLetters m then 1 else 0)=
      (∑ a : Letter (2*m),interiorBase (2*m) h b a)+
      (∑ a : Letter (2*m),if a∈editedLetters m then 1 else 0) := by
    rw [←Finset.sum_add_distrib,←Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun a _=>quantum_balance m h b hm hb a)
  have hsrc : (∑ a : Letter (2*m),if a∈sourceLetters m then 1 else 0)=(sourceLetters m).card := by simp
  have hdst : (∑ a : Letter (2*m),if a∈editedLetters m then 1 else 0)=(editedLetters m).card := by simp
  rw [hsrc,hdst,source_card,edited_card,classical_interior_total _ _ _ (by omega) hbh] at he
  omega

private theorem quantum_zero (m h b : ℕ) (hm : 0 < m) : quantumCounts m h b 0=h-b := by
  simp only [quantumCounts,if_neg (source_zero m),if_neg (edited_zero m),Nat.sub_zero,Nat.add_zero]
  exact interior_base_zero (2*m) h b (by omega)

private theorem edited_gram_sum (m : ℕ) (i j : Fin (2*m)) :
    (∑ a : Letter (2*m),(if a∈editedLetters m then (1 : ZMod 2) else 0)*localGram a i j)=
      hyperbolicGram m i j := by
  have hs : (Finset.univ : Finset (Letter (2*m))).filter (fun a=>a∈editedLetters m)=editedLetters m := by
    ext a; simp
  simp only [ite_mul,one_mul,zero_mul]
  rw [←Finset.sum_filter,hs,editedLetters,Finset.sum_image (fun a _ b _ h=>edited_injective m h)]
  have hi : i=(hyperbolicIndex m).symm (hyperbolicIndex m i) := ((hyperbolicIndex m).symm_apply_apply i).symm
  have hj : j=(hyperbolicIndex m).symm (hyperbolicIndex m j) := ((hyperbolicIndex m).symm_apply_apply j).symm
  rw [hi,hj]
  generalize hyperbolicIndex m i=ai
  generalize hyperbolicIndex m j=aj
  rcases ai with ⟨bi,di⟩
  rcases aj with ⟨bj,dj⟩
  cases bi <;> cases bj <;>
    simp [editedLetter,localGram,xIndex,zIndex,hyperbolicGram,axisGram,
      (hyperbolicIndex m).symm.injective.eq_iff,Finset.sum_ite_eq,Finset.sum_ite_eq']

private theorem quantum_gram (m h b : ℕ) (hm : 0 < m) (hb : 4^(2*m)-1 ≤ b) (i j : Fin (2*m)) :
    (∑ a : Letter (2*m),(quantumCounts m h b a : ZMod 2)*localGram a i j)=hyperbolicGram m i j := by
  have he : (∑ a : Letter (2*m),(quantumCounts m h b a : ZMod 2)*localGram a i j)+
      (∑ a : Letter (2*m),(if a∈sourceLetters m then (1 : ZMod 2) else 0)*localGram a i j)=
      (∑ a : Letter (2*m),(interiorBase (2*m) h b a : ZMod 2)*localGram a i j)+
      (∑ a : Letter (2*m),(if a∈editedLetters m then (1 : ZMod 2) else 0)*localGram a i j) := by
    rw [←Finset.sum_add_distrib,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a ha
    have hh := congrArg (fun n : ℕ=>(n : ZMod 2)*localGram a i j) (quantum_balance m h b hm hb a)
    simpa only [Nat.cast_add,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,add_mul] using hh
  have hs : (∑ a : Letter (2*m),(if a∈sourceLetters m then (1 : ZMod 2) else 0)*localGram a i j)=0 := by
    apply Finset.sum_eq_zero
    intro a ha
    by_cases hsrc : a∈sourceLetters m
    · obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hsrc
      simp [pureX_gram]
    · simp [hsrc]
  rw [hs,interior_base_gram,edited_gram_sum,add_zero,zero_add] at he
  exact he

variable {W : Type*} [Fintype W] [DecidableEq W]

def HasCounts (ell : ℕ) (I : Finset W) (ci cr : Letter ell→ℕ) (rows : RowTuple W ell) : Prop :=
  histogram (fun w : I=>coordinates ell rows w.val)=ci ∧
    histogram (fun w : ↥(Iᶜ : Finset W)=>coordinates ell rows w.val)=cr

def classicalTarget (m : ℕ) (I : Finset W) (b : ℕ) : Finset (GramTuple W m (isotropicGram m)) :=
  Finset.univ.filter (fun p=>HasCounts m I (interiorBase m I.card b) (radiationCounts m Iᶜ.card) p.val)

def quantumTarget (m : ℕ) (I : Finset W) (b : ℕ) : Finset (GramTuple W (2*m) (hyperbolicGram m)) :=
  Finset.univ.filter (fun p=>HasCounts (2*m) I (quantumCounts m I.card b) (radiationCounts (2*m) Iᶜ.card) p.val)

private theorem histogram_sum {T A M : Type*} [Fintype T] [Fintype A]
    [AddCommMonoid M] (f : T→A) (g : A→M) :
    (∑w : T,g (f w))=∑a : A,histogram f a • g a := by
  calc
    _=∑x : Σ a : A,{w : T // f w=a},g (f x.2.val) :=
      ((Equiv.sigmaFiberEquiv f).sum_comp (fun w=>g (f w))).symm
    _=∑a : A,∑_w : {w : T // f w=a},g a := by
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro a ha
      apply Finset.sum_congr rfl
      intro w hw
      rw [w.property]
    _=_ := by simp only [Finset.sum_const,Finset.card_univ,histogram]

private theorem partition_sum {M : Type*} [AddCommMonoid M] (I : Finset W) (f : W→M) :
    (∑w : W,f w)=(∑w : I,f w.val)+(∑w : ↥(Iᶜ : Finset W),f w.val) := by
  rw [Finset.sum_coe_sort I f,Finset.sum_coe_sort (Iᶜ) f]
  exact (Finset.sum_add_sum_compl I f).symm

private theorem block_gram {ell : ℕ} (I : Finset W) (ci cr : Letter ell→ℕ) (rows : RowTuple W ell)
    (hc : HasCounts ell I ci cr rows) (i j : Fin ell) :
    labelPairing (rows i) (rows j)=
      (∑a : Letter ell,(ci a : ZMod 2)*localGram a i j)+
        (∑a : Letter ell,(cr a : ZMod 2)*localGram a i j) := by
  have hp : labelPairing (rows i) (rows j)=∑w : W,localGram (coordinates ell rows w) i j := by
    simp only [labelPairing_apply,dotProduct,localGram,coordinates,Equiv.coe_fn_mk,←Finset.sum_add_distrib]
  rw [hp,partition_sum I]
  rw [histogram_sum (fun w : I=>coordinates ell rows w.val) (fun a=>localGram a i j),
    histogram_sum (fun w : ↥(Iᶜ : Finset W)=>coordinates ell rows w.val) (fun a=>localGram a i j)]
  have hci (a : Letter ell) : Nat.card {w : I // coordinates ell rows w.val=a}=ci a := by
    simpa only [histogram,←Nat.card_eq_fintype_card] using congrFun hc.1 a
  have hcr (a : Letter ell) : Nat.card {w : ↥(Iᶜ : Finset W) // coordinates ell rows w.val=a}=cr a := by
    simpa only [histogram,←Nat.card_eq_fintype_card] using congrFun hc.2 a
  simp only [histogram,←Nat.card_eq_fintype_card]
  simp_rw [hci,hcr]
  simp only [nsmul_eq_mul]

private theorem counts_support {ell b : ℕ} (I : Finset W) (ci cr : Letter ell→ℕ) (rows : RowTuple W ell)
    (hc : HasCounts ell I ci cr rows) (hsize : (∑a,ci a)=I.card) (hz : ci 0=I.card-b) (hb : b ≤ I.card) :
    (unionSupport ell I rows).card=b := by
  have he : (unionSupport ell I rows).card=∑w : I,if coordinates ell rows w.val≠0 then 1 else 0 := by
    rw [unionSupport,Finset.card_filter]
    exact (Finset.sum_coe_sort I (fun w : W=>if coordinates ell rows w≠0 then (1 : ℕ) else 0)).symm
  rw [he,histogram_sum (fun w : I=>coordinates ell rows w.val) (fun a=>if a≠0 then (1 : ℕ) else 0)]
  have hci (a : Letter ell) : Nat.card {w : I // coordinates ell rows w.val=a}=ci a := by
    simpa only [histogram,←Nat.card_eq_fintype_card] using congrFun hc.1 a
  simp only [histogram,←Nat.card_eq_fintype_card]
  simp_rw [hci]
  have hs : (∑a : Letter ell,ci a)=(∑a ∈ (Finset.univ : Finset (Letter ell)).erase 0,ci a)+ci 0 := by
    exact (Finset.sum_erase_add _ ci (Finset.mem_univ (0 : Letter ell))).symm
  have hn : (∑a : Letter ell,ci a • (if a≠0 then (1 : ℕ) else 0))=
      ∑a ∈ (Finset.univ : Finset (Letter ell)).erase 0,ci a := by
    simp only [nsmul_eq_mul,Nat.cast_id,mul_ite,mul_one,mul_zero]
    rw [←Finset.sum_filter]
    congr 1
    ext a
    simp [and_comm]
  rw [hn]
  rw [hsize,hz] at hs
  omega

private theorem counts_exists (ell : ℕ) (I : Finset W) (ci cr : Letter ell→ℕ)
    (hi : (∑a,ci a)=I.card) (hr : (∑a,cr a)=Iᶜ.card) :
    ∃rows : RowTuple W ell,HasCounts ell I ci cr rows := by
  obtain ⟨⟨fi,hfi⟩⟩ := word_type_nonempty (T:=I) ci (by simpa only [Fintype.card_coe] using hi)
  obtain ⟨⟨fr,hfr⟩⟩ := word_type_nonempty (T:=↥(Iᶜ : Finset W)) cr (by simpa only [Fintype.card_coe] using hr)
  let f : W→Letter ell := fun w=>if hw : w∈I then fi ⟨w,hw⟩ else fr ⟨w,Finset.mem_compl.mpr hw⟩
  let rows := (coordinates (W:=W) ell).symm f
  have hei : (fun w : I=>coordinates ell rows w.val)=fi := by
    funext w
    simp only [rows,Equiv.apply_symm_apply,f,dif_pos w.property]
  have her : (fun w : ↥(Iᶜ : Finset W)=>coordinates ell rows w.val)=fr := by
    funext w
    have hw : w.val∉I := Finset.mem_compl.mp w.property
    simp only [rows,Equiv.apply_symm_apply,f,dif_neg hw]
  exact ⟨rows,by rw [HasCounts,hei,her]; exact ⟨hfi,hfr⟩⟩

private theorem classical_independent (m : ℕ) (hm : 0 < m) (I : Finset W) (b : ℕ)
    (hb : 4^m-1 ≤ b) (rows : RowTuple W m)
    (hc : HasCounts m I (interiorBase m I.card b) (radiationCounts m Iᶜ.card) rows) :
    LinearIndependent (ZMod 2) rows := by
  rw [Fintype.linearIndependent_iff]
  intro coeff hs i
  have hp : 0 < histogram (fun w : I=>coordinates m rows w.val) (pureX i) := by
    rw [hc.1]
    exact interior_base_positive m I.card b hm hb _ (pureX_ne_zero i)
  obtain ⟨⟨w,hw⟩⟩ : Nonempty {w : I // coordinates m rows w.val=pureX i} :=
    Fintype.card_pos_iff.mp hp
  have hval (j : Fin m) : (rows j).1 w.val=if j=i then 1 else 0 := by
    simpa only [coordinates,Equiv.coe_fn_mk,pureX_fst] using congrArg (fun a : Letter m=>(a j).1) hw
  let ev : BinaryLabel W →ₗ[ZMod 2] ZMod 2 :=
    (LinearMap.proj w.val).comp (LinearMap.fst (ZMod 2) (W→ZMod 2) (W→ZMod 2))
  have hev (j : Fin m) : ev (rows j)=if j=i then 1 else 0 := hval j
  have he := congrArg ev hs
  have he' : (∑j,coeff j*(if j=i then (1 : ZMod 2) else 0))=0 := by
    simpa only [map_sum,map_smul,smul_eq_mul,RingHom.id_apply,hev,map_zero] using he
  simpa only [mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true] using he'

private def mate (m : ℕ) (j : Fin (2*m)) : Fin (2*m) :=
  (hyperbolicIndex m).symm (!(hyperbolicIndex m j).1,(hyperbolicIndex m j).2)

private theorem hyperbolic_mate (m : ℕ) (i j : Fin (2*m)) :
    hyperbolicGram m i (mate m j)=if i=j then 1 else 0 := by
  have hi : i=(hyperbolicIndex m).symm (hyperbolicIndex m i) := ((hyperbolicIndex m).symm_apply_apply i).symm
  have hj : j=(hyperbolicIndex m).symm (hyperbolicIndex m j) := ((hyperbolicIndex m).symm_apply_apply j).symm
  rw [hi,hj]
  generalize hyperbolicIndex m i=ai
  generalize hyperbolicIndex m j=aj
  rcases ai with ⟨bi,di⟩
  rcases aj with ⟨bj,dj⟩
  cases bi <;> cases bj <;> simp [hyperbolicGram,mate,axisGram,Prod.mk.injEq,
    (hyperbolicIndex m).symm.injective.eq_iff]

private theorem quantum_independent (m : ℕ) (rows : RowTuple W (2*m))
    (hg : ∀i j,labelPairing (rows i) (rows j)=hyperbolicGram m i j) :
    LinearIndependent (ZMod 2) rows := by
  rw [Fintype.linearIndependent_iff]
  intro coeff hs i
  have he := congrArg (fun v : BinaryLabel W=>labelPairing v (rows (mate m i))) hs
  simp only [map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,map_zero] at he
  simp_rw [hg,hyperbolic_mate] at he
  simpa only [mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true,LinearMap.zero_apply] using he

/-- Explicit counts earn both actual isotropic Gram and independent rows. -/
theorem classical_counts_return (m : ℕ) (hm : 0 < m) (I : Finset W) (b : ℕ)
    (hb : 4^m-1 ≤ b) (hbh : b ≤ I.card) (rows : RowTuple W m)
    (hc : HasCounts m I (interiorBase m I.card b) (radiationCounts m Iᶜ.card) rows) :
    (unionSupport m I rows).card=b ∧ LinearIndependent (ZMod 2) rows ∧
      ∀i j,labelPairing (rows i) (rows j)=isotropicGram m i j := by
  refine ⟨counts_support I _ _ rows hc (classical_interior_total m _ _ hm hbh)
    (interior_base_zero m _ _ hm) hbh,classical_independent m hm I b hb rows hc,?_⟩
  intro i j
  rw [block_gram I _ _ rows hc,interior_base_gram,radiation_gram]
  rfl

/-- Exactly m unit moves earn the actual full hyperbolic Gram; its mates
then earn independence, rather than filtering unsupported tuples away. -/
theorem quantum_counts_return (m : ℕ) (hm : 0 < m) (I : Finset W) (b : ℕ)
    (hb : 4^(2*m)-1 ≤ b) (hbh : b ≤ I.card) (rows : RowTuple W (2*m))
    (hc : HasCounts (2*m) I (quantumCounts m I.card b) (radiationCounts (2*m) Iᶜ.card) rows) :
    (unionSupport (2*m) I rows).card=b ∧ LinearIndependent (ZMod 2) rows ∧
      ∀i j,labelPairing (rows i) (rows j)=hyperbolicGram m i j := by
  have hg (i j : Fin (2*m)) : labelPairing (rows i) (rows j)=hyperbolicGram m i j := by
    rw [block_gram I _ _ rows hc,quantum_gram m _ _ hm hb,radiation_gram,add_zero]
  exact ⟨counts_support I _ _ rows hc (quantum_interior_total m _ _ hm hb hbh) (quantum_zero m _ _ hm) hbh,
    quantum_independent m rows hg,hg⟩

theorem classical_target_nonempty (m : ℕ) (hm : 0 < m) (I : Finset W) (b : ℕ)
    (hb : 4^m-1 ≤ b) (hbh : b ≤ I.card) : (classicalTarget m I b).Nonempty := by
  obtain ⟨rows,hc⟩ := counts_exists m I _ _ (classical_interior_total m _ _ hm hbh) (radiation_total m _)
  let p : GramTuple W m (isotropicGram m) := ⟨rows,(classical_counts_return m hm I b hb hbh rows hc).2⟩
  exact ⟨p,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc⟩⟩

theorem quantum_target_nonempty (m : ℕ) (hm : 0 < m) (I : Finset W) (b : ℕ)
    (hb : 4^(2*m)-1 ≤ b) (hbh : b ≤ I.card) : (quantumTarget m I b).Nonempty := by
  obtain ⟨rows,hc⟩ := counts_exists (2*m) I _ _ (quantum_interior_total m _ _ hm hb hbh) (radiation_total (2*m) _)
  let p : GramTuple W (2*m) (hyperbolicGram m) := ⟨rows,(quantum_counts_return m hm I b hb hbh rows hc).2⟩
  exact ⟨p,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc⟩⟩

theorem classical_target_support (m : ℕ) (hm : 0 < m) (I : Finset W) (b : ℕ)
    (hb : 4^m-1 ≤ b) (hbh : b ≤ I.card) (p : GramTuple W m (isotropicGram m))
    (hp : p∈classicalTarget m I b) : (unionSupport m I p.val).card=b :=
  (classical_counts_return m hm I b hb hbh p.val (Finset.mem_filter.mp hp).2).1

theorem quantum_target_support (m : ℕ) (hm : 0 < m) (I : Finset W) (b : ℕ)
    (hb : 4^(2*m)-1 ≤ b) (hbh : b ≤ I.card) (p : GramTuple W (2*m) (hyperbolicGram m))
    (hp : p∈quantumTarget m I b) : (unionSupport (2*m) I p.val).card=b :=
  (quantum_counts_return m hm I b hb hbh p.val (Finset.mem_filter.mp hp).2).1

end SixBirdsBH.Limits.OptimizedBudget.TupleType
