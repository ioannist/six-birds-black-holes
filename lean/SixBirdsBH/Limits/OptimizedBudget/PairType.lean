import SixBirdsBH.Limits.OptimizedBudget.PairBall
import Mathlib.Data.Fintype.EquivFin

/-! An explicit ODD-parity pair type on the actual Pauli-pair carrier.
Radiation and interior compositions are concrete integer tables. Their
histograms alone earn global anticommutation and exact interior union size;
no target-success, parity or projection-uniformity field is supplied. -/
noncomputable section
open scoped BigOperators
namespace SixBirdsBH.Limits.OptimizedBudget.PairType
attribute [local instance] Classical.propDecidable
open SixBirdsBH.Evaporation SixBirdsBH.Decoding.PartialCut
open SixBirdsBH.Limits.EarlyClassical

private theorem sum_zmod_two {M : Type*} [AddCommMonoid M] (f : ZMod 2→M) :
    (∑ a : ZMod 2,f a)=f 0+f 1 := by
  have hu : (Finset.univ : Finset (ZMod 2))={0,1} := by
    ext a
    simp only [Finset.mem_univ,Finset.mem_insert,Finset.mem_singleton,true_iff]
    exact binary_scalar_zero_or_one a
  rw [hu,Finset.sum_insert (by simp),Finset.sum_singleton]

abbrev Letter := (ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2)
def x0 : Letter := ((1,0),(0,0))
def xz : Letter := ((1,0),(0,1))
def localPairing (a : Letter) : ZMod 2 := a.1.1*a.2.2 + a.1.2*a.2.1

def radiationCounts (t : ℕ) (a : Letter) : ℕ :=
  t/16 + if a=0 then t%16 else 0

def interiorCounts (h b : ℕ) (a : Letter) : ℕ :=
  if a=0 then h-b else if a=x0 then b/15+b%15-1 else if a=xz then b/15+1 else b/15

theorem radiation_total (t : ℕ) : (∑ a : Letter,radiationCounts t a)=t := by
  simp [radiationCounts,Letter,Fintype.sum_prod_type,sum_zmod_two]
  omega

theorem radiation_parity (t : ℕ) :
    (∑ a : Letter,(radiationCounts t a : ZMod 2)*localPairing a)=0 := by
  have h8 : (8 : ZMod 2)=0 := by decide
  simp [radiationCounts,localPairing,Letter,Fintype.sum_prod_type,sum_zmod_two]
  <;> ring_nf <;> norm_num [h8] <;> exact Or.inr h8

/-- Every nonzero site is charged once; the X0 -> XZ adjustment preserves it. -/
theorem interior_totals (h b : ℕ) (hb : 15≤b) (hbh : b≤h) :
    (∑ a : Letter,interiorCounts h b a)=h ∧
    (∑ a : Letter,if a≠0 then interiorCounts h b a else 0)=b := by
  have hk : 1≤b/15 := by omega
  constructor <;>
    simp [interiorCounts,x0,xz,Letter,Fintype.sum_prod_type,sum_zmod_two] <;> omega

/-- Exactly 6k+1 locally anticommuting letters: the ENTIRE type is odd. -/
theorem interior_parity (h b : ℕ) :
    (∑ a : Letter,(interiorCounts h b a : ZMod 2)*localPairing a)=1 := by
  have h8 : (8 : ZMod 2)=0 := by decide
  simp [interiorCounts,x0,xz,localPairing,Letter,Fintype.sum_prod_type,sum_zmod_two]
  <;> ring_nf <;> norm_num [h8] <;> exact Or.inr h8

def histogram {T : Type*} [Fintype T] (f : T → Letter) (a : Letter) : ℕ :=
  Fintype.card {w : T // f w=a}

/-- Finite disintegration by actual letter fibers, used for support and parity. -/
theorem histogram_sum {T M : Type*} [Fintype T] [AddCommMonoid M]
    (f : T → Letter) (g : Letter → M) :
    (∑ w : T,g (f w)) = ∑ a : Letter,histogram f a • g a := by
  calc
    _ = ∑ s : Σ a : Letter,{w : T // f w=a},g (f s.2.val) :=
      ((Equiv.sigmaFiberEquiv f).sum_comp (fun w => g (f w))).symm
    _ = ∑ a : Letter,∑ w : {w : T // f w=a},g a := by
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro w _
      rw [w.property]
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,histogram]

private def sigmaLetterFiber (counts : Letter → ℕ) (a : Letter) :
    {s : Σ a : Letter,Fin (counts a) // s.1=a} ≃ Fin (counts a) where
  toFun s := s.property ▸ s.val.2
  invFun i := ⟨⟨a,i⟩,rfl⟩
  left_inv s := by rcases s with ⟨⟨a',i⟩,h⟩; cases h; rfl
  right_inv _ := rfl

/-- A concrete finite-carrier construction, with no assumed histogram word. -/
theorem histogram_exists {T : Type*} [Fintype T] (counts : Letter → ℕ)
    (htotal : (∑ a : Letter,counts a)=Fintype.card T) :
    ∃ f : T → Letter,∀a,histogram f a=counts a := by
  have hc : Fintype.card T=Fintype.card (Σ a : Letter,Fin (counts a)) := by
    rw [Fintype.card_sigma]
    simpa only [Fintype.card_fin] using htotal.symm
  let e : T ≃ Σ a : Letter,Fin (counts a) := Fintype.equivOfCardEq hc
  let f : T → Letter := fun w => (e w).1
  refine ⟨f,?_⟩
  intro a
  let ef : {w : T // f w=a} ≃ {s : Σ a : Letter,Fin (counts a) // s.1=a} :=
    e.subtypeEquiv (fun _ => Iff.rfl)
  rw [histogram,Fintype.card_congr ef,Fintype.card_congr (sigmaLetterFiber counts a),Fintype.card_fin]

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- The ordinary wire-only chart between literal four-bit letters and pair labels. -/
def coordinates : PairBall.PairLabel W ≃ (W → Letter) where
  toFun p w := ((p.1.1 w,p.1.2 w),(p.2.1 w,p.2.2 w))
  invFun f := ((fun w => (f w).1.1,fun w => (f w).1.2),
    (fun w => (f w).2.1,fun w => (f w).2.2))
  left_inv p := by rcases p with ⟨⟨a,b⟩,⟨c,d⟩⟩; rfl
  right_inv f := by funext w; rfl

def HasCounts (I : Finset W) (b : ℕ) (p : PairBall.PairLabel W) : Prop :=
  ∀ a : Letter,
    histogram (fun w : I => coordinates p w.val) a = interiorCounts I.card b a ∧
    histogram (fun w : ↥(Iᶜ : Finset W) => coordinates p w.val) a = radiationCounts Iᶜ.card a

/-- The target is an actual finite set of global anticommuting Pauli pairs.
Nonemptiness is proved below by constructing a word with the two histograms. -/
def target (I : Finset W) (b : ℕ) : Finset (AntiPair W) :=
  Finset.univ.filter (fun p => HasCounts I b p.val)

private theorem union_support_sum (I : Finset W) (p : PairBall.PairLabel W) :
    (PairBall.unionSupport I p).card =
      ∑ w : I,if coordinates p w.val≠0 then 1 else 0 := by
  have he : PairBall.unionSupport I p = I.filter (fun w => coordinates p w≠0) := by
    ext w
    simp [PairBall.unionSupport,interiorSupport,coordinates,Prod.mk.injEq,not_and_or]
    <;> tauto
  rw [he,Finset.card_filter]
  exact (Finset.sum_coe_sort I (fun w : W=>if coordinates p w≠0 then (1 : ℕ) else 0)).symm

private theorem pairing_sum (p : PairBall.PairLabel W) :
    labelPairing p.1 p.2 = ∑ w : W,localPairing (coordinates p w) := by
  simp only [labelPairing_apply,dotProduct,localPairing,coordinates]
  rw [← Finset.sum_add_distrib]
  rfl

private theorem partition_sum {M : Type*} [AddCommMonoid M]
    (I : Finset W) (f : W → M) :
    (∑ w : W,f w) = (∑ w : I,f w.val)+(∑ w : ↥(Iᶜ : Finset W),f w.val) := by
  rw [Finset.sum_coe_sort I f,Finset.sum_coe_sort (Iᶜ) f]
  exact (Finset.sum_add_sum_compl I f).symm

/-- Both properties are earned on the actual global pair, solely from its tables. -/
theorem counts_return (I : Finset W) (b : ℕ) (hb : 15≤b) (hbh : b≤I.card)
    (p : PairBall.PairLabel W) (hp : HasCounts I b p) :
    (PairBall.unionSupport I p).card=b ∧ labelPairing p.1 p.2=1 := by
  have hi (a : Letter) := (hp a).1
  have hr (a : Letter) := (hp a).2
  constructor
  · rw [union_support_sum,histogram_sum (fun w : I=>coordinates p w.val)
      (fun a : Letter=>if a≠0 then (1 : ℕ) else 0)]
    simp_rw [hi]
    simpa only [nsmul_eq_mul,mul_ite,mul_one,mul_zero] using (interior_totals I.card b hb hbh).2
  · rw [pairing_sum,partition_sum I]
    rw [histogram_sum,histogram_sum]
    simp_rw [hi,hr]
    simpa only [nsmul_eq_mul,interior_parity,radiation_parity,add_zero]

/-- Form a global physical word by filling the actual selected/complement wires. -/
theorem counts_exists (I : Finset W) (b : ℕ) (hb : 15≤b) (hbh : b≤I.card) :
    ∃ p : PairBall.PairLabel W,HasCounts I b p := by
  obtain ⟨fi,hfi⟩ := histogram_exists (T:=I) (interiorCounts I.card b)
    (by simpa only [Fintype.card_coe] using (interior_totals I.card b hb hbh).1)
  obtain ⟨fr,hfr⟩ := histogram_exists (T:=↥(Iᶜ : Finset W)) (radiationCounts Iᶜ.card)
    (by simpa only [Fintype.card_coe] using radiation_total Iᶜ.card)
  let f : W → Letter := fun w => if h : w∈I then fi ⟨w,h⟩ else fr ⟨w,Finset.mem_compl.mpr h⟩
  let p : PairBall.PairLabel W := coordinates.symm f
  have hei : (fun w : I => coordinates p w.val) = fi := by
    funext w
    simp only [p,Equiv.apply_symm_apply,f,dif_pos w.property]
  have her : (fun w : ↥(Iᶜ : Finset W) => coordinates p w.val) = fr := by
    funext w
    have hw : w.val∉I := Finset.mem_compl.mp w.property
    simp only [p,Equiv.apply_symm_apply,f,dif_neg hw]
  refine ⟨p,?_⟩
  intro a
  exact ⟨by rw [hei]; exact hfi a,by rw [her]; exact hfr a⟩

theorem target_nonempty (I : Finset W) (b : ℕ) (hb : 15≤b) (hbh : b≤I.card) :
    (target I b).Nonempty := by
  obtain ⟨p,hp⟩ := counts_exists I b hb hbh
  let a : AntiPair W := ⟨p,(counts_return I b hb hbh p hp).2⟩
  exact ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩⟩

theorem target_support (I : Finset W) (b : ℕ) (hb : 15≤b) (hbh : b≤I.card)
    (p : AntiPair W) (hp : p∈target I b) :
    (PairBall.unionSupport I p.val).card=b :=
  (counts_return I b hb hbh p.val (Finset.mem_filter.mp hp).2).1

end SixBirdsBH.Limits.OptimizedBudget.PairType
