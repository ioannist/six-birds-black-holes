import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.GroupTheory.Perm.DomMulAct
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Tactic

/-! Exact histogram types of ACTUAL finite functions. The multinomial count
is earned from a constructed word, actual site permutations, and their
fiberwise stabilizer, not supplied as a cardinality or transitivity field. -/
noncomputable section
open scoped BigOperators
namespace SixBirdsBH.Limits.OptimizedBudget
attribute [local instance] Classical.propDecidable
variable {T A : Type*} [Fintype T] [DecidableEq T] [Fintype A] [DecidableEq A]

def histogram (f : T→A) (a : A) : ℕ := Fintype.card {t : T // f t=a}

def WordType (T : Type*) [Fintype T] (c : A→ℕ) := {f : T→A // histogram f=c}
instance (c : A→ℕ) : Fintype (WordType T c) := by unfold WordType; infer_instance

theorem histogram_site_permutation (f : T→A) (e : Equiv.Perm T) : histogram (f ∘ e)=histogram f := by
  funext a
  exact Fintype.card_congr (e.subtypeEquiv (fun _=>Iff.rfl))

/-- Equal histograms EARN a site permutation, including empty fibers. -/
theorem word_type_permutation (f g : T→A) (h : histogram f=histogram g) :
    ∃ e : Equiv.Perm T,f ∘ e=g := by
  let E (a : A) : {t : T // g t=a} ≃ {t : T // f t=a} :=
    Fintype.equivOfCardEq (congrFun h a).symm
  refine ⟨Equiv.ofFiberEquiv E,?_⟩
  funext t
  exact Equiv.ofFiberEquiv_map E t

private def sigmaFiberEquiv (c : A→ℕ) (a : A) :
    {x : Σ a : A,Fin (c a) // x.1=a} ≃ Fin (c a) where
  toFun x := by rcases x with ⟨⟨b,i⟩,h⟩; cases h; exact i
  invFun i := ⟨⟨a,i⟩,rfl⟩
  left_inv x := by rcases x with ⟨⟨b,i⟩,h⟩; cases h; rfl
  right_inv _ := rfl

/-- A histogram satisfying the size equation is realized, rather than
assuming a nonempty type class or supplying a representative word. -/
theorem word_type_nonempty (c : A→ℕ) (hsize : (∑a,c a)=Fintype.card T) :
    Nonempty (WordType T c) := by
  let E : T ≃ (Σa : A,Fin (c a)) := Fintype.equivOfCardEq (by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    exact hsize.symm)
  refine ⟨⟨fun t=>(E t).1,?_⟩⟩
  funext a
  change Fintype.card {t : T // (E t).1=a}=c a
  have he := (E.subtypeEquiv (fun _=>Iff.rfl)).trans (sigmaFiberEquiv c a)
  simpa only [Fintype.card_fin] using Fintype.card_congr he

private theorem orbit_histogram_iff (f g : T→A) :
    g∈MulAction.orbit ((Equiv.Perm T)ᵈᵐᵃ) f ↔ histogram g=histogram f := by
  constructor
  · intro h
    obtain ⟨e,he⟩ := MulAction.mem_orbit_iff.mp h
    rw [←he]
    exact histogram_site_permutation f (DomMulAct.mk.symm e)
  · intro h
    obtain ⟨e,he⟩ := word_type_permutation f g h.symm
    apply MulAction.mem_orbit_iff.mpr
    exact ⟨DomMulAct.mk e,he⟩

/-- Exact cardinality n!/product(c_a!), earned for arbitrary finite site and
letter types. If n=0, the unique empty function is correctly counted once. -/
theorem word_type_card (c : A→ℕ) (hsize : (∑a,c a)=Fintype.card T) :
    Fintype.card (WordType T c)=Nat.multinomial Finset.univ c := by
  obtain ⟨⟨f,hf⟩⟩ := word_type_nonempty (T:=T) c hsize
  letI : Fintype ((Equiv.Perm T)ᵈᵐᵃ) := Fintype.ofEquiv (Equiv.Perm T) DomMulAct.mk
  letI : Fintype (MulAction.stabilizer ((Equiv.Perm T)ᵈᵐᵃ) f) := Fintype.ofFinite _
  have ho : Fintype.card (MulAction.orbit ((Equiv.Perm T)ᵈᵐᵃ) f)=
      Fintype.card (WordType T c) := by
    apply Fintype.card_congr
    exact Equiv.subtypeEquivRight (fun g=>by rw [orbit_histogram_iff,hf])
  have hs : Fintype.card (MulAction.stabilizer ((Equiv.Perm T)ᵈᵐᵃ) f)=∏a,(c a).factorial := by
    have E : MulAction.stabilizer ((Equiv.Perm T)ᵈᵐᵃ) f ≃
        {e : Equiv.Perm T // f ∘ e=f} :=
      DomMulAct.mk.symm.subtypeEquiv (fun _=>DomMulAct.mem_stabilizer_iff)
    rw [Fintype.card_congr E,DomMulAct.stabilizer_card]
    change (∏a,(histogram f a).factorial)=∏a,(c a).factorial
    rw [hf]
  have hg : Fintype.card ((Equiv.Perm T)ᵈᵐᵃ)=(Fintype.card T).factorial :=
    (Fintype.card_congr DomMulAct.mk.symm).trans Fintype.card_perm
  have hm := MulAction.card_orbit_mul_card_stabilizer_eq_card_group ((Equiv.Perm T)ᵈᵐᵃ) f
  rw [ho,hs,hg] at hm
  have hn := Nat.multinomial_spec Finset.univ c
  simp only [hsize] at hn
  have hp : 0<∏a,(c a).factorial := Finset.prod_pos (fun a _=>Nat.factorial_pos _)
  apply Nat.eq_of_mul_eq_mul_left hp
  calc
    _=(Fintype.card T).factorial := by simpa only [mul_comm] using hm
    _=_ := hn.symm

end SixBirdsBH.Limits.OptimizedBudget
