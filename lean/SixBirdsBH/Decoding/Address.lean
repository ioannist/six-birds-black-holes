import SixBirdsBH.Decoding.Memory.Bound
import SixBirdsBH.Access.IslandGrowth

/-! Actual controlled-address unitary and original diary target. There are
K=n+1 data bits and one Fin K address register. The K=2^r subfamily admits a
binary-address interpretation; no native Clifford-schedule identity is claimed.
The decoder interface is a single complete address-blind data channel followed
by complete address-indexed continuation channels. All retained modes belong
to H. This file does not infer a gate/time or geometric lower bound. -/
noncomputable section
open scoped BigOperators Matrix
namespace SixBirdsBH.Decoding.Address
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
open SixBirdsBH.Decoding.Memory
variable (n : Nat)
abbrev Data := Fin (n+1) → Bool
abbrev History := Data n × Fin (n+1)

def transport : History n ≃ History n where
  toFun h := (h.1 ∘ Equiv.swap 0 h.2,h.2)
  invFun h := (h.1 ∘ Equiv.swap 0 h.2,h.2)
  left_inv h := by
    apply Prod.ext
    · funext i
      change h.1 (Equiv.swap 0 h.2 (Equiv.swap 0 h.2 i))=h.1 i
      rw [Equiv.swap_apply_self]
    · rfl
  right_inv h := by
    apply Prod.ext
    · funext i
      change h.1 (Equiv.swap 0 h.2 (Equiv.swap 0 h.2 i))=h.1 i
      rw [Equiv.swap_apply_self]
    · rfl

def sourceChannel : KrausFamily (History n) (History n) Unit := reindexFamily (transport n)
def sourceMatrix : CMatrix (History n) (History n) := (sourceChannel n).op ()

theorem actual_source_is_unitary :
    (sourceMatrix n)ᴴ*sourceMatrix n=1 ∧ sourceMatrix n*(sourceMatrix n)ᴴ=1 := by
  have h : (sourceMatrix n)ᴴ*sourceMatrix n=1 := by
    simpa only [sourceMatrix,Fintype.sum_unique] using (sourceChannel n).complete
  exact ⟨h,Matrix.mul_eq_one_comm.mp h⟩

def publicData (h : History n) : Data n := (transport n h).1
def publicAddress (h : History n) : Fin (n+1) := (transport n h).2
def diary (h : History n) : Bool := h.1 0

theorem original_diary_from_actual_output (h : History n) :
    publicData n h (publicAddress n h)=diary n h := by
  change h.1 (Equiv.swap 0 h.2 h.2)=h.1 0
  rw [Equiv.swap_apply_right]

theorem actual_source_density (h : History n) :
    (sourceChannel n).apply (basisState h)=basisState (transport n h) :=
  SixBirdsBH.Access.IslandGrowth.reindex_basis_return (transport n) h

theorem product_basis_data_marginal (x : Data n) (a : Fin (n+1)) :
    (basisState (x,a)).marginalRight=basisState x := by
  apply density_ext
  ext p q
  by_cases hp : p=x <;> by_cases hq : q=x <;>
    simp [Density.marginalRight,partialTraceRight,basisState,Density.pure,
      Matrix.vecMulVec,Prod.mk.injEq,hp,hq,ite_and]

def dataDensity (h : History n) : Density (Data n) :=
  ((sourceChannel n).apply (basisState h)).marginalRight

theorem actual_prefix_source_return (h : History n) :
    dataDensity n h=basisState (publicData n h) := by
  rw [dataDensity,actual_source_density]
  exact product_basis_data_marginal n _ _

def bitPOVM : FinitePOVM Bool Bool where
  effect b := (basisState b).matrix
  positive b := (basisState b).positive
  complete := by
    ext i j
    cases i <;> cases j <;>
      norm_num [basisState,Density.pure,Matrix.vecMulVec,Fintype.sum_bool,Matrix.one_apply]

/-- Correctness is on the original transported physical histories and diary,
not a supplied family of memory effects or orthogonal source descriptions. -/
def Correct {H : Type*} [Fintype H] [DecidableEq H]
    {PIndex : Type*} [Fintype PIndex] {K : Fin (n+1) → Type*} [∀a,Fintype (K a)]
    (P : KrausFamily (Data n) H PIndex)
    (D : ∀a,KrausFamily H Bool (K a)) : Prop :=
  ∀ h : History n,outcomeProbability bitPOVM true
    ((D (publicAddress n h)).apply (P.apply (dataDensity n h)))=Memory.bitValue (diary n h)

/-- Inverting the actual source supplies a physical history for EVERY data
word/future address. The closed two-stage decoder then supplies the exact
responses used by the independently proved quantum dimension theorem. -/
theorem actual_source_charged_memory_bound {H : Type*} [Fintype H] [DecidableEq H]
    {PIndex : Type*} [Fintype PIndex] {K : Fin (n+1) → Type*} [∀a,Fintype (K a)]
    (P : KrausFamily (Data n) H PIndex)
    (D : ∀a,KrausFamily H Bool (K a)) (hcorrect : Correct n P D) :
    2^(n+1)≤Fintype.card H := by
  apply reachable_CPTP_memory_dimension (n+1) P D (fun _ => bitPOVM)
  intro x a
  let h := (transport n).symm (x,a)
  have he : transport n h=(x,a) := (transport n).apply_symm_apply (x,a)
  have hd : publicData n h=x := congrArg Prod.fst he
  have ha : publicAddress n h=a := congrArg Prod.snd he
  have ht : diary n h=x a := (original_diary_from_actual_output n h).symm.trans (by rw [hd,ha])
  have hc := hcorrect h
  rw [actual_prefix_source_return,hd,ha,ht] at hc
  exact hc

/-- Full output has a semantic diary factor, independent of the memory cost. -/
theorem actual_full_semantic_factor :
    ∃ f : History n → Bool,∀ h,f (transport n h)=diary n h :=
  ⟨fun p => p.1 p.2,original_diary_from_actual_output n⟩

#print axioms actual_source_is_unitary
#print axioms original_diary_from_actual_output
#print axioms actual_source_density
#print axioms product_basis_data_marginal
#print axioms actual_prefix_source_return
#print axioms actual_source_charged_memory_bound
#print axioms actual_full_semantic_factor
end SixBirdsBH.Decoding.Address
