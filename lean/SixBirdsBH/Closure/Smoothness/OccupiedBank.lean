import SixBirdsBH.Closure.Smoothness.OccupiedNativeInlet
import SixBirdsBH.Closure.Smoothness.ProtectedLocalReturn

/-! Composition of both area pulses, summed over the intervening charge flavor.
No postselection. Every tag, the old cell, and all raw remainders survive. -/
noncomputable section
open scoped Matrix Kronecker
namespace SixBirdsBH.Closure.Smoothness.OccupiedBank
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Replica.Scrambling
open ProtectedSlots OccupiedContact OccupiedNativeInlet ProtectedRecovery FourDReadouts
set_option synthInstance.maxSize 1536
set_option maxHeartbeats 2200000

variable {F : Type} {n : ℕ}

def slot (f r : Qubit) (a : Raw n) (b : Qubit) (s : Debris n) :=
  ∑ j : Qubit, (fire (A₁ n f r) *ᵥ ket (ready f a)) (s.1,j,s.2.1) *
    (fire A₄ *ᵥ ket (occupied j)) (s.2.2,some b)

theorem slot_value (f r : Qubit) (a : Raw n) (b : Qubit) (s : Debris n) :
    slot f r a b s =
      if b = flavor f a ∧ s = waste r a then price a * -Complex.I else 0 := by
  obtain ⟨h,_,_,hv⟩ := both f r a
  unfold slot
  rw [Finset.sum_eq_single (flavor f a)]
  · rw [h,handoff]
    rcases s with ⟨t,c,d⟩
    simp only [ket,Pi.smul_apply,Pi.single_apply,smul_eq_mul,delivered,Prod.mk.injEq,
      Option.some.injEq]
    rw [show (waste r a) = ((waste r a).1,(waste r a).2.1,none) by rw [← hv]]
    simp only [Prod.mk.injEq]
    split_ifs <;> simp_all only [mul_zero,mul_one,zero_mul] <;> tauto
  · intro j _ hj
    rw [h]
    simp [ket,hj]
  · simp

abbrev Remainders (F : Type) (n : ℕ) := Option F → Debris n
abbrev Delivered (F : Type) (n : ℕ) := Word F × Remainders F n

variable (f r : Word F)
def payload (a : Rails F n) : Delivered F n :=
  (fun i => flavor (f i) (a i),fun i => waste (r i) (a i))

theorem injective : Function.Injective (payload (n:=n) f r) := by
  intro a b h
  funext i
  exact distinct (f i) (r i) (congrArg (fun z => (z.1 i,z.2 i)) h)

def blank (r : Word F) : Remainders F n := fun i => (enc (r i),true,none)
def clean (r : Word F) (x : Word F) : Delivered F n := (x,blank r)

theorem on_word (x : Word F) : payload (n:=n) f r (occupy x) = clean r x := by
  change payload f r (fun i => enc (n:=n) (x i)) = _
  simp [payload,waste,enc_energy,clean]
  rfl

variable [Fintype F]

def phase (a : Rails F n) : ℂ := ∏ i, price (a i) * -Complex.I

theorem unit (a : Rails F n) : star (phase a) * phase a = 1 := by
  rw [phase,star_prod,← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro i _
  unfold price
  split <;> simp [Complex.I_mul_I]

def common (F : Type) [Fintype F] : ℂ := (-1) ^ Fintype.card (Option F)

theorem fixed_phase (x : Word F) : phase (n:=n) (occupy x) = common F := by
  change phase (fun i => enc (n:=n) (x i)) = _
  simp [phase,price,enc_energy,Complex.I_mul_I,common]

def D (n : ℕ) : CMatrix (Delivered F n) (Rails F n) :=
  fun y a => ∏ i, slot (f i) (r i) (a i) (y.1 i) (y.2 i)

theorem entry (y : Delivered F n) (a : Rails F n) :
    D f r n y a = if y = payload f r a then phase a else 0 := by
  by_cases h : y = payload f r a
  · subst y
    simp [D,payload,slot_value,phase]
  · rw [if_neg h]
    have hn : ∃ i, ¬ (y.1 i = flavor (f i) (a i) ∧ y.2 i = waste (r i) (a i)) := by
      by_contra! h'
      apply h
      exact Prod.ext (funext fun i => (h' i).1) (funext fun i => (h' i).2)
    obtain ⟨i,hi⟩ := hn
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [slot_value,if_neg hi])

variable [DecidableEq F]

theorem isometry : (D f r n)ᴴ * D f r n = 1 := by
  ext a b
  rw [Matrix.mul_apply,Finset.sum_eq_single (payload f r b)]
  · by_cases he : a=b
    · subst b
      simp [Matrix.conjTranspose_apply,entry]
      exact unit a
    · have h : payload f r b ≠ payload f r a := fun e => he ((injective f r e).symm)
      simp [Matrix.conjTranspose_apply,entry,h,he]
  · intro y _ hy
    rw [entry,if_neg hy,mul_zero]
  · simp

theorem code :
    D f r n * basisEncoding occupy = common F • basisEncoding (clean r) := by
  ext y x
  rw [mul_basisEncoding,entry,on_word,fixed_phase]
  simp [basisEncoding,mul_ite]

#print axioms slot_value
#print axioms injective
#print axioms on_word
#print axioms unit
#print axioms fixed_phase
#print axioms entry
#print axioms isometry
#print axioms code
