import SixBirdsBH.Closure.Smoothness.OccupiedContact
import SixBirdsBH.Closure.Smoothness.ProtectedSlots

/-! The two local operations in (1328) on the true raw occupation bank.
Invalid inputs keep the occupied fallback, the idle tag and all raw data.
The vacant target is always distinct from the original occupied cell. -/
noncomputable section
open scoped Matrix
namespace SixBirdsBH.Closure.Smoothness.OccupiedNativeInlet
open SixBirdsQGGR SixBirdsBH.Evaporation ProtectedSlots OccupiedContact
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1300000

abbrev Raw (n : ℕ) := Qubit → Fin (n+2)
abbrev Charge := Option Qubit
abbrev Tagged (n : ℕ) := Raw n × Qubit × Bool
abbrev Debris (n : ℕ) := Raw n × Bool × Charge

variable {n : ℕ}
def enc (b : Qubit) : Raw n := fun i => if i = b then 1 else 0
def energy (a : Raw n) : ℕ := ∑ i, (a i).val

theorem enc_injective : Function.Injective (enc (n:=n)) := by
  intro i j h
  have he := congrFun h i
  by_contra hn
  simp [enc,hn] at he

theorem enc_energy (x : Qubit) : energy (enc (n:=n) x) = 1 := by
  simp [energy,enc,apply_ite Fin.val]

theorem one_particle (a : Raw n) : energy a = 1 ↔ ∃ x, a = enc x := by
  refine ⟨?_,by rintro ⟨b,rfl⟩; exact enc_energy b⟩
  intro h
  rw [energy,Fin.sum_univ_two] at h
  by_cases hk : (a 0).val = 1
  · refine ⟨0,?_⟩
    funext j
    fin_cases j <;> apply Fin.ext <;> norm_num [enc] <;> first | omega | (apply Fin.ext; rw [Fin.val_zero]; omega)
  · refine ⟨1,?_⟩
    funext j
    fin_cases j <;> apply Fin.ext <;> norm_num [enc] <;> first | omega | (apply Fin.ext; rw [Fin.val_zero]; omega)

/-- Fixed prepared flavor and fixed one-particle remainder. -/
def ready (f : Qubit) (a : Raw n) : Tagged n := (a,f,false)
def depart (f b : Qubit) : Tagged n := ready f (enc b)
def arrive (r b : Qubit) : Tagged n := (enc r,b,true)
def occupied (b : Qubit) : Charge × Charge := (some b,none)
def delivered (b : Qubit) : Charge × Charge := (none,some b)

def A₁ (n : ℕ) (f r : Qubit) := generator (depart (n:=n) f) (arrive r)
def A₄ := generator occupied delivered

theorem rest (f r : Qubit) (x y : Tagged n) (h : A₁ n f r x y ≠ 0) :
    energy x.1 = energy y.1 := by
  unfold A₁ generator at h
  split_ifs at h with hy
  · obtain ⟨b,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := hy <;>
      simp only [depart,ready,arrive,enc_energy]
  · contradiction

theorem on_code (f r b : Qubit) :
    fire (A₁ n f r) *ᵥ ket (ready f (enc b)) = -Complex.I • ket (arrive r b) := by
  apply active (depart f) (arrive r)
  · intro i j h
    exact enc_injective (congrArg Prod.fst h)
  · intro i j h
    exact congrArg (fun z => z.2.1) h
  · intro i j
    simp [depart,ready,arrive]

theorem off_code (f r : Qubit) (a : Raw n) (h : energy a ≠ 1) :
    fire (A₁ n f r) *ᵥ ket (ready f a) = ket (ready f a) := by
  apply outside
  · intro b k
    exact h ((one_particle a).mpr ⟨b,congrArg Prod.fst k⟩)
  · intro b
    simp [ready,arrive]

theorem handoff (b : Qubit) :
    fire A₄ *ᵥ ket (occupied b) = -Complex.I • ket (delivered b) := by
  apply active occupied delivered
  · intro i j h
    simpa [occupied] using h
  · intro i j h
    simpa [delivered] using h
  · intro i j
    simp [occupied,delivered]

def flavor (f : Qubit) (a : Raw n) : Qubit :=
  if h : ∃ b, a = enc b then h.choose else f

def waste (r : Qubit) (a : Raw n) : Debris n :=
  if energy a = 1 then (enc r,true,none) else (a,false,none)

def price (a : Raw n) : ℂ := if energy a = 1 then -Complex.I else 1

@[simp] theorem flavor_enc (f b : Qubit) : flavor f (enc (n:=n) b) = b := by
  have h : ∃ x, enc (n:=n) b = enc x := ⟨b,rfl⟩
  rw [flavor,dif_pos h]
  exact (enc_injective h.choose_spec).symm

theorem flavor_other (f : Qubit) (a : Raw n) (h : energy a ≠ 1) : flavor f a = f := by
  rw [flavor,dif_neg (mt (one_particle a).mpr h)]

theorem both (f r : Qubit) (a : Raw n) :
    let b := flavor f a
    let s := waste r a
    fire (A₁ n f r) *ᵥ ket (ready f a) = price a • ket (s.1,b,s.2.1) ∧
    fire A₄ *ᵥ ket (occupied b) = -Complex.I • ket (s.2.2,some b) ∧
    energy s.1 = energy a ∧ s.2.2 = none := by
  by_cases h : energy a = 1
  · obtain ⟨b,rfl⟩ := (one_particle a).mp h
    simp only [waste,flavor_enc,enc_energy,price,if_true]
    exact ⟨on_code f r b,handoff b,trivial,trivial⟩
  · simp only [waste,flavor_other f a h,price,if_neg h,one_smul]
    exact ⟨off_code f r a h,handoff f,trivial,trivial⟩

theorem distinct (f r : Qubit) : Function.Injective
    (fun a : Raw n => (flavor f a,waste r a)) := by
  intro a b h
  by_cases ha : energy a = 1 <;> by_cases hb : energy b = 1
  · obtain ⟨x,rfl⟩ := (one_particle a).mp ha
    obtain ⟨y,rfl⟩ := (one_particle b).mp hb
    have hh := congrArg Prod.fst h
    simp only [flavor_enc] at hh
    rw [hh]
  · simp [waste,ha,hb] at h
  · simp [waste,ha,hb] at h
  · simpa only [waste,if_neg ha,if_neg hb] using congrArg (fun z => z.2.1) h

#print axioms enc_injective
#print axioms enc_energy
#print axioms one_particle
#print axioms rest
#print axioms on_code
#print axioms off_code
#print axioms handoff
#print axioms flavor_enc
#print axioms flavor_other
#print axioms both
#print axioms distinct
