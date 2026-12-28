import SixBirdsBH.Closure.Smoothness.HeldReference

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.HeldDiary
open scoped Matrix Kronecker Matrix.Norms.L2Operator InnerProductSpace
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Replica.Scrambling
open SixBirdsBH.Access SixBirdsBH.Recovery
open Filter
open scoped Topology
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 750000
variable {F R J : Type} [Fintype F] [DecidableEq F] [Fintype R] [DecidableEq R]
    [Fintype J] [DecidableEq J] {n m : ℕ} {d η τ t r : ℝ}

open ProtectedSlots
namespace Sectors

variable {B : Type} [Fintype B] [DecidableEq B]
abbrev Occ (B : Type) := B → Qubit → ℕ
abbrev Words (B : Type) := B → Qubit
def bit (a : Qubit) := fun r : Qubit => if r = a then 1 else (0:ℕ)
def up (r a : Qubit) := fun b : Qubit => bit a b + bit r b
def code (x : Words B) : Occ B := fun i => bit (x i)
def next (s : Bool) (i : B) (r : Qubit) (x : Words B) : Occ B :=
  fun k => if k=i then (if s then up r (x i) else 0) else bit (x k)
def level (u : Occ B) (i : B) := u i 0 + u i 1
def gain (s : Bool) (r a : Qubit) : ℝ :=
  Real.sqrt ((bit a r : ℝ) + if s then 1 else 0)
variable {s t : Bool} {i j : B} {r : Qubit} {x y : Words B}

theorem bit_one (a : Qubit) : bit a 0 + bit a 1 = 1 := by
  fin_cases a <;> decide

theorem bit_inj : Function.Injective bit := by
  intro a b h
  by_contra hn
  simpa [bit,hn] using congrFun h a

omit [Fintype B] [DecidableEq B] in
theorem code_one (x : Words B) (i : B) : level (code x) i = 1 := bit_one _

omit [Fintype B] in
theorem shifted (s : Bool) (i : B) (r : Qubit) (x : Words B) (k : B) :
    level (next s i r x) k = if k=i then (if s then 2 else 0) else 1 := by
  by_cases h : k=i
  · subst k
    cases s <;> simp [level,next,up]
    have hp := bit_one (x i)
    have hq := bit_one r
    omega
  · simp [level,next,h,bit_one]

omit [Fintype B] in
theorem different (s : Bool) (i : B) (r : Qubit) (x y : Words B) :
    code y ≠ next s i r x := by
  intro h
  have hh := congrArg (fun z => level z i) h
  cases s <;> simp [code_one,shifted] at hh

omit [Fintype B] in
theorem separate (h : next s i r x = next t j r y) : i = j ∧ s = t := by
  have hh := congrArg (fun z => level z i) h
  by_cases hij : i=j
  · refine ⟨hij,?_⟩
    subst j
    cases s <;> cases t <;> simp [shifted] at hh ⊢
  · cases s <;> simp [shifted,hij] at hh

omit [Fintype B] in
theorem same_word (h : next s i r x = next s i r y)
    (hx : gain s r (x i) ≠ 0) (hy : gain s r (y i) ≠ 0) : x = y := by
  funext k
  have hh := congrFun h k
  by_cases hk : k=i
  · subst k
    cases s
    · by_cases he : r = x i
      · by_cases hf : r = y i
        · exact he.symm.trans hf
        · simp [gain,bit,hf] at hy
      · simp [gain,bit,he] at hx
    · apply bit_inj
      funext a
      simpa [next,up] using congrFun hh a
  · apply bit_inj
    simpa [next,hk] using hh

end Sectors

#print axioms Sectors.bit_one
#print axioms Sectors.bit_inj
#print axioms Sectors.code_one
#print axioms Sectors.shifted
#print axioms Sectors.different
#print axioms Sectors.separate
#print axioms Sectors.same_word
end SixBirdsBH.Closure.Smoothness.HeldDiary
