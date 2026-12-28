import SixBirdsBH.Closure.Smoothness.ProtectedSlots

/-! From the two canonical rows of each mode to the actual protected
code. Work on the common invariant finite-particle domains. The vectors
carried by the unobserved modes can depend on every logical index.
No product state with those modes is required. -/
noncomputable section
open scoped Matrix Kronecker
namespace SixBirdsBH.Closure.Smoothness.ProtectedModes
open SixBirdsQGGR SixBirdsBH.Evaporation ProtectedSlots

set_option synthInstance.maxSize 512
variable {F V V' : Type} {n : ℕ}
  [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']

abbrev Mode (F : Type) := Option F × Qubit
abbrev Rows (F V : Type) [AddCommGroup V] [Module ℂ V] :=
  Bool → Mode F → V →ₗ[ℂ] V

/-- Two ordered canonical rows give the normalized creation operator. -/
def create (q p : Rows F V) : Rows F V := fun b i =>
  ((1 / Real.sqrt 2 : ℝ) : ℂ) • (q b i - Complex.I • p b i)

def swapRows (U : V →ₗ[ℂ] V') (q : Rows F V) (q' : Rows F V') : Prop :=
  ∀ b i v, U (q b i v) = q' (!b) i (U v)

theorem swap_create (U : V →ₗ[ℂ] V') (q p : Rows F V) (q' p' : Rows F V')
    (hq : swapRows U q q') (hp : swapRows U p p') :
    swapRows U (create q p) (create q' p') := by
  intro b i v
  simp only [create, LinearMap.smul_apply, LinearMap.sub_apply, map_smul, map_sub, hq b i, hp b i]

/-- Successive normalized applications in one oscillator. -/
def number (a : V →ₗ[ℂ] V) : ℕ → V → V
  | 0, v => v
  | k+1, v => ((1 / Real.sqrt (k+1 : ℝ) : ℝ) : ℂ) • a (number a k v)

theorem number_transport (U : V →ₗ[ℂ] V') (a : V →ₗ[ℂ] V) (a' : V' →ₗ[ℂ] V')
    (ha : ∀ v, U (a v) = a' (U v)) (m : ℕ) (v : V) :
    U (number a m v) = number a' m (U v) := by
  induction m with
  | zero => rfl
  | succ k ih => rw [number, number, map_smul, ha, ih]

def bank (a : Rows F V) (b : Bool) (x : Rails F n) (l : List (Mode F)) (v : V) : V :=
  l.foldr (fun i z => number (a b i) (x i.1 i.2).val z) v

theorem bank_transport (U : V →ₗ[ℂ] V') {a : Rows F V} {a' : Rows F V'}
    (ha : swapRows U a a') (b : Bool) (x : Rails F n) (l : List (Mode F)) (v : V) :
    U (bank a b x l v) = bank a' (!b) x l (U v) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    change U (number _ _ (bank a b x l v)) = number _ _ (bank a' (!b) x l (U v))
    rw [number_transport U _ _ (ha b i), ih]

variable [Fintype F] [DecidableEq F]

def enumeration (F : Type) [Fintype F] : List (Mode F) :=
  Finset.univ.toList

/-- On the incoming cut generate P outside M and on the outgoing cut
generate M outside P. This uses precisely the two directions of the
canonical exchange. The seed includes the detached A and flag holder. -/
def incoming {C : Type} (a : Rows F V) (seed : Holder → C → V) (x : Input F n) (c : C) : V :=
  bank a false (occupy (n:=n) x.2.1) (enumeration F)
    (bank a true x.2.2 (enumeration F) (seed x.1 c))

def outgoing {C : Type} (a : Rows F V) (seed : Holder → C → V) (y : Cut F n) (c : C) : V :=
  bank a true y.2.2 (enumeration F)
    (bank a false y.2.1 (enumeration F) (seed y.1 c))

variable {C D : Type} (U : V →ₗ[ℂ] V') (q p : Rows F V) (q' p' : Rows F V')
  (seed : Holder → C → V) (seed' : Holder → D → V') (e : C → D)
  (hq : swapRows U q q') (hp : swapRows U p p')
  (hv : ∀ b c, U (seed b c) = seed' b (e c))

include hq hp hv in
theorem mode_return (x : Input F n) (c : C) :
    U (incoming (create q p) seed x c) = outgoing (create q' p') seed' (held x) (e c) := by
  have ha := swap_create U q p q' p' hq hp
  rw [incoming, bank_transport U ha, bank_transport U ha, hv]
  rfl

include hq hp hv in
/-- The selected canonical equations determine the entire transfer on
these inputs, including logical off-diagonal entries by linearity. The
matrix used for retrieval is derived on every finite occupation block. -/
theorem matrix_return (z : Input F n → ℂ) (c : Input F n → C) :
    U (∑ x, z x • incoming (create q p) seed x (c x)) =
    ∑ y : Cut F n, ∑ x, (path F n y x * z x) • outgoing (create q' p') seed' y (e (c x)) := by
  rw [map_sum, Finset.sum_comm (f:=fun (y : Cut F n) x =>
    (path F n y x * z x) • outgoing (create q' p') seed' y (e (c x)))]
  apply Finset.sum_congr rfl
  intro x _
  rw [map_smul, mode_return U q p q' p' seed seed' e hq hp hv]
  simp [path_entry, ite_mul, ite_smul]

#print axioms swap_create
#print axioms number_transport
#print axioms bank_transport
#print axioms mode_return
#print axioms matrix_return
end SixBirdsBH.Closure.Smoothness.ProtectedModes
