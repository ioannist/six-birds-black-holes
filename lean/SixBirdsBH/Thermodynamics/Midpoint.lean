import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.LinearCombination

/-! OWNED STANDALONE PROOF ADAPTER, not an unchanged vendored-module import.
Selected upstream declaration bodies are extracted verbatim, with original
file hashes, ranges, and exact extracted-body hashes in SOURCE_SELECTION.json.
Imports/namespaces are assembled here. PaperAdditions3's duplicate private
transpose_pair helper is omitted; its identical Interconnection helper is reused.
All state, matrix and quadratic-positivity types remain rational as upstream.
The new black-hole finite port witness below is owned finite construction.
-/
noncomputable section
open scoped BigOperators Matrix
namespace SixBirdsBH.Thermodynamics

/- EXTRACT Core.lean; original lines 75-93; see SOURCE_SELECTION.json. -/
def IsSkew {n : Type*} (J : Matrix n n ℚ) : Prop := J.transpose = -J

/-- D3-D4: symmetric storage and a skew coupling matrix. -/
structure HamiltonianData (n : Type*) [Fintype n] [DecidableEq n] where
  S : Matrix n n ℚ
  J : Matrix n n ℚ
  symmetric : S.transpose = S
  skew : IsSkew J

/-- D3-D4: the Hamiltonian generator `J S`. -/
def HamiltonianData.generator {n : Type*} [Fintype n] [DecidableEq n]
    (D : HamiltonianData n) : Matrix n n ℚ := D.J * D.S

/-- D3-D4: quadratic storage `xᵀ S x / 2`. -/
def quadraticStorage {n : Type*} [Fintype n] [DecidableEq n]
    (S : Matrix n n ℚ) (x : n → ℚ) : ℚ :=
  (dotProduct x (S.mulVec x)) / 2

/- EXTRACT Core.lean; original lines 98-101; see SOURCE_SELECTION.json. -/
def cayleyDenominator {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℚ) : Matrix n n ℚ := 1 - (1 / 2 : ℚ) • A

/- EXTRACT General/Interconnection.lean; original lines 31-49; see SOURCE_SELECTION.json. -/
private theorem transpose_pair {n : Type*} [Fintype n] [DecidableEq n]
    (K : Matrix n n ℚ) (x y : n → ℚ) :
    dotProduct x (K.mulVec y) = dotProduct (K.transpose.mulVec x) y := by
  rw [Matrix.dotProduct_mulVec]
  congr 1
  simpa only [Matrix.transpose_transpose] using
    (Matrix.vecMul_transpose K.transpose x)

/-- D3-T3.3: every skew interconnection has zero internal supply. -/
theorem T3_3_skew_supply {m : Type*} [Fintype m] [DecidableEq m]
    (K : Matrix m m ℚ) (hK : IsSkew K) (y : m → ℚ) :
    dotProduct y (K.mulVec y) = 0 := by
  have h := transpose_pair K y y
  rw [hK] at h
  rw [Matrix.neg_mulVec, neg_dotProduct, dotProduct_comm (K.mulVec y) y] at h
  linarith

/- EXTRACT General/Balance.lean; original lines 6-17; see SOURCE_SELECTION.json. -/
private theorem symmetric_pair {n : Type*} [Fintype n] [DecidableEq n]
    (S : Matrix n n ℚ) (hS : S.transpose = S) (x y : n → ℚ) :
    dotProduct x (S.mulVec y) = dotProduct y (S.mulVec x) := by
  calc
    dotProduct x (S.mulVec y) = dotProduct (S.transpose.mulVec x) y := by
      rw [Matrix.dotProduct_mulVec]
      congr 1
      simpa only [Matrix.transpose_transpose] using
        (Matrix.vecMul_transpose S.transpose x)
    _ = dotProduct y (S.mulVec x) := by rw [hS, dotProduct_comm]

/- EXTRACT General/Balance.lean; original lines 50-71; see SOURCE_SELECTION.json. -/
/-- Polarization: the midpoint gradient pairs with the finite state change. -/
theorem quadratic_midpoint_difference {n : Type*} [Fintype n] [DecidableEq n]
    (S : Matrix n n ℚ) (hS : S.transpose = S)
    (x y : n → ℚ) :
    quadraticStorage S y - quadraticStorage S x =
      dotProduct (S.mulVec ((x + y) / 2)) (y - x) := by
  have hm : ((x + y) / 2 : n → ℚ) = (1 / 2 : ℚ) • (x + y) := by
    ext i
    simp [Pi.add_apply, Pi.div_apply, Pi.smul_apply]
    ring
  rw [hm, Matrix.mulVec_smul, Matrix.mulVec_add]
  simp only [smul_dotProduct, dotProduct_sub, add_dotProduct]
  have hcross := symmetric_pair S hS x y
  unfold quadraticStorage
  rw [dotProduct_comm (S.mulVec x) y,
      dotProduct_comm (S.mulVec y) x,
      dotProduct_comm (S.mulVec y) y, dotProduct_comm (S.mulVec x) x]
  dsimp only [smul_eq_mul]
  linear_combination (1 / 2 : ℚ) * hcross

/- EXTRACT General/PaperAdditions2.lean; original lines 9-76; see SOURCE_SELECTION.json. -/
/-- The explicit midpoint solution for arbitrary rational state and input matrices. -/
def midpointSolution {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] (A : Matrix n n ℚ) (B : Matrix n m ℚ)
    (x : n → ℚ) (u : m → ℚ) : n → ℚ :=
  (cayleyDenominator A)⁻¹.mulVec
    ((1 + (1 / 2 : ℚ) • A).mulVec x + B.mulVec u)

private theorem midpoint_linear_iff {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] (A : Matrix n n ℚ) (B : Matrix n m ℚ)
    (x y : n → ℚ) (u : m → ℚ) :
    y = x + A.mulVec ((x + y) / 2) + B.mulVec u ↔
      (cayleyDenominator A).mulVec y =
        (1 + (1 / 2 : ℚ) • A).mulVec x + B.mulVec u := by
  have hm : ((x + y) / 2 : n → ℚ) = (1 / 2 : ℚ) • (x + y) := by
    ext i
    simp [Pi.div_apply, Pi.smul_apply]
    ring
  have hid : (cayleyDenominator A).mulVec y -
      ((1 + (1 / 2 : ℚ) • A).mulVec x + B.mulVec u) =
      y - (x + A.mulVec ((x + y) / 2) + B.mulVec u) := by
    rw [hm]
    ext i
    simp [cayleyDenominator, Matrix.sub_mulVec, Matrix.add_mulVec,
      Matrix.smul_mulVec, Matrix.mulVec_smul, Matrix.mulVec_add,
      Pi.smul_apply, Pi.add_apply, Pi.sub_apply]
    ring
  constructor
  · intro h
    apply sub_eq_zero.mp
    rw [hid]
    exact sub_eq_zero.mpr h
  · intro h
    apply sub_eq_zero.mp
    rw [← hid]
    exact sub_eq_zero.mpr h

/-- Under exactly the denominator determinant receipt, the midpoint equation
is equivalent to equality with its explicit inverse-matrix solution. -/
theorem midpoint_equation_iff_solution {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] (A : Matrix n n ℚ) (B : Matrix n m ℚ)
    (hdet : (cayleyDenominator A).det ≠ 0)
    (x y : n → ℚ) (u : m → ℚ) :
    y = x + A.mulVec ((x + y) / 2) + B.mulVec u ↔ y = midpointSolution A B x u := by
  rw [midpoint_linear_iff]
  have hu : IsUnit (cayleyDenominator A).det := isUnit_iff_ne_zero.mpr hdet
  constructor
  · intro h
    have hh := congrArg (fun z => (cayleyDenominator A)⁻¹.mulVec z) h
    dsimp only at hh
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec] at hh
    exact hh
  · intro h
    rw [h, midpointSolution, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu,
      Matrix.one_mulVec]

/-- Every state and input have exactly one midpoint successor whenever
`det (I - A/2) ≠ 0`; no Hamiltonian or symmetry premise is needed. -/
theorem midpoint_existsUnique {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] (A : Matrix n n ℚ) (B : Matrix n m ℚ)
    (hdet : (cayleyDenominator A).det ≠ 0) (x : n → ℚ) (u : m → ℚ) :
    _root_.ExistsUnique (fun y : n → ℚ =>
      y = x + A.mulVec ((x + y) / 2) + B.mulVec u) := by
  refine ⟨midpointSolution A B x u,
    (midpoint_equation_iff_solution A B hdet x _ u).mpr rfl, ?_⟩
  intro y hy
  exact (midpoint_equation_iff_solution A B hdet x y u).mp hy

/- EXTRACT General/PaperAdditions3.lean; original lines 6-51; see SOURCE_SELECTION.json. -/
/-- Quadratic nonnegativity over ℚ, with symmetry specified separately. -/
def QuadraticPositiveSemidefinite {n : Type*} [Fintype n]
    (R : Matrix n n ℚ) : Prop :=
  ∀ v : n → ℚ, 0 ≤ dotProduct v (R.mulVec v)

/-- Strict quadratic positivity over ℚ, without an implicit symmetry premise. -/
def QuadraticPositiveDefinite {n : Type*} [Fintype n]
    (S : Matrix n n ℚ) : Prop :=
  ∀ v : n → ℚ, v ≠ 0 → 0 < dotProduct v (S.mulVec v)

/-- A dissipative extension of D3-D5/D3-D6: drift `(J − R) S`. -/
structure DissipativeSystem (n m : Type*) [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] extends HamiltonianData n where
  R : Matrix n n ℚ
  resistance_symmetric : R.transpose = R
  B : Matrix n m ℚ

def DissipativeSystem.drift {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] (D : DissipativeSystem n m) : Matrix n n ℚ :=
  (D.J - D.R) * D.S

def DissipativeSystem.output {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] (D : DissipativeSystem n m) (v : n → ℚ) : m → ℚ :=
  D.B.transpose.mulVec (D.S.mulVec v)

def DissipativeSystem.supply {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] (D : DissipativeSystem n m)
    (v : n → ℚ) (u : m → ℚ) : ℚ := dotProduct (D.output v) u

def DissipativeSystem.loss {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] (D : DissipativeSystem n m) (v : n → ℚ) : ℚ :=
  dotProduct v ((D.S * D.R * D.S).mulVec v)

/-- An exact dissipative midpoint equation, retaining the input and both states. -/
structure DissipativeMidpointStep {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] (D : DissipativeSystem n m) where
  before : n → ℚ
  after : n → ℚ
  input : m → ℚ
  equation : after = before + D.drift.mulVec ((before + after) / 2) + D.B.mulVec input

def DissipativeMidpointStep.midpoint {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] {D : DissipativeSystem n m}
    (s : DissipativeMidpointStep D) : n → ℚ := (s.before + s.after) / 2

/- EXTRACT General/PaperAdditions3.lean; original lines 58-158; see SOURCE_SELECTION.json. -/
/-- The loss is the resistance quadratic form applied to the storage gradient. -/
theorem DissipativeSystem.loss_eq {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] (D : DissipativeSystem n m) (v : n → ℚ) :
    D.loss v = dotProduct (D.S.mulVec v) (D.R.mulVec (D.S.mulVec v)) := by
  unfold loss
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, transpose_pair, D.symmetric]

/-- Paper addition 3.1: algebraic supply minus dissipative loss. -/
theorem dissipative_algebraic_balance {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] (D : DissipativeSystem n m)
    (v : n → ℚ) (u : m → ℚ) :
    dotProduct (D.S.mulVec v) (D.drift.mulVec v + D.B.mulVec u) =
      D.supply v u - D.loss v := by
  rw [DissipativeSystem.drift, ← Matrix.mulVec_mulVec, Matrix.sub_mulVec,
    dotProduct_add, dotProduct_sub, T3_3_skew_supply D.J D.skew]
  rw [D.loss_eq]
  have hb : dotProduct (D.S.mulVec v) (D.B.mulVec u) = D.supply v u := by
    unfold DissipativeSystem.supply DissipativeSystem.output
    rw [Matrix.dotProduct_mulVec]
    congr 1
    simpa only [Matrix.transpose_transpose] using
      (Matrix.vecMul_transpose D.B.transpose (D.S.mulVec v))
  rw [hb]
  ring

/-- Paper addition 3.1(a): exact balance for every dissipative midpoint step. -/
theorem dissipative_midpoint_balance {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] (D : DissipativeSystem n m)
    (s : DissipativeMidpointStep D) :
    quadraticStorage D.S s.after - quadraticStorage D.S s.before =
      D.supply s.midpoint s.input - D.loss s.midpoint := by
  rw [quadratic_midpoint_difference D.S D.symmetric]
  have heq : s.after - s.before = D.drift.mulVec s.midpoint + D.B.mulVec s.input := by
    unfold DissipativeMidpointStep.midpoint
    calc
      s.after - s.before =
          (s.before + D.drift.mulVec ((s.before + s.after) / 2) +
            D.B.mulVec s.input) - s.before := congrArg (fun v => v - s.before) s.equation
      _ = _ := by abel
  rw [heq]
  exact dissipative_algebraic_balance D s.midpoint s.input

/-- Paper addition 3.1(b): nonnegative resistance makes every step passive. -/
theorem dissipative_midpoint_passivity {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] (D : DissipativeSystem n m)
    (hR : QuadraticPositiveSemidefinite D.R) (s : DissipativeMidpointStep D) :
    quadraticStorage D.S s.after - quadraticStorage D.S s.before ≤
      D.supply s.midpoint s.input := by
  rw [dissipative_midpoint_balance]
  have h := hR (D.S.mulVec s.midpoint)
  rw [← D.loss_eq] at h
  linarith

/-- The midpoint at an adjoining pair of states of a time-indexed run. -/
def runMidpoint {n : Type*} (x : ℕ → n → ℚ) (t : ℕ) : n → ℚ :=
  (x t + x (t + 1)) / 2

/-- Paper addition 3.1(c): the exact ledger over any finite run of length `N`. -/
theorem dissipative_finite_ledger {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] (D : DissipativeSystem n m)
    (x : ℕ → n → ℚ) (u : ℕ → m → ℚ) (N : ℕ)
    (hstep : ∀ t < N, x (t + 1) =
      x t + D.drift.mulVec (runMidpoint x t) + D.B.mulVec (u t)) :
    quadraticStorage D.S (x N) - quadraticStorage D.S (x 0) =
      (∑ t ∈ Finset.range N, D.supply (runMidpoint x t) (u t)) -
      ∑ t ∈ Finset.range N, D.loss (runMidpoint x t) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hprev := ih (fun t ht => hstep t (Nat.lt_succ_of_lt ht))
    let s : DissipativeMidpointStep D := ⟨x N, x (N + 1), u N, hstep N (by omega)⟩
    have hlast := dissipative_midpoint_balance D s
    change quadraticStorage D.S (x (N + 1)) - quadraticStorage D.S (x N) =
      D.supply (runMidpoint x N) (u N) - D.loss (runMidpoint x N) at hlast
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    linarith

/-- Paper addition 3.1(d): persistent midpoint storage forces a supply floor.
No sign assumption on `h₀` is needed. -/
theorem dissipative_persistence_floor {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] (D : DissipativeSystem n m)
    (x : ℕ → n → ℚ) (u : ℕ → m → ℚ) (N : ℕ) (ε h₀ : ℚ)
    (hε : 0 ≤ ε)
    (hcoercive : ∀ v : n → ℚ, ε * dotProduct v (D.S.mulVec v) ≤ D.loss v)
    (hstorage : ∀ t < N, h₀ ≤ quadraticStorage D.S (runMidpoint x t))
    (hstep : ∀ t < N, x (t + 1) =
      x t + D.drift.mulVec (runMidpoint x t) + D.B.mulVec (u t)) :
    quadraticStorage D.S (x N) - quadraticStorage D.S (x 0) + 2 * ε * h₀ * N ≤
      ∑ t ∈ Finset.range N, D.supply (runMidpoint x t) (u t) := by
  have hlower : ∀ t ∈ Finset.range N, 2 * ε * h₀ ≤ D.loss (runMidpoint x t) := by
    intro t ht
    have he := mul_le_mul_of_nonneg_left (hstorage t (Finset.mem_range.mp ht)) hε
    have hc := hcoercive (runMidpoint x t)
    unfold quadraticStorage at he
    linarith
  have hsum := Finset.sum_le_sum hlower
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have hledger := dissipative_finite_ledger D x u N hstep
  nlinarith

/- EXTRACT General/PaperAdditions5.lean; original lines 129-209; see SOURCE_SELECTION.json. -/
/-- Positive storage and nonnegative resistance exclude a kernel of the
dissipative midpoint denominator. -/
theorem dissipative_cayley_denominator_nonzero {n m : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (D : DissipativeSystem n m) (hS : QuadraticPositiveDefinite D.S)
    (hR : QuadraticPositiveSemidefinite D.R) : (cayleyDenominator D.drift).det ≠ 0 := by
  have hker : ∀ v : n → ℚ, (cayleyDenominator D.drift).mulVec v = 0 → v = 0 := by
    intro v hv
    have heq : v = (1 / 2 : ℚ) • (D.J - D.R).mulVec (D.S.mulVec v) := by
      simpa only [cayleyDenominator, DissipativeSystem.drift, Matrix.sub_mulVec,
        Matrix.one_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, sub_eq_zero] using hv
    have hq : dotProduct v (D.S.mulVec v) =
        -(1 / 2 : ℚ) * dotProduct (D.S.mulVec v) (D.R.mulVec (D.S.mulVec v)) := by
      calc
        dotProduct v (D.S.mulVec v) =
            dotProduct ((1 / 2 : ℚ) • (D.J - D.R).mulVec (D.S.mulVec v))
              (D.S.mulVec v) := congrArg (fun z => dotProduct z (D.S.mulVec v)) heq
        _ = _ := by
          rw [smul_dotProduct, Matrix.sub_mulVec, sub_dotProduct,
            dotProduct_comm (D.J.mulVec (D.S.mulVec v)) (D.S.mulVec v),
            T3_3_skew_supply D.J D.skew,
            dotProduct_comm (D.R.mulVec (D.S.mulVec v)) (D.S.mulVec v)]
          simp only [smul_eq_mul]
          ring
    have hnonpos : dotProduct v (D.S.mulVec v) ≤ 0 := by
      rw [hq]
      have hp := hR (D.S.mulVec v)
      linarith
    by_contra hv0
    exact not_lt_of_ge hnonpos (hS v hv0)
  have hinj : Function.Injective (cayleyDenominator D.drift).mulVec := by
    intro v w hvw
    apply sub_eq_zero.mp
    apply hker
    rw [Matrix.mulVec_sub, hvw, sub_self]
  exact isUnit_iff_ne_zero.mp
    ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.mulVec_injective_iff_isUnit.mp hinj))

/-- Every state and input have a unique dissipative midpoint successor under
positive storage and nonnegative resistance, with no supplied determinant premise. -/
theorem dissipative_midpoint_existsUnique {n m : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (D : DissipativeSystem n m) (hS : QuadraticPositiveDefinite D.S)
    (hR : QuadraticPositiveSemidefinite D.R) (x : n → ℚ) (u : m → ℚ) :
    _root_.ExistsUnique (fun y : n → ℚ =>
      y = x + D.drift.mulVec ((x + y) / 2) + D.B.mulVec u) :=
  midpoint_existsUnique D.drift D.B (dissipative_cayley_denominator_nonzero D hS hR) x u

/-- The actual dissipative step, using the existing explicit inverse-matrix solution. -/
def solvedDissipativeMidpointStep {n m : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (D : DissipativeSystem n m) (hS : QuadraticPositiveDefinite D.S)
    (hR : QuadraticPositiveSemidefinite D.R) (x : n → ℚ) (u : m → ℚ) :
    DissipativeMidpointStep D where
  before := x
  after := midpointSolution D.drift D.B x u
  input := u
  equation := (midpoint_equation_iff_solution D.drift D.B
    (dissipative_cayley_denominator_nonzero D hS hR) x _ u).mpr rfl

/-- For fixed state and input, the whole dissipative midpoint-step record is unique. -/
theorem dissipative_midpointStep_existsUnique {n m : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (D : DissipativeSystem n m) (hS : QuadraticPositiveDefinite D.S)
    (hR : QuadraticPositiveSemidefinite D.R) (x : n → ℚ) (u : m → ℚ) :
    _root_.ExistsUnique (fun s : DissipativeMidpointStep D => s.before = x ∧ s.input = u) := by
  refine ⟨solvedDissipativeMidpointStep D hS hR x u, ⟨rfl, rfl⟩, ?_⟩
  intro s hs
  have ha : s.after = midpointSolution D.drift D.B x u := by
    have he := (midpoint_equation_iff_solution D.drift D.B
      (dissipative_cayley_denominator_nonzero D hS hR) s.before s.after s.input).mp s.equation
    simpa only [hs.1, hs.2] using he
  cases s with
  | mk before after input equation =>
    change before = x ∧ input = u at hs
    rcases hs with ⟨rfl, rfl⟩
    change after = midpointSolution D.drift D.B before input at ha
    subst after
    rfl

/- EXTRACT General/PaperAdditions5.lean; original lines 209-286; see SOURCE_SELECTION.json. -/
namespace EndpointStorageCounterexample

/-- The scalar dissipative system `S=R=B=1`, `J=0`, with drift `−1`. -/
def system : DissipativeSystem (Fin 1) (Fin 1) where
  S := 1
  J := 0
  symmetric := Matrix.transpose_one
  skew := by simp [IsSkew]
  R := 1
  resistance_symmetric := Matrix.transpose_one
  B := 1

def state (t : ℕ) : Fin 1 → ℚ := fun _ => (-1 : ℚ) ^ t
def input (t : ℕ) : Fin 1 → ℚ := (-2 : ℚ) • state t

theorem drift_eq : system.drift = -1 := by
  simp [system, DissipativeSystem.drift]

theorem state_succ (t : ℕ) : state (t + 1) = -state t := by
  ext i
  simp [state, pow_succ]

theorem runMidpoint_zero (t : ℕ) : runMidpoint state t = 0 := by
  rw [runMidpoint, state_succ]
  ext i
  simp [Pi.div_apply]

/-- Every round is an actual dissipative midpoint step of the scalar system. -/
def step (t : ℕ) : DissipativeMidpointStep system where
  before := state t
  after := state (t + 1)
  input := input t
  equation := by
    change state (t + 1) = state t + system.drift.mulVec (runMidpoint state t) +
      system.B.mulVec (input t)
    rw [runMidpoint_zero, Matrix.mulVec_zero]
    simp only [system, Matrix.one_mulVec, add_zero]
    rw [state_succ]
    ext i
    simp only [input, Pi.smul_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul]
    ring

theorem step_midpoint_zero (t : ℕ) : (step t).midpoint = 0 :=
  runMidpoint_zero t

theorem supply_zero (t : ℕ) : system.supply (step t).midpoint (input t) = 0 := by
  rw [step_midpoint_zero]
  simp [DissipativeSystem.supply, DissipativeSystem.output]

theorem endpoint_storage (t : ℕ) : quadraticStorage system.S (state t) = 1 / 2 := by
  have hs : (-1 : ℚ) ^ t * (-1 : ℚ) ^ t = 1 := by
    rw [← mul_pow]
    norm_num
  simp [system, quadraticStorage, dotProduct, state, hs]

/-- The domination premise of the persistence floor holds with `ε=1`, as equality. -/
theorem domination_one (v : Fin 1 → ℚ) :
    (1 : ℚ) * dotProduct v (system.S.mulVec v) ≤ system.loss v := by
  simp [system, DissipativeSystem.loss]

/-- Every positive midpoint storage floor fails at every round. -/
theorem positive_midpoint_floor_fails (h₀ : ℚ) (hh₀ : 0 < h₀) (t : ℕ) :
    ¬ h₀ ≤ quadraticStorage system.S (runMidpoint state t) := by
  rw [runMidpoint_zero]
  simpa [quadraticStorage] using not_le_of_gt hh₀

/-- Endpoint storage stays positive forever while all midpoint supplies vanish;
coercivity holds, but the positive midpoint-storage premise does not. -/
theorem endpoint_storage_without_supply :
    (∀ t, (step t).midpoint = 0 ∧ system.supply (step t).midpoint (input t) = 0 ∧
      quadraticStorage system.S (state t) = 1 / 2) ∧
    (∀ v : Fin 1 → ℚ, (1 : ℚ) * dotProduct v (system.S.mulVec v) ≤ system.loss v) ∧
    (∀ h₀ : ℚ, 0 < h₀ → ∀ t, ¬ h₀ ≤ quadraticStorage system.S (runMidpoint state t)) := by
  exact ⟨fun t => ⟨step_midpoint_zero t, supply_zero t, endpoint_storage t⟩,
    domination_one, positive_midpoint_floor_fails⟩

end EndpointStorageCounterexample

/-- Owned direct consequence of imported passivity: an exact zero-supply
step cannot increase storage. This pays the remaining finite zero-supply clause. -/
theorem dissipative_zero_supply_nonincrease {n m : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (D : DissipativeSystem n m) (hR : QuadraticPositiveSemidefinite D.R)
    (s : DissipativeMidpointStep D) (hs : D.supply s.midpoint s.input=0) :
    quadraticStorage D.S s.after≤quadraticStorage D.S s.before := by
  have hp := dissipative_midpoint_passivity D hR s
  rw [hs] at hp
  exact sub_nonpos.mp hp

/-- Zero accretion input is a concrete sufficient condition for zero supply. -/
theorem dissipative_zero_input_nonincrease {n m : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (D : DissipativeSystem n m) (hR : QuadraticPositiveSemidefinite D.R)
    (s : DissipativeMidpointStep D) (hu : s.input=0) :
    quadraticStorage D.S s.after≤quadraticStorage D.S s.before := by
  apply dissipative_zero_supply_nonincrease D hR s
  simp [DissipativeSystem.supply,hu]

end SixBirdsBH.Thermodynamics

namespace SixBirdsBH.Thermodynamics.PortControls
open SixBirdsBH.Thermodynamics

/-- The original Dictionary prototype with an explicit accretion port. -/
def system : DissipativeSystem (Fin 2) (Fin 1) where
  S := 1
  J := !![0,-1;1,0]
  symmetric := Matrix.transpose_one
  skew := by
    change (!![0,-1;1,0] : Matrix (Fin 2) (Fin 2) ℚ).transpose = -!![0,-1;1,0]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num
  R := (1/2 : ℚ) • 1
  resistance_symmetric := by simp
  B := fun i _ => ![1,0] i

def state : Fin 2 → ℚ := ![2/5,4/5]
def input : Fin 1 → ℚ := fun _ => 1

theorem storage_positive : QuadraticPositiveDefinite system.S := by
  intro v hv
  change 0 < dotProduct v ((1 : Matrix (Fin 2) (Fin 2) ℚ).mulVec v)
  rw [Matrix.one_mulVec]
  simp only [dotProduct,Fin.sum_univ_two]
  have he : ∃ i,v i≠0 := by
    by_contra! hn
    exact hv (funext hn)
  obtain ⟨i,hi⟩ := he
  fin_cases i
  · change v 0≠0 at hi
    have hp : 0<v 0*v 0 := mul_self_pos.mpr hi
    linarith [mul_self_nonneg (v 1)]
  · change v 1≠0 at hi
    have hp : 0<v 1*v 1 := mul_self_pos.mpr hi
    linarith [mul_self_nonneg (v 0)]

theorem resistance_nonnegative : QuadraticPositiveSemidefinite system.R := by
  intro v
  change 0 ≤ dotProduct v (((1/2 : ℚ) • (1 : Matrix (Fin 2) (Fin 2) ℚ)).mulVec v)
  simp only [Matrix.smul_mulVec,Matrix.one_mulVec,dotProduct,Fin.sum_univ_two,
    Pi.smul_apply,smul_eq_mul]
  nlinarith [sq_nonneg (v 0),sq_nonneg (v 1)]

/-- A genuine midpoint solution, with both endpoint states and the input fixed. -/
def stationaryStep : DissipativeMidpointStep system where
  before := state
  after := state
  input := input
  equation := by
    have hm : (state+state)/2=state := by
      ext i
      fin_cases i <;> norm_num [state,Pi.div_apply]
    change state=state+system.drift.mulVec ((state+state)/2)+system.B.mulVec input
    rw [hm]
    ext i
    fin_cases i <;>
      norm_num [state,input,system,DissipativeSystem.drift,Matrix.sub_mulVec,Matrix.smul_mulVec,
        Matrix.one_mulVec,Matrix.mulVec,Matrix.mul_apply,Matrix.vecHead,Matrix.vecTail,
        dotProduct,Fin.sum_univ_succ,Pi.add_apply,Pi.div_apply]

theorem stationary_midpoint : stationaryStep.midpoint=state := by
  ext i
  fin_cases i <;> norm_num [stationaryStep,DissipativeMidpointStep.midpoint,state,Pi.div_apply]

theorem storage_value : quadraticStorage system.S state=2/5 := by
  norm_num [system,quadraticStorage,state,dotProduct,Fin.sum_univ_succ]

theorem supply_value : system.supply state input=2/5 := by
  norm_num [system,DissipativeSystem.supply,DissipativeSystem.output,input,state,
    Matrix.mulVec,dotProduct,Fin.sum_univ_succ]

theorem loss_value : system.loss state=2/5 := by
  norm_num [system,DissipativeSystem.loss,state,Matrix.mul_apply,Matrix.mulVec,
    dotProduct,Fin.sum_univ_succ]

theorem loss_exact_coercivity (v : Fin 2 → ℚ) :
    system.loss v=(1/2 : ℚ)*dotProduct v (system.S.mulVec v) := by
  simp [system,DissipativeSystem.loss,Matrix.mul_apply,Matrix.mulVec,dotProduct,
    Fin.sum_univ_succ] <;> ring

theorem domination (v : Fin 2 → ℚ) :
    (1/2 : ℚ)*dotProduct v (system.S.mulVec v)≤system.loss v := by
  rw [loss_exact_coercivity]

/-- No determinant premise is supplied: positivity proves invertibility. -/
theorem actual_denominator_invertible : (cayleyDenominator system.drift).det≠0 :=
  dissipative_cayley_denominator_nonzero system storage_positive resistance_nonnegative

theorem actual_midpoint_unique : _root_.ExistsUnique (fun y : Fin 2 → ℚ =>
    y=state+system.drift.mulVec ((state+y)/2)+system.B.mulVec input) :=
  dissipative_midpoint_existsUnique system storage_positive resistance_nonnegative state input

theorem solved_step_is_stationary :
    (solvedDissipativeMidpointStep system storage_positive resistance_nonnegative state input).after=state := by
  have he := (midpoint_equation_iff_solution system.drift system.B actual_denominator_invertible
    state state input).mp stationaryStep.equation
  exact he.symm

def runState (_t : ℕ) : Fin 2 → ℚ := state
def runInput (_t : ℕ) : Fin 1 → ℚ := input

theorem run_midpoint (t : ℕ) : runMidpoint runState t=state := by
  ext i
  fin_cases i <;> norm_num [runMidpoint,runState,state,Pi.div_apply]

theorem run_step (t : ℕ) : runState (t+1)=runState t+
    system.drift.mulVec (runMidpoint runState t)+system.B.mulVec (runInput t) := by
  exact stationaryStep.equation

theorem actual_finite_ledger (N : ℕ) :
    quadraticStorage system.S (runState N)-quadraticStorage system.S (runState 0)=
      (∑ t ∈ Finset.range N,system.supply (runMidpoint runState t) (runInput t))-
      ∑ t ∈ Finset.range N,system.loss (runMidpoint runState t) :=
  dissipative_finite_ledger system runState runInput N (fun t _ => run_step t)

theorem actual_persistence_floor (N : ℕ) :
    quadraticStorage system.S (runState N)-quadraticStorage system.S (runState 0)+
      2*(1/2 : ℚ)*(2/5)*N≤∑ t ∈ Finset.range N,system.supply (runMidpoint runState t) (runInput t) := by
  apply dissipative_persistence_floor system runState runInput N (1/2) (2/5)
  · norm_num
  · exact domination
  · intro t _
    simp only [run_midpoint,storage_value,le_refl]
  · exact fun t _ => run_step t

/-- All N steps attain the persistence floor exactly: input supply and
radiative loss are both 2/5 each round while storage remains 2/5. -/
theorem actual_persistence_equality (N : ℕ) :
    (∑ t ∈ Finset.range N,system.supply (runMidpoint runState t) (runInput t))=
      quadraticStorage system.S (runState N)-quadraticStorage system.S (runState 0)+
        2*(1/2 : ℚ)*(2/5)*N := by
  simp only [run_midpoint,runInput,supply_value,runState,storage_value,
    Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  ring

/-- Dropping resistance positivity can make the Cayley denominator singular,
even with symmetric positive storage and zero skew generator. -/
def negativeResistance : DissipativeSystem (Fin 2) (Fin 1) where
  S := 1
  J := 0
  symmetric := Matrix.transpose_one
  skew := by simp [IsSkew]
  R := (-2 : ℚ) • 1
  resistance_symmetric := by simp
  B := 0

theorem negative_resistance_denominator_zero : cayleyDenominator negativeResistance.drift=0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [negativeResistance,DissipativeSystem.drift,cayleyDenominator,
      Matrix.mul_apply,Fin.sum_univ_succ]

theorem negative_resistance_singular : (cayleyDenominator negativeResistance.drift).det=0 := by
  rw [negative_resistance_denominator_zero]
  exact Matrix.det_zero ⟨0⟩

theorem negative_resistance_not_nonnegative : ¬QuadraticPositiveSemidefinite negativeResistance.R := by
  intro hp
  have h := hp (![1,0] : Fin 2 → ℚ)
  norm_num [negativeResistance,Matrix.mulVec,dotProduct,Fin.sum_univ_succ] at h

#print axioms SixBirdsBH.Thermodynamics.dissipative_zero_input_nonincrease
#print axioms actual_midpoint_unique
#print axioms actual_finite_ledger
#print axioms actual_persistence_floor
#print axioms actual_persistence_equality
#print axioms negative_resistance_singular
#print axioms SixBirdsBH.Thermodynamics.EndpointStorageCounterexample.endpoint_storage_without_supply
end SixBirdsBH.Thermodynamics.PortControls
