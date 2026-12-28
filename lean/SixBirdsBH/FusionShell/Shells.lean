/-
Originally developed for the finite Dyck shell model. The source path below
records provenance. The proof bodies are compiled from the public tree.
Original source: review/exploration/P7_FUSION_SHELL_MODEL_v02/Carrier.lean
-/
import Mathlib.Combinatorics.Enumerative.DyckWord
import SixBirdsBH.Horizon.AreaExpectation

/-! Finite Dyck-word shell carrier.

An actual finite path/sector model for the original P7 declared-model target.
The fibers contain Dyck words, rather than Fin(d) with prescribed dimensions.
The existing T1 graph encoding supplies the center and its actual fiber count.
The area and stationary mass readouts are specified separately from entropy.

The spin-half vacuum-fusion interpretation, independent-level convention, and
geometric spectrum are external model recognition, not new Lean SU(2) results.
No bulk-state, astrophysical temperature, C4 coefficient or first law is claimed.
-/
noncomputable section
open scoped BigOperators Matrix Kronecker

namespace SixBirdsBH.Thermodynamics.FusionShell
open SixBirdsQGGR SixBirdsBH.Horizon

abbrev Fiber (n : ℕ) := {p : DyckWord // p.semilength = n}

theorem fiber_card (n : ℕ) : Fintype.card (Fiber n) = catalan n :=
  DyckWord.card_dyckWord_semilength_eq_catalan n

theorem catalan_positive (n : ℕ) : 0 < catalan n := by
  by_contra hn
  have hz : catalan n = 0 := Nat.eq_zero_of_not_pos hn
  have hp := Nat.centralBinom_pos n
  rw [← succ_mul_catalan_eq_centralBinom n, hz, Nat.mul_zero] at hp
  exact (Nat.lt_irrefl 0) hp

instance fiberNonempty (n : ℕ) : Nonempty (Fiber n) := by
  apply Fintype.card_pos_iff.mp
  rw [fiber_card]
  exact catalan_positive n

def height (p : DyckWord) (i : ℕ) : ℕ :=
  (p.toList.take i).count DyckStep.U - (p.toList.take i).count DyckStep.D

theorem height_start (p : DyckWord) : height p 0 = 0 := by
  simp [height]

theorem height_end (p : DyckWord) : height p p.toList.length = 0 := by
  simp [height, p.count_U_eq_count_D]

theorem height_le_semilength (p : DyckWord) (i : ℕ) :
    height p i ≤ p.semilength := by
  change (p.toList.take i).count DyckStep.U -
    (p.toList.take i).count DyckStep.D ≤ p.toList.count DyckStep.U
  exact (Nat.sub_le _ _).trans ((List.take_sublist i p.toList).count_le DyckStep.U)

theorem fiber_length {n : ℕ} (p : Fiber n) : p.val.toList.length = 2 * n := by
  rw [← DyckWord.two_mul_semilength_eq_length, p.property]

/-- At a declared fixed integer level L >= n none of these paths is cut off.
This is a path statement, not an area/level identification theorem. -/
theorem fiber_height_le_level {n L : ℕ} (hn : n ≤ L) (p : Fiber n) (i : ℕ) :
    height p.val i ≤ L := by
  have hp := height_le_semilength p.val i
  rw [p.property] at hp
  exact hp.trans hn

abbrev Index (K : ℕ) := Fin (K + 1)
abbrev State (K : ℕ) := (i : Index K) × Fiber i.val

instance stateNonempty (K : ℕ) : Nonempty (State K) :=
  ⟨⟨⟨0, Nat.zero_lt_succ K⟩, Classical.choice (fiberNonempty 0)⟩⟩

def sector (K : ℕ) : State K → Index K := Sigma.fst

def sectorFiberEquiv (K : ℕ) (i : Index K) :
    {h : State K // sector K h = i} ≃ Fiber i.val where
  toFun h := by
    rcases h with ⟨⟨j, p⟩, hj⟩
    change j = i at hj
    subst j
    exact p
  invFun p := ⟨⟨i, p⟩, rfl⟩
  left_inv h := by
    rcases h with ⟨⟨j, p⟩, hj⟩
    change j = i at hj
    subst j
    rfl
  right_inv _ := rfl

theorem sector_fiber_card (K : ℕ) (i : Index K) :
    fiberCard (sector K) i = catalan i.val := by
  rw [← sector_fiber_dimension]
  exact (Fintype.card_congr (sectorFiberEquiv K i)).trans (fiber_card i.val)

def encoding (K : ℕ) : CMatrix (State K × Index K) (State K) :=
  sectorEncoding (sector K)

theorem encoding_isometry (K : ℕ) : IsEncoding (encoding K) :=
  sector_encoding_isometry (sector K)

/-- The complete exterior algebra compresses to the declared T1 center. -/
theorem exterior_algebra_exact (K : ℕ) :
    Set.range (fun A : CMatrix (Index K) (Index K) =>
      (encoding K)ᴴ * ((1 : CMatrix (State K) (State K)) ⊗ₖ A) * encoding K) =
      Set.range (sectorDiagonal (sector K)) :=
  sector_exterior_algebra_exact (sector K)

theorem current_sector_iff (K : ℕ) (h j : State K) :
    sectorExterior (sector K) h = sectorExterior (sector K) j ↔
      sector K h = sector K j :=
  sector_current_iff (sector K) h j

def entropy (n : ℕ) : ℝ := Real.log (Fintype.card (Fiber n) : ℝ)

theorem entropy_count (n : ℕ) : entropy n = Real.log (catalan n : ℝ) := by
  rw [entropy, fiber_card]

def shellEntropy (K : ℕ) (i : Index K) : ℝ :=
  Real.log (fiberCard (sector K) i : ℝ)

theorem shell_entropy_return (K : ℕ) (i : Index K) :
    shellEntropy K i = entropy i.val := by
  rw [shellEntropy, sector_fiber_card, entropy_count]

/-- Independent microscopic area quantum: the stated spin-half spectrum.
No coefficient is chosen from the entropy count. -/
def areaQuantum (gamma ellP : ℝ) : ℝ :=
  8 * Real.pi * gamma * Real.sqrt 3 * ellP ^ 2

theorem area_quantum_positive {gamma ellP : ℝ} (hg : 0 < gamma) (hp : 0 < ellP) :
    0 < areaQuantum gamma ellP := by
  unfold areaQuantum
  positivity

def geometricArea (a : ℝ) (n : ℕ) : ℝ := a * (n : ℝ)
def mass (mu : ℝ) (n : ℕ) : ℝ := mu * Real.sqrt (n : ℝ)

/-- The independently supplied stationary relation is an explicit input.
It contains no entropy, Catalan count or temperature conclusion. -/
theorem area_mass_relation (a mu : ℝ) (ha : a = 16 * Real.pi * mu ^ 2) (n : ℕ) :
    geometricArea a n = 16 * Real.pi * mass mu n ^ 2 := by
  unfold geometricArea mass
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n), ha]
  ring

def punctureNumber (n : ℕ) : ℕ := 2 * n
def angularMomentum (_n : ℕ) : ℝ := 0
def electricCharge (_n : ℕ) : ℝ := 0

theorem declared_charges_fixed (m n : ℕ) :
    angularMomentum m = angularMomentum n ∧ electricCharge m = electricCharge n :=
  ⟨rfl, rfl⟩

/-- Exact adjacent mass secant of the ACTUAL counted shell entropy. -/
def beta (mu : ℝ) (n : ℕ) : ℝ :=
  (entropy (n + 1) - entropy n) / (mass mu (n + 1) - mass mu n)

theorem actual_code_secant (K : ℕ) (i j : Index K) (hji : j.val = i.val + 1)
    (mu : ℝ) :
    (shellEntropy K j - shellEntropy K i) / (mass mu j.val - mass mu i.val) =
      beta mu i.val := by
  rw [shell_entropy_return, shell_entropy_return, hji]
  rfl

theorem vacuum_entropy : entropy 0 = 0 := by
  rw [entropy_count, catalan_zero]
  simp

end SixBirdsBH.Thermodynamics.FusionShell

#print axioms SixBirdsBH.Thermodynamics.FusionShell.fiber_card
#print axioms SixBirdsBH.Thermodynamics.FusionShell.catalan_positive
#print axioms SixBirdsBH.Thermodynamics.FusionShell.height_start
#print axioms SixBirdsBH.Thermodynamics.FusionShell.height_end
#print axioms SixBirdsBH.Thermodynamics.FusionShell.height_le_semilength
#print axioms SixBirdsBH.Thermodynamics.FusionShell.fiber_length
#print axioms SixBirdsBH.Thermodynamics.FusionShell.fiber_height_le_level
#print axioms SixBirdsBH.Thermodynamics.FusionShell.sector_fiber_card
#print axioms SixBirdsBH.Thermodynamics.FusionShell.encoding_isometry
#print axioms SixBirdsBH.Thermodynamics.FusionShell.exterior_algebra_exact
#print axioms SixBirdsBH.Thermodynamics.FusionShell.current_sector_iff
#print axioms SixBirdsBH.Thermodynamics.FusionShell.entropy_count
#print axioms SixBirdsBH.Thermodynamics.FusionShell.shell_entropy_return
#print axioms SixBirdsBH.Thermodynamics.FusionShell.area_quantum_positive
#print axioms SixBirdsBH.Thermodynamics.FusionShell.area_mass_relation
#print axioms SixBirdsBH.Thermodynamics.FusionShell.declared_charges_fixed
#print axioms SixBirdsBH.Thermodynamics.FusionShell.actual_code_secant
#print axioms SixBirdsBH.Thermodynamics.FusionShell.vacuum_entropy
