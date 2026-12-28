import SixBirdsBH.Horizon.SharedNative
import Mathlib.Data.Fintype.EquivFin
import Mathlib.LinearAlgebra.Matrix.Hermitian

/-! Finite microcanonical shells on the accepted shared-center code.

The radial coordinate counts a positive number of interior qubits; the second
coordinate is a separately retained charge label. Interior entropy uses natural
logarithms. Every sector also has an actual exterior qubit, which is excluded
from the interior microcanonical count. Geometric area has an independent free
scale `a`. No mass, temperature, first law or physical area coefficient is
inferred in this leaf. Geometry supplies an independent mass readout later.

All code, catalog, exterior and native-cut returns below instantiate accepted
graph-isometry results. No entropy path or desired thermodynamic law is an
input. Source only: root owns compiler checks and routine repairs.
-/
noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder

namespace SixBirdsBH.Thermodynamics.Shells
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Horizon

abbrev Sector (K C : ℕ) := Fin (K+1) × Fin (C+1)

def quanta {K C : ℕ} (s : Sector K C) : ℕ := s.1.val+1
abbrev Interior {K C : ℕ} (s : Sector K C) := Fin (2^quanta s)
abbrev Exterior {K C : ℕ} (_s : Sector K C) := Fin 2

instance interiorNonempty {K C : ℕ} (s : Sector K C) : Nonempty (Interior s) :=
  ⟨⟨0, pow_pos (by decide : 0 < (2 : ℕ)) _⟩⟩

theorem quanta_positive {K C : ℕ} (s : Sector K C) : 0 < quanta s := by
  simp [quanta]

theorem interior_card {K C : ℕ} (s : Sector K C) :
    Fintype.card (Interior s) = 2^quanta s := Fintype.card_fin _

theorem interior_card_positive {K C : ℕ} (s : Sector K C) :
    0 < Fintype.card (Interior s) := by
  rw [interior_card]
  exact pow_pos (by decide) _

theorem interior_card_at_least_two {K C : ℕ} (s : Sector K C) :
    2 ≤ Fintype.card (Interior s) := by
  rw [interior_card]
  simp only [quanta, pow_succ]
  have hp : 0 < 2^s.1.val := pow_pos (by decide) _
  omega

theorem exterior_card {K C : ℕ} (s : Sector K C) :
    Fintype.card (Exterior s) = 2 := Fintype.card_fin _

/-- The degeneracy is the actual computational basis of `quanta s` qubits,
not a separately supplied entropy coefficient. -/
def qubitBasisEquiv {K C : ℕ} (s : Sector K C) :
    (Fin (quanta s) → Fin 2) ≃ Interior s :=
  Fintype.equivFinOfCardEq (by simp)

def entropy {K C : ℕ} (s : Sector K C) : ℝ :=
  Real.log (Fintype.card (Interior s))

/-- Area is declared independently of entropy, with a free unit/scale. -/
def area {K C : ℕ} (a : ℝ) (s : Sector K C) : ℝ := a * quanta s

theorem entropy_quanta {K C : ℕ} (s : Sector K C) :
    entropy s = (quanta s : ℝ) * Real.log 2 := by
  rw [entropy, interior_card, Nat.cast_pow, Real.log_pow]
  norm_num

theorem entropy_positive {K C : ℕ} (s : Sector K C) : 0 < entropy s := by
  rw [entropy_quanta]
  exact mul_pos (by exact_mod_cast quanta_positive s) (Real.log_pos (by norm_num))

theorem area_positive {K C : ℕ} (a : ℝ) (ha : 0 < a) (s : Sector K C) :
    0 < area a s :=
  mul_pos ha (by exact_mod_cast quanta_positive s)

/-- A coefficient identity with the free scale visible; this does not select
the gravitational value of `a` or identify entropy with radiation entropy. -/
theorem entropy_area_scaled {K C : ℕ} (a : ℝ) (s : Sector K C) :
    a * entropy s = Real.log 2 * area a s := by
  rw [entropy_quanta, area]
  ring

def lower {K C : ℕ} (r : Fin K) (q : Fin (C+1)) : Sector K C := (r.castSucc,q)
def upper {K C : ℕ} (r : Fin K) (q : Fin (C+1)) : Sector K C := (r.succ,q)

theorem charge_label_fixed {K C : ℕ} (r : Fin K) (q : Fin (C+1)) :
    (upper r q).2 = (lower r q).2 := rfl

theorem quanta_step {K C : ℕ} (r : Fin K) (q : Fin (C+1)) :
    quanta (upper r q) = quanta (lower r q)+1 := by
  simp [quanta, upper, lower, Nat.add_assoc]

theorem entropy_step {K C : ℕ} (r : Fin K) (q : Fin (C+1)) :
    entropy (upper r q) - entropy (lower r q) = Real.log 2 := by
  rw [entropy_quanta, entropy_quanta, quanta_step]
  push_cast
  ring

theorem area_step {K C : ℕ} (a : ℝ) (r : Fin K) (q : Fin (C+1)) :
    area a (upper r q) - area a (lower r q) = a := by
  simp only [area, quanta_step, Nat.cast_add, Nat.cast_one]
  ring

def interiorLaw {K C : ℕ} (s : Sector K C) : FiniteLaw (Interior s) :=
  FiniteLaw.uniform _

theorem interior_uniform_entropy {K C : ℕ} (s : Sector K C) :
    (interiorLaw s).entropy = entropy s := uniform_entropy

/-- Counting the entire logical shell is a different operation and includes
the exterior qubit. Its additional log 2 is not interior entropy. -/
theorem whole_shell_log_card {K C : ℕ} (s : Sector K C) :
    Real.log (Fintype.card (Interior s × Exterior s)) = entropy s + Real.log 2 := by
  have hn : (Fintype.card (Interior s) : ℝ) ≠ 0 := by
    exact_mod_cast ne_of_gt (interior_card_positive s)
  rw [Fintype.card_prod, Nat.cast_mul, exterior_card]
  norm_num only [Nat.cast_ofNat]
  rw [Real.log_mul hn (by norm_num : (2 : ℝ) ≠ 0)]
  rfl

abbrev Logical (K C : ℕ) := SharedLogical (Interior (K:=K) (C:=C)) Exterior
abbrev PhysicalInterior (K C : ℕ) := SharedInterior (Interior (K:=K) (C:=C))
abbrev PhysicalExterior (K C : ℕ) := SharedExterior (Exterior (K:=K) (C:=C))

instance physicalInteriorNonempty (K C : ℕ) : Nonempty (PhysicalInterior K C) :=
  ⟨⟨(0,0), ⟨0, pow_pos (by decide : 0 < (2 : ℕ)) _⟩⟩⟩

instance physicalExteriorNonempty (K C : ℕ) : Nonempty (PhysicalExterior K C) :=
  ⟨⟨(0,0),0⟩⟩

def code {K C : ℕ} :
    CMatrix (PhysicalInterior K C × PhysicalExterior K C) (Logical K C) :=
  sharedCenterEncoding Interior Exterior

theorem code_isometry {K C : ℕ} : IsEncoding (code (K:=K) (C:=C)) :=
  shared_center_encoding_isometry Interior Exterior

def catalog {K C : ℕ} (x : Logical K C) :
    Density (PhysicalInterior K C × PhysicalExterior K C) :=
  sharedCenterCatalog Interior Exterior x

theorem catalog_basis {K C : ℕ} (x : Logical K C) :
    catalog x = basisState (sharedCenterPlacement Interior Exterior x) :=
  shared_center_catalog_basis Interior Exterior x

def catalogCurrent {K C : ℕ} (x : Logical K C) : Density (PhysicalExterior K C) :=
  ((catalog x).reindex (Equiv.prodComm _ _)).marginalRight

theorem catalog_current_return {K C : ℕ} (x : Logical K C) :
    catalogCurrent x = basisState (⟨x.1,x.2.2⟩ : PhysicalExterior K C) := by
  unfold catalogCurrent
  rw [catalog_basis, basisState_reindex, ← basisState_tensor, density_tensor_marginal]
  rfl

/-- The full exterior sector has dimension two, so this is a genuine
noncommutative exterior algebra with a scalar center. -/
def logicalSectorOperator {K C : ℕ} (f : Sector K C → ℂ) :
    CMatrix (Logical K C) (Logical K C) :=
  sharedExteriorBlocks Interior Exterior (fun s => Matrix.scalar (Exterior s) (f s))

def exteriorSectorOperator {K C : ℕ} (f : Sector K C → ℂ) :
    CMatrix (PhysicalExterior K C) (PhysicalExterior K C) :=
  Matrix.blockDiagonal' (fun s => Matrix.scalar (Exterior s) (f s))

theorem sector_operator_central {K C : ℕ} (f : Sector K C → ℂ) :
    ∀ Y, Commute (logicalSectorOperator f) (sharedExteriorBlocks Interior Exterior Y) := by
  apply (shared_exterior_center_iff_scalar Interior Exterior _).mpr
  exact ⟨f,rfl⟩

theorem sector_operator_compression {K C : ℕ} (f : Sector K C → ℂ) :
    (code (K:=K) (C:=C))ᴴ *
      ((1 : CMatrix (PhysicalInterior K C) (PhysicalInterior K C)) ⊗ₖ
        exteriorSectorOperator f) * code = logicalSectorOperator f :=
  shared_center_exterior_exposure Interior Exterior _

theorem exterior_sector_operator_diagonal {K C : ℕ} (f : Sector K C → ℂ) :
    exteriorSectorOperator f = Matrix.diagonal (fun x : PhysicalExterior K C => f x.1) := by
  simp [exteriorSectorOperator, Matrix.scalar_apply]

theorem logical_sector_operator_diagonal {K C : ℕ} (f : Sector K C → ℂ) :
    logicalSectorOperator f = Matrix.diagonal (fun x : Logical K C => f x.1) := by
  unfold logicalSectorOperator sharedExteriorBlocks
  simp only [Matrix.scalar_apply, ← Matrix.diagonal_one,
    Matrix.diagonal_kronecker_diagonal, one_mul, Matrix.blockDiagonal'_diagonal]

theorem exterior_sector_operator_hermitian {K C : ℕ} (f : Sector K C → ℝ) :
    (exteriorSectorOperator (fun s => (f s : ℂ))).IsHermitian := by
  rw [exterior_sector_operator_diagonal]
  apply Matrix.isHermitian_diagonal_iff.mpr
  intro x
  simp [IsSelfAdjoint]

theorem logical_sector_operator_hermitian {K C : ℕ} (f : Sector K C → ℝ) :
    (logicalSectorOperator (fun s => (f s : ℂ))).IsHermitian := by
  rw [logical_sector_operator_diagonal]
  apply Matrix.isHermitian_diagonal_iff.mpr
  intro x
  simp [IsSelfAdjoint]

/-- A readout equality on the actual encoded density, valid for every
interior and exterior catalog label in each shell. -/
theorem catalog_sector_expectation {K C : ℕ} (f : Sector K C → ℂ) (x : Logical K C) :
    Matrix.trace (((1 : CMatrix (PhysicalInterior K C) (PhysicalInterior K C)) ⊗ₖ
      exteriorSectorOperator f) * (catalog x).matrix) = f x.1 := by
  rw [catalog_basis, exterior_sector_operator_diagonal]
  simp [sharedCenterPlacement, basisState, Density.pure, Matrix.vecMulVec,
    Matrix.trace, Matrix.mul_apply, Matrix.kronecker_apply, Matrix.diagonal_apply]

theorem entropy_operator_is_log_dimension {K C : ℕ} :
    logicalSectorOperator (fun s : Sector K C => (entropy s : ℂ)) =
      sharedLogDimension Interior Exterior := rfl

theorem catalog_entropy_expectation {K C : ℕ} (x : Logical K C) :
    Matrix.trace (((1 : CMatrix (PhysicalInterior K C) (PhysicalInterior K C)) ⊗ₖ
      exteriorSectorOperator (fun s => (entropy s : ℂ))) * (catalog x).matrix) =
        (entropy x.1 : ℂ) := catalog_sector_expectation _ x

/-- The actual microcanonical state fixes the exterior qubit to zero and
averages only the interior basis within one fixed radial/charge sector. -/
def microcanonicalCatalog {K C : ℕ} (s : Sector K C) :
    Density (PhysicalInterior K C × PhysicalExterior K C) where
  matrix := (Fintype.card (Interior s) : ℝ)⁻¹ •
    ∑ i : Interior s, (catalog (⟨s,(i,0)⟩ : Logical K C)).matrix
  positive := (Matrix.posSemidef_sum _ (fun i _ =>
    (catalog (⟨s,(i,0)⟩ : Logical K C)).positive)).smul
      (inv_nonneg.mpr (Nat.cast_nonneg _))
  trace_one := by
    have hn : (Fintype.card (Interior s) : ℂ) ≠ 0 := by
      exact_mod_cast ne_of_gt (interior_card_positive s)
    simp [Matrix.trace_smul, Matrix.trace_sum, Density.trace_one, Complex.real_smul,
      Complex.ofReal_inv, Complex.ofReal_natCast, hn]

theorem microcanonical_catalog_matrix {K C : ℕ} (s : Sector K C) :
    (microcanonicalCatalog s).matrix = (Fintype.card (Interior s) : ℝ)⁻¹ •
      ∑ i : Interior s, (catalog (⟨s,(i,0)⟩ : Logical K C)).matrix := rfl

theorem microcanonical_sector_expectation {K C : ℕ} (f : Sector K C → ℂ)
    (s : Sector K C) :
    Matrix.trace (((1 : CMatrix (PhysicalInterior K C) (PhysicalInterior K C)) ⊗ₖ
      exteriorSectorOperator f) * (microcanonicalCatalog s).matrix) = f s := by
  have hn : (Fintype.card (Interior s) : ℂ) ≠ 0 := by
    exact_mod_cast ne_of_gt (interior_card_positive s)
  rw [microcanonical_catalog_matrix, Matrix.mul_smul, Matrix.trace_smul]
  simp only [Matrix.mul_sum, Matrix.trace_sum]
  simp_rw [catalog_sector_expectation]
  simp [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast,
    nsmul_eq_mul, hn]

def fixedExterior {K C : ℕ} (_s : Sector K C) : Fin 2 := 0
abbrev FixedCatalog (K C : ℕ) := PhysicalInterior K C

def nativeSector {K C : ℕ} (x : FixedCatalog K C) : PhysicalExterior K C :=
  sharedNativeSector Interior Exterior fixedExterior x

def nativeCurrent {K C : ℕ} (x : FixedCatalog K C) : Density (Basis (PhysicalExterior K C)) :=
  sectorCurrentRadiation nativeSector x

def nativeSectorReadout {K C : ℕ} (f : Sector K C → ℂ) :
    CMatrix (Basis (PhysicalExterior K C)) (Basis (PhysicalExterior K C)) :=
  nativeSectorOperator (fun e : PhysicalExterior K C => f e.1)

theorem native_current_return {K C : ℕ} (x : FixedCatalog K C) :
    nativeCurrent x =
      (((sharedFixedExteriorCatalog Interior Exterior fixedExterior x).reindex
        (Equiv.prodComm (PhysicalInterior K C) (PhysicalExterior K C))).marginalRight).encode
          oneHotEncoding one_hot_encoding_isometry :=
  shared_native_catalog_current_return Interior Exterior fixedExterior x

/-- An actual original-cut native one-hot radiation readout, with the same
fixed-exterior shell catalog. This uses the accepted schedule adapter. -/
theorem native_sector_expectation {K C : ℕ} (f : Sector K C → ℂ)
    (x : FixedCatalog K C) :
    Matrix.trace (nativeSectorReadout f * (nativeCurrent x).matrix) = f x.1 := by
  exact native_sector_catalog_expectation nativeSector
    (fun e : PhysicalExterior K C => f e.1) x

theorem native_entropy_expectation {K C : ℕ} (x : FixedCatalog K C) :
    Matrix.trace (nativeSectorReadout (fun s => (entropy s : ℂ)) *
      (nativeCurrent x).matrix) = (entropy x.1 : ℂ) := native_sector_expectation _ x

#print axioms Sector
#print axioms quanta
#print axioms Interior
#print axioms Exterior
#print axioms interiorNonempty
#print axioms quanta_positive
#print axioms interior_card
#print axioms interior_card_positive
#print axioms interior_card_at_least_two
#print axioms exterior_card
#print axioms qubitBasisEquiv
#print axioms entropy
#print axioms area
#print axioms entropy_quanta
#print axioms entropy_positive
#print axioms area_positive
#print axioms entropy_area_scaled
#print axioms lower
#print axioms upper
#print axioms charge_label_fixed
#print axioms quanta_step
#print axioms entropy_step
#print axioms area_step
#print axioms interiorLaw
#print axioms interior_uniform_entropy
#print axioms whole_shell_log_card
#print axioms Logical
#print axioms PhysicalInterior
#print axioms PhysicalExterior
#print axioms physicalInteriorNonempty
#print axioms physicalExteriorNonempty
#print axioms code
#print axioms code_isometry
#print axioms catalog
#print axioms catalog_basis
#print axioms catalogCurrent
#print axioms catalog_current_return
#print axioms logicalSectorOperator
#print axioms exteriorSectorOperator
#print axioms sector_operator_central
#print axioms sector_operator_compression
#print axioms exterior_sector_operator_diagonal
#print axioms logical_sector_operator_diagonal
#print axioms exterior_sector_operator_hermitian
#print axioms logical_sector_operator_hermitian
#print axioms catalog_sector_expectation
#print axioms entropy_operator_is_log_dimension
#print axioms catalog_entropy_expectation
#print axioms microcanonicalCatalog
#print axioms microcanonical_catalog_matrix
#print axioms microcanonical_sector_expectation
#print axioms fixedExterior
#print axioms FixedCatalog
#print axioms nativeSector
#print axioms nativeCurrent
#print axioms nativeSectorReadout
#print axioms native_current_return
#print axioms native_sector_expectation
#print axioms native_entropy_expectation

end SixBirdsBH.Thermodynamics.Shells
