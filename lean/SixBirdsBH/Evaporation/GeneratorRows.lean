import SixBirdsBH.Evaporation.BinaryTableau

noncomputable section
open scoped BigOperators Matrix

namespace SixBirdsBH.Evaporation
open SixBirdsQGGR

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- One of the n independent input Z generators, with phase zero. -/
def zGenerator (w : W) : Pauli W :=
  zPauli (coefficientEquiv W (Pi.single w 1))

/-- The actual signed image of one input Z generator. -/
def circuitGenerator (word : List (CliffordGate W)) (w : W) : Pauli W :=
  stabilizerFamily word (coefficientEquiv W (Pi.single w 1))

theorem circuitGenerator_conjugation (word : List (CliffordGate W)) (w : W) :
    cliffordCircuitMatrix word * (zGenerator w).matrix * (cliffordCircuitMatrix word)ᴴ =
      (circuitGenerator word w).matrix := stabilizerFamily_conjugation _ _

theorem coefficient_basis_sum (v : W → ZMod 2) :
    (∑ w, v w • Pi.single w (1 : ZMod 2)) = v := by
  ext w
  simp [Pi.single_apply]

variable {R B : Type*} [Fintype R] [DecidableEq R] [Fintype B] [DecidableEq B]

/-- A signed tableau restricted to the complement, then projected to binary
labels. Row phases are retained in the supplied matrix recognition theorem. -/
def restrictedRow (rows : (R ⊕ B) → Pauli (R ⊕ B)) (w : R ⊕ B) : BinaryLabel B :=
  complementBinary (rows w).binary

def generatorRowSpan (rows : (R ⊕ B) → Pauli (R ⊕ B)) :
    Submodule (ZMod 2) (BinaryLabel B) :=
  Submodule.span (ZMod 2) (Set.range (restrictedRow rows))

theorem circuitRestriction_basis (word : List (CliffordGate (R ⊕ B))) (w : R ⊕ B) :
    circuitRestriction word (Pi.single w 1) = restrictedRow (circuitGenerator word) w := rfl

theorem circuitRestriction_sum (word : List (CliffordGate (R ⊕ B))) (v : (R ⊕ B) → ZMod 2) :
    circuitRestriction word v = ∑ w, v w • restrictedRow (circuitGenerator word) w := by
  conv_lhs => rw [← coefficient_basis_sum v]
  simp only [map_sum,map_smul,circuitRestriction_basis]

theorem generatorRowSpan_eq_range (word : List (CliffordGate (R ⊕ B))) :
    generatorRowSpan (circuitGenerator word) = (circuitRestriction word).range := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨w,rfl⟩
    exact ⟨Pi.single w 1,circuitRestriction_basis word w⟩
  · rintro _ ⟨v,rfl⟩
    rw [circuitRestriction_sum]
    apply Submodule.sum_mem
    intro w _
    apply Submodule.smul_mem
    exact Submodule.subset_span (Set.mem_range_self w)

/-- n signed generator-conjugation identities suffice to recognize the binary
row map. The hypotheses concern actual full matrices, not a claimed entropy. -/
theorem recognized_rows_binary (word : List (CliffordGate W)) (rows : W → Pauli W)
    (hrows : ∀ w, cliffordCircuitMatrix word * (zGenerator w).matrix *
      (cliffordCircuitMatrix word)ᴴ = (rows w).matrix) (w : W) :
    (rows w).binary = (circuitGenerator word w).binary := by
  apply Pauli.binary_of_matrix_eq
  rw [← hrows, circuitGenerator_conjugation]

theorem recognized_rowSpan (word : List (CliffordGate (R ⊕ B)))
    (rows : (R ⊕ B) → Pauli (R ⊕ B))
    (hrows : ∀ w, cliffordCircuitMatrix word * (zGenerator w).matrix *
      (cliffordCircuitMatrix word)ᴴ = (rows w).matrix) :
    generatorRowSpan rows = (circuitRestriction word).range := by
  rw [← generatorRowSpan_eq_range]
  have hr : restrictedRow rows = restrictedRow (circuitGenerator word) := by
    funext w
    unfold restrictedRow
    rw [recognized_rows_binary word rows hrows]
  simp only [generatorRowSpan,hr]

/-- The simulator's r - (n - rank(complement rows)) formula, returned to
the actual reduced quantum density under n full signed conjugation checks.
The rank here is mathematical finrank, not a packed elimination algorithm. -/
theorem stabilizerRadiation_generator_rank (word : List (CliffordGate (R ⊕ B)))
    (rows : (R ⊕ B) → Pauli (R ⊕ B))
    (hrows : ∀ w, cliffordCircuitMatrix word * (zGenerator w).matrix *
      (cliffordCircuitMatrix word)ᴴ = (rows w).matrix) :
    renyiTwoBits (stabilizerRadiation word) =
      (Fintype.card R - (Fintype.card (R ⊕ B) -
        Module.finrank (ZMod 2) (generatorRowSpan rows)) : ℕ) := by
  rw [recognized_rowSpan word rows hrows]
  exact stabilizerRadiation_restriction_rank word

theorem stabilizerRadiation_canonical_generator_rank
    (word : List (CliffordGate (R ⊕ B))) :
    renyiTwoBits (stabilizerRadiation word) =
      (Fintype.card R - (Fintype.card (R ⊕ B) -
        Module.finrank (ZMod 2) (generatorRowSpan (circuitGenerator word))) : ℕ) :=
  stabilizerRadiation_generator_rank word _ (circuitGenerator_conjugation word)

end SixBirdsBH.Evaporation
