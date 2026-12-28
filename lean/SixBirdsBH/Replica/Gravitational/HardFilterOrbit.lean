import SixBirdsBH.Replica.Gravitational.HardFilterCode
import SixBirdsBH.Replica.Gravitational.HardFilterPacketLists

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.HardFilter
open SixBirdsBH.Access.ThermalCoolingHeralded SixBirdsQGGR SixBirdsBH.Replica.Scrambling Filter
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology InnerProductSpace Kronecker
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1300000
variable {k R K : ℕ}

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
variable (c : Code H) (a : U → H → H)
variable {n : ℕ}

/-- The continuum span conclusion on the given code for a single
coupled orbit operator. U is the given smooth hard packet space. -/
def DenseRows : Prop :=
  ∀ T ∈ c.M, ∀ δ : ℝ, 0 < δ → ∃ (n : ℕ) (f : Fin n → U) (P : Poly n),
    ∀ j, ‖evalPoly a f P (c.col j) - T (c.col j)‖ ≤ δ

/-- Coordinates in the actual finite hard Fock factor. The unobserved
multiplicity is realized in H by the hard vacuum embedding. -/
structure HardRep (f : Fin n → U) where
  coord : Occ (Modes.count f) → H →ₗ[ℂ] H
  parseval : ∀ x, HasSum (fun m => ‖coord m x‖^2) (‖x‖^2)
  letter : ∀ j (w : Word n) (b : Fin n) m,
    coord m (a (f b) (word a f w (c.col j))) =
      ∑ l, star (Modes.coeffs f b l) • lower l
        (fun m' => coord m' (word a f w (c.col j))) m

omit [NormedAddCommGroup U] [InnerProductSpace ℂ U] in
theorem simultaneous (hd : DenseRows c a) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (n : ℕ) (g : Fin n → U) (Q : Fin 2 → Poly n), ∀ i j,
      ‖evalPoly a g (Q i) (c.col j) - (if i = j then c.col 0 else 0)‖ ≤ δ := by
  choose r f P he using fun i => hd (c.reset i) (c.inside i) δ hδ
  obtain ⟨n,g,Q,hQ⟩ := unite a r f P
  refine ⟨n,g,Q,fun i j => ?_⟩
  rw [hQ,← c.erase i j]
  exact he i j

#print axioms DenseRows
#print axioms HardRep
#print axioms simultaneous
end SixBirdsBH.Replica.Gravitational.HardFilter
