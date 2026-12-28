import SixBirdsBH.Replica.Gravitational.QuenchedTelescope

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.Quenched
open SixBirdsBH.Evaporation Matrix Filter MeasureTheory
open scoped BigOperators Matrix Topology ComplexConjugate Matrix.Norms.L2Operator
open SoftClock TwinRecord HardRecord BohrSpectralQuantiles SourceLimit Fermion BohrThermalEmissionContinuumReturn
set_option maxHeartbeats 560000
variable {n m k d D : ℕ} {l a b c r : ℝ} {h : 0 < l}


variable {X Y Z : Coupling D} {u v : ListOf D}

variable (R : Reference D) {N p : ℕ → ℕ} {F : ∀ i, Fin 2 → Mat (N i)}

theorem increasing (s : Sizes N p l) : StrictMono (fun i => dim (N i)) := by
  intro i j hij
  simp only [dimension]
  exact pow_lt_pow_right₀ (by decide : (1:ℕ) < 2) (s.increase hij)

/-- Complete the dimension-indexed family away from physical sizes.
No test at an unused size enters the limit. -/
def whole (H : Frozen N p (mixed l) F) (d : ℕ) : Reference d := by
  classical
  exact if he : ∃ i, dim (N i) = d then he.choose_spec ▸ slot H he.choose
    else ⟨0,0,1⟩

theorem physical (s : Sizes N p l) (H : Frozen N p (mixed l) F) (j : ℕ) :
    whole H (dim (N j)) = slot H j := by
  classical
  have he : ∃ i, dim (N i) = dim (N j) := ⟨j,rfl⟩
  rw [whole,dif_pos he]
  have hi : he.choose = j := (increasing s).injective he.choose_spec
  generalize_proofs hp
  revert hp
  generalize he.choose = i at hi ⊢
  subst i
  intro
  rfl

theorem ordered (s : Sizes N p l) (H : Frozen N p (mixed l) F) (j : ℕ) :
    Monotone (oldGrid l (whole H) (dim (N j))) := by
  rw [oldGrid,physical s]
  intro a b hab
  exact max_le_max le_rfl (min_le_min le_rfl (sorted (F j 0) (H.adj j 0) hab))

#print axioms increasing
#print axioms physical
#print axioms ordered
end SixBirdsBH.Replica.Gravitational.Quenched
