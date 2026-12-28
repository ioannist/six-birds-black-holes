import SixBirdsBH.Replica.Gravitational.QuenchedSection

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.Quenched
open SixBirdsBH.Evaporation Matrix Filter MeasureTheory
open scoped BigOperators Matrix Topology ComplexConjugate Matrix.Norms.L2Operator
open SoftClock TwinRecord HardRecord BohrSpectralQuantiles SourceLimit Fermion BohrThermalEmissionContinuumReturn
set_option maxHeartbeats 560000
variable {n m k d D : ℕ} {l a b c r : ℝ} {h : 0 < l}


open scoped ENNReal
attribute [local instance] nonzero_dim
variable {N p : ℕ → ℕ} {F : ∀ i, Fin 2 → Mat (N i)}
variable {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]

variable {φ : B →L[ℝ] ℝ} {X Y : Pairing N B}

theorem Passing.add (hx : Passing φ X) (hy : Passing φ Y) : Passing φ (X+Y) := by
  change Tendsto (fun j => avg (X.1 j + Y.1 j)) atTop (𝓝 (φ (X.2 + Y.2)))
  simp only [map_add,avg,trace_add,Complex.add_re,add_div]
  exact Tendsto.add hx hy

theorem Passing.scale (c : ℝ) (hx : Passing φ X) : Passing φ (c • X) := by
  change Tendsto (fun j => avg (c • X.1 j)) atTop (𝓝 (φ (c • X.2)))
  simp only [map_smul,avg,trace_smul,Complex.smul_re,smul_eq_mul,mul_div_assoc]
  exact Tendsto.const_mul c hx

def jointly (Y : Fin 2 → Pairing N B) := (Algebra.adjoin ℝ (Set.range Y)).topologicalClosure

/-- All norm limits of the same noncommutative polynomials on both sides.
Trace convergence is linear and closed. It need not respect multiplication. -/
theorem extend_words (Y : Fin 2 → Pairing N B)
    (test : ∀ w : List (Fin 2), Passing φ (w.map Y).prod)
    (hx : X ∈ jointly Y) : Passing φ X := by
  change X ∈ {x : Pairing N B | Passing φ x}
  apply closure_minimal _ (closed φ) hx
  intro z hz
  change z ∈ (Algebra.adjoin ℝ (Set.range Y)).toSubmodule at hz
  rw [Algebra.adjoin_eq_span] at hz
  change Passing φ z
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, hw⟩ : ∃ w : List (Fin 2), (w.map Y).prod = x := by
      induction hx using Submonoid.closure_induction_left with
      | one => exact ⟨[],rfl⟩
      | mul_left u hu v _ ih =>
        obtain ⟨i,rfl⟩ := hu
        obtain ⟨w,rfl⟩ := ih
        exact ⟨i::w,rfl⟩
    exact hw ▸ test w
  | zero =>
    change Tendsto (fun j : ℕ => avg (0 : Coupling (dim (N j)))) atTop (𝓝 (φ 0))
    simp [avg]
  | add _ _ _ _ hx hy => exact hx.add hy
  | smul c _ _ hx => exact hx.scale c

#print axioms Passing.add
#print axioms Passing.scale
#print axioms extend_words
end SixBirdsBH.Replica.Gravitational.Quenched
