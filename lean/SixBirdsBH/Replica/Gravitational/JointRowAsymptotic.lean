import SixBirdsBH.Replica.Gravitational.JointRowDecay

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.Joint
open Matrix Filter MeasureTheory MeasureTheory.Measure SixBirdsBH.Replica.Scrambling
open scoped BigOperators Matrix Topology ComplexConjugate Matrix.Norms.L2Operator
set_option maxHeartbeats 650000


open Real
variable {c L M B Ω : ℝ} {T : Type*} {l : Filter T} {A J₀ d K : T → ℝ}

variable {C : T → Type*} [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)]
variable {E : ∀ i, C i → Type*} [∀ i u, Fintype (E i u)] [∀ i u, DecidableEq (E i u)]
variable {Q : ∀ i, Matrix (Σ u, E i u) (Σ u, E i u) ℂ}
variable {e : ∀ i u, E i u → ℝ} {G : ∀ i v, E i v → ∀ u w, E i u → E i w → ℝ}
variable {χ ψ : ℝ → ℝ}

/-- Same labelled law at every size. The normalized joint mean minus
the exact pair baseline has the connected correction, up to o(1/D).
This is a conditional formula before any other source randomness.
There is no exclusion zone at zero for either frequency filter. -/
theorem Schedule.asymptotic
    (s : Schedule l c L A J₀ d (fun i => size (C i)))
    (hq : ∀ᶠ i in l, Core (Q i) (A i) M)
    (hw : ∀ᶠ i in l, Window (e i) (G i) Ω (d i) B χ ψ) :
    Tendsto (fun i =>
      let F := filterWeight (e i) (G i) Ω χ ψ
      A i * ((∫ V, twice F (Q i) V / A i ∂joint (E i)) -
        uncorrelated F (A i)/A i - gamma F (Q i) (A i)/A i)) l (𝓝 0) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (s.final_price M B Ω)
  filter_upwards [hq,hw] with i h a
  dsimp only
  rw [sub_zero,Real.norm_eq_abs,abs_mul,abs_of_pos h.positive]
  exact (mul_le_mul_of_nonneg_left (h.normalized a) h.positive.le).trans_eq
    (mul_div_cancel₀ _ h.positive.ne')

#print axioms Schedule.asymptotic
end SixBirdsBH.Replica.Gravitational.Joint
