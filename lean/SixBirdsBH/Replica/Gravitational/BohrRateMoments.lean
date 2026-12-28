import SixBirdsBH.Replica.Gravitational.BohrRateBlocks
import SixBirdsBH.Replica.Gravitational.BohrTaggedMeasurable

/-! A fourth moment of the physical matrix coupling supplies both
rate moments needed by the fixed-dimension tagged clock limit. -/
noncomputable section
open Matrix MeasureTheory SixBirdsQGGR
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder

namespace SixBirdsBH.Replica.Gravitational

variable {I W : Type*} [Fintype I] [DecidableEq I] [MeasurableSpace W]

local instance : MeasurableSpace (Matrix I I ℂ) := borel _
local instance : BorelSpace (Matrix I I ℂ) := ⟨rfl⟩

theorem bohr_tagged_rate_moments (μ : Measure W) [IsFiniteMeasure μ]
    (E : W → I → ℝ) (O : W → Matrix I I ℂ) (ρ : W → Density I) (g : ℝ)
    {Ω : ℝ} (hΩ : 0 < Ω) (hE : Measurable E) (hO : Measurable O) (hO₄ : MemLp O 4 μ) :
    Integrable (fun s => ‖bohrEmissionRate (E s) (O s) g Ω‖ * traceNorm (ρ s).matrix) μ ∧
      Integrable (fun s => ‖bohrEmissionRate (E s) (O s) g Ω‖ ^ 2 * traceNorm (ρ s).matrix) μ := by
  have hρ (s : W) : traceNorm (ρ s).matrix = 1 := by
    rw [traceNorm, CFC.abs_of_nonneg _ (Matrix.nonneg_iff_posSemidef.mpr (ρ s).positive),
      (ρ s).trace_one]
    simp
  simp_rw [hρ, mul_one]
  have hR : Measurable (fun s => ‖bohrEmissionRate (E s) (O s) g Ω‖) :=
    (bohr_rate_measurable E O g Ω hE hO).norm
  have hO₂ : MemLp O 2 μ := hO₄.mono_exponent (by norm_num)
  have h₂ : Integrable (fun s => g ^ 2 * ‖O s‖ ^ 2) μ :=
    (hO₂.integrable_norm_pow (p := 2) (by decide)).const_mul _
  have h₄ : Integrable (fun s => g ^ 4 * ‖O s‖ ^ 4) μ :=
    (hO₄.integrable_norm_pow (p := 4) (by decide)).const_mul _
  constructor
  · refine h₂.mono' hR.aestronglyMeasurable (ae_of_all _ fun s => ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact bohr_rate_block_operator_bound (E s) (O s) g hΩ
  · refine h₄.mono' (hR.pow_const 2).aestronglyMeasurable (ae_of_all _ fun s => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    calc
      _ ≤ (g ^ 2 * ‖O s‖ ^ 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _)
        (bohr_rate_block_operator_bound (E s) (O s) g hΩ) 2
      _ = _ := by ring

#print axioms bohr_tagged_rate_moments

end SixBirdsBH.Replica.Gravitational
