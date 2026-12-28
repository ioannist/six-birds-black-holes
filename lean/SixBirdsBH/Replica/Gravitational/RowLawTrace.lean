import SixBirdsBH.Replica.Gravitational.RowLawMatrices

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.Pinch
open Filter MeasureTheory
open scoped BigOperators Topology
set_option maxHeartbeats 620000


open SixBirdsBH.Evaporation Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.L2Operator
open SoftClock TwinRecord HardRecord BohrSpectralQuantiles Fermion Quenched
open SourceLimit hiding X
open Polynomial
variable {N P : ℕ → ℕ} {F : ∀ i, Fin 2 → Mat (N i)} {D : ℕ} {l : ℝ} {x : Alg} {p y : ℝ[X]}
variable (h : 0 < l) (H : Frozen N P (mixed l) F)

theorem match_word (l : ℝ) (w : List (Fin 3)) (hw : Cc ∉ w) :
    state (canonicalHeatQ l) (letters w) = target (mixed l) (w.map dropCopy) := by
  have hh (i j : Fin 2) : dye (canonicalHeatQ l) i.castSucc j.castSucc = mixed l i j := by
    fin_cases i <;> fin_cases j <;> rfl
  have eh := colour_law Fin.castSucc (Fin.castSucc_injective 2) hh (letters (w.map dropCopy))
  rw [recolour_word,recovered _ hw] at eh
  exact eh.trans (synchronized_trace_word _ _)

include h in
theorem finite_trace (hx : x ∈ plain Cc) :
    Tendsto (fun j => avg (realize l (slot H j) x)) atTop (𝓝 (state (canonicalHeatQ l) x)) := by
  refine outside (P := fun z => Tendsto (fun j => avg (realize l (slot H j) z))
    atTop (𝓝 (state (canonicalHeatQ l) z))) hx ?_ ?_ ?_ ?_
  · intro w hw
    simp only [realize_letters,match_word l w hw]
    exact clip_limit (w.map dropCopy) h H
  · simp [avg]
  · intro x y hx hy
    simp only [map_add,avg,trace_add,Complex.add_re,add_div]
    exact hx.add hy
  · intro c x hx
    simp only [map_smul,avg,trace_smul,Complex.smul_re,smul_eq_mul,mul_div_assoc]
    exact Tendsto.const_mul c hx

#print axioms match_word
#print axioms finite_trace
end SixBirdsBH.Replica.Gravitational.Pinch
