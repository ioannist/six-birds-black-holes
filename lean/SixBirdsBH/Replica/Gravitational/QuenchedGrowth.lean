import SixBirdsBH.Replica.Gravitational.QuenchedRaw
import SixBirdsBH.Replica.SynchronizedMarginalMoment

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.Quenched
open SixBirdsBH.Evaporation Matrix Filter MeasureTheory
open scoped BigOperators Matrix Topology ComplexConjugate Matrix.Norms.L2Operator
open SoftClock TwinRecord HardRecord BohrSpectralQuantiles SourceLimit Fermion BohrThermalEmissionContinuumReturn
set_option maxHeartbeats 560000
variable {n m k d D : ℕ} {l a b c r : ℝ} {h : 0 < l}


variable {X Y Z : Coupling D} {u v : ListOf D}

variable (R : Reference D) {N p : ℕ → ℕ} {F : ∀ i, Fin 2 → Mat (N i)}

theorem power_word (l : ℝ) (i : Fin 2) (m : ℕ) :
    target (mixed l) (List.replicate m i) =
      synchronizedTrace (mixed l) ((FreeAlgebra.ι ℝ i)^m) := by
  rw [Fermion.target,←synchronized_trace_word]
  simp [synchronizedPolynomialWord]

theorem fourth (l : ℝ) : canonicalHeatQ l ^ 4 = canonicalHeatQ (4*l) := by
  rw [canonicalHeatQ,canonicalHeatQ,←Real.exp_nat_mul]
  push_cast
  ring_nf

theorem boundary_pos (hl : 0 < l) (i : Fin 2) : 0 < boundary l i := by
  rw [boundary]
  split
  · exact radius_pos hl
  unfold nativeB
  rw [fourth]
  exact mul_pos (by norm_num) (radius_pos (by positivity : 0 < 4*l))

theorem growth (hl : 0 < l) (i : Fin 2) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ m, target (mixed l) (List.replicate m i) ≤ B*(boundary l i)^m := by
  rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
  · obtain ⟨B,hb,hh⟩ := synchronized_trace_single_colour_growth (mixed l) 0 l hl
      (by simp [mixed])
    refine ⟨B,hb,fun m => ?_⟩
    rw [power_word,boundary,if_pos rfl]
    exact (le_abs_self _).trans (hh m)
  have he : mixed l 1 1 = canonicalHeatQ (4*l) := (fourth l)
  have hp : 0 < 4*l := by positivity
  obtain ⟨B,hb,hh⟩ := synchronized_trace_single_colour_growth (mixed l) 1 (4*l) hp he
  refine ⟨B,hb,fun m => ?_⟩
  rw [power_word,boundary,if_neg (by decide : (1:Fin 2) ≠ 0),nativeB,fourth]
  have hr := radius_pos hp
  unfold bohrRawRadius at hr
  exact ((le_abs_self _).trans (hh m)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le (by linarith) _) hb)

theorem power_limit (H : Frozen N p (mixed l) F) (i : Fin 2) (m : ℕ) :
    Tendsto (fun j => avg (rawPair (slot H j) i ^ m)) atTop
      (𝓝 (target (mixed l) (List.replicate m i))) := by
  simpa only [prod,List.map_replicate,List.prod_replicate] using initial H (List.replicate m i)

#print axioms boundary_pos
#print axioms growth
#print axioms power_limit
end SixBirdsBH.Replica.Gravitational.Quenched
