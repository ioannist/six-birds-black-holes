import SixBirdsBH.Replica.Gravitational.ThermalUVPositivity

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.ThermalUV
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology BigOperators
set_option maxHeartbeats 560000
variable {l a C β lo hi Φ M K L q g Ω T F S : ℝ} {D : ℕ}
variable {u v t r x y z δ ε b : ℝ} {n m k : ℕ}


open SoftClock hiding unitCost window prior weight
open TwinRecord HardRecord BohrSpectralQuantiles BohrBeyEquilibrium
open BohrThermalEmissionContinuumReturn BohrBeyRigidity SourceLimit MarkedLimit
variable {J : Band}

variable (s : Setup) (f : Payoffs)

theorem missing {B : ℝ} (hf : ∀ k x, |f k x| ≤ F)
    (ht : Tendsto (s.prediction (s.books Setup.total)) atTop (𝓝 1))
    (hB : Tendsto (s.prediction (s.books f)) atTop (𝓝 B)) (n : ℕ) :
    |B - s.prediction (s.books f) n| ≤ F * (1-s.prediction (s.books Setup.total) n) := by
  refine le_of_tendsto_of_tendsto (hB.sub_const _).abs ((ht.sub_const _).const_mul _) ?_
  filter_upwards [eventually_ge_atTop n] with m hm
  have he := Finset.range_mono hm
  simp only [Setup.prediction,← Finset.sum_sdiff_eq_sub he,Finset.mul_sum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum (fun k _ => subordinate s f hf k))

#print axioms missing
end SixBirdsBH.Replica.Gravitational.ThermalUV
