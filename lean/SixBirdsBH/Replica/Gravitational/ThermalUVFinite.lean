import SixBirdsBH.Replica.Gravitational.ThermalUVFamily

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

variable {ι : Type*} {p : Filter ι} [p.NeBot] [p.IsCountablyGenerated]
variable {ls : ι → ℝ}

variable {S : ι → Setup}

namespace Family
variable (hpath : Family S p Φ β g Ω T J) (f : Payoffs)
include hpath

theorem calibrated_count (k : ℕ) (hf : ∀ x, |f k x| ≤ F) :
    Tendsto (fun i => (S i).nativeValue ((S i).books f k) k) p
      (𝓝 (law Φ β J (term (continuum g Φ hpath.bath_pos) T f k))) := by
  have he (i) : (S i).nativeValue ((S i).books f k) k =
      prior (S i).l Φ β J (oldTerm (S i) f k) := by
    rw [old_value,hpath.scale i,hpath.heat i,hpath.band i]
  simp_rw [he]
  refine prior_limit hpath.scale_pos hpath.pos (fun i => (S i).h) hpath.shrink hpath.valid _ _
    (fun i => old_bound (S i) f k hf) ?_
  intro u hu
  have hz := ((start k).continuous.tendsto _).comp
    (mark_limit (Φ:=Φ) g hpath.bath_pos (fun i => (S i).h) hpath.shrink u)
  have hc := run_limit g hpath.scale_pos hpath.bath_pos (fun i => (S i).h) hpath.shrink hpath.horizon
    (insert k) hf k hu.le (fun i => (S i).hT) hpath.horizon hz
  refine hc.congr' ?_
  filter_upwards [hpath.shrink.eventually (eventually_inside u)] with i hi
  rw [identify (S i) f k (show u ∈ domain (S i).l from ⟨hu.le,hi.le⟩),hpath.arm]
  rfl

theorem finite (hf : ∀ k x, |f k x| ≤ F) (n : ℕ) :
    Tendsto (fun i => (S i).prediction ((S i).books f) n) p
      (𝓝 (partialLaw (continuum g Φ hpath.bath_pos) f Φ β J T n)) :=
  tendsto_finset_sum _ (fun k _ => hpath.calibrated_count f k (hf k))

end Family

#print axioms Family.calibrated_count
#print axioms Family.finite
end SixBirdsBH.Replica.Gravitational.ThermalUV
