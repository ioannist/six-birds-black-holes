import SixBirdsBH.Replica.Gravitational.ThermalUVRun
import SixBirdsBH.Replica.Gravitational.ThermalUVIntegrateSeries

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

/-- Only the preparation, bath and coupling are fixed. The regulator,
clock, comparison size subsequence and even the horizon can vary. -/
structure Family (S : ι → Setup) (p : Filter ι) (Φ β g Ω T : ℝ) (J : Band) : Prop where
  scale : ∀ i, (S i).Φ = Φ
  heat : ∀ i, (S i).β = β
  strength : ∀ i, (S i).g = g
  bath : ∀ i, (S i).Ω = Ω
  band : ∀ i, (S i).J = J
  pos : 0 < β
  shrink : Tendsto (fun i => (S i).l) p (𝓝[>] (0:ℝ))
  horizon : Tendsto (fun i => (S i).T) p (𝓝 T)

namespace Family
variable (hpath : Family S p Φ β g Ω T J)
include hpath

theorem scale_pos : 0 < Φ := by
  obtain ⟨i,_⟩ := (show ∀ᶠ _ in p, True from Eventually.of_forall fun _ => trivial).exists
  exact (S i).hΦ.trans_eq (hpath.scale i)

theorem bath_pos : 0 < Ω := by
  obtain ⟨i,_⟩ := (show ∀ᶠ _ in p, True from Eventually.of_forall fun _ => trivial).exists
  exact (S i).hΩ.trans_eq (hpath.bath i)

theorem time_nn : 0 ≤ T := ge_of_tendsto hpath.horizon (.of_forall fun i => (S i).hT)

theorem valid (i : ι) : Admitted (S i).h (unitCost Φ (S i).l) J := by
  rw [←hpath.scale i,←hpath.band i]
  exact (S i).hm

theorem arm (i : ι) : liveArm (S i) = cut (S i).h g Φ hpath.bath_pos := by
  have hc : ∀ {g' Φ' Ω' : ℝ} (h : 0 < Ω'), g'=g → Φ'=Φ → Ω'=Ω →
      cut (S i).h g' Φ' h = cut (S i).h g Φ hpath.bath_pos := by
    rintro g' Φ' Ω' h rfl rfl rfl; rfl
  exact hc _ (hpath.strength i) (hpath.scale i) (hpath.bath i)

end Family

#print axioms Family.arm
#print axioms Family.valid
#print axioms Family.time_nn
end SixBirdsBH.Replica.Gravitational.ThermalUV
