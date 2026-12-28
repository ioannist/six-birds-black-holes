import SixBirdsBH.Replica.Gravitational.ThermalUVFinite
import SixBirdsBH.Replica.Gravitational.ThermalUVMissing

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

theorem probability :
    Tendsto (partialLaw (continuum g Φ hpath.bath_pos) Setup.total Φ β J T)
      atTop (𝓝 1) := by
  let A := continuum g Φ hpath.bath_pos
  have he : answer A Setup.total Φ β J T = 1 := by
    obtain ⟨i,_⟩ := (show ∀ᶠ _ in p, True from Eventually.of_forall fun _ => trivial).exists
    have hc := cap_pos hpath.scale_pos hpath.pos
      (interior_of_admitted (S i).h hpath.scale_pos (hpath.valid i))
    have hz : (fun u => density Φ β J u * history A Setup.total T u) =ᵐ[volume.restrict (Ioi 0)]
        density Φ β J := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      rw [unit_history A hpath.time_nn (le_of_lt hu),mul_one]
    rw [answer,law,integral_congr_ae hz]
    exact div_self hc.ne'
  exact he ▸ prefix_limit A Setup.total hpath.scale_pos hpath.pos J hpath.time_nn
    zero_le_one (by intro k x; simp [Setup.total])

theorem complete {B : ι → ℝ} (hF : 0 ≤ F) (hf : ∀ k x, |f k x| ≤ F)
    (ht : ∀ i, Tendsto ((S i).prediction ((S i).books Setup.total)) atTop (𝓝 1))
    (hB : ∀ i, Tendsto ((S i).prediction ((S i).books f)) atTop (𝓝 (B i))) :
    Tendsto B p (𝓝 (answer (continuum g Φ hpath.bath_pos) f Φ β J T)) := by
  have hA := prefix_limit (continuum g Φ hpath.bath_pos) f
    hpath.scale_pos hpath.pos J hpath.time_nn hF hf
  have hM := (hpath.probability.const_sub 1).const_mul F
  rw [sub_self,mul_zero] at hM
  have hq := hpath.finite Setup.total (F:=1) (by intro k x; simp [Setup.total])
  refine tendsto_order.mpr ⟨fun b hb => ?_,fun b hb => ?_⟩
  · have hh := hA.sub hM
    rw [sub_zero] at hh
    obtain ⟨n,hn⟩ := (hh.eventually_const_lt hb).exists
    filter_upwards [((hpath.finite f hf n).sub (((hq n).const_sub 1).const_mul F)).eventually_const_lt
      hn] with i hi
    have hw := (abs_le.mp (missing (S i) f hf (ht i) (hB i) n)).1
    exact hi.trans_le (by linarith)
  have hh := hA.add hM
  rw [add_zero] at hh
  obtain ⟨n,hn⟩ := (hh.eventually_lt_const hb).exists
  filter_upwards [((hpath.finite f hf n).add (((hq n).const_sub 1).const_mul F)).eventually_lt_const
    hn] with i hi
  have hw := (abs_le.mp (missing (S i) f hf (ht i) (hB i) n)).2
  exact lt_of_le_of_lt (by linarith) hi

end Family

#print axioms Family.probability
#print axioms Family.complete
end SixBirdsBH.Replica.Gravitational.ThermalUV
