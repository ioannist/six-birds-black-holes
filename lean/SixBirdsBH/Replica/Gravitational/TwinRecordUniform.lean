import SixBirdsBH.Replica.Gravitational.TwinRecordSequence
import SixBirdsBH.Replica.Gravitational.TwinRecordSpectral

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.TwinRecord
open Matrix Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Matrix BigOperators Matrix.Norms.L2Operator
set_option maxHeartbeats 320000
open SoftClock HardRecord BohrSpectralQuantiles BohrBeyEquilibrium BohrThermalEmissionContinuumReturn BohrBeyRigidity
variable {l a C β lo hi Φ M K L q g Ω T F S : ℝ} {D : ℕ}

def Full (h : 0 < l) (a C Φ K S : ℝ) :=
  Tendsto (fun d => (spectral l d).real {x | ¬Regular h a C Φ K S x}) atTop (𝓝 0)

theorem full (bey : BeyTheorem24) (h : 0 < l) (ha : 0 < a) (hC : 0 < C) (hΦ : 0 < Φ) :
    ∃ K S : ℝ, Full h a C Φ K S := by
  obtain ⟨k,s,hu⟩ := spectral_law bey h ha hC hΦ
  refine ⟨k,s,hu.congr' ?_⟩
  filter_upwards [eventually_ge_atTop (2:ℕ)] with d hd
  rw [show dim d = d from max_eq_right hd]

theorem supported (h : 0 < l) (hu : Full h a C Φ K S) (hM : 0 ≤ M) :
    ∀ᶠ d in atTop, ∃ x : Frame d, Legal (canonicalHeatQ l) Φ M x ∧ Near h C K S x := by
  unfold Full at hu
  filter_upwards [hu.eventually_lt_const zero_lt_one,eventually_ge_atTop (2:ℕ)] with d hd hd'
  haveI := wall_prob h hd'
  have he : ∃ x : ListOf d × ℝ, Regular h a C Φ K S x := by
    by_contra! h'
    have hh : {x : ListOf d × ℝ | ¬Regular h a C Φ K S x} = Set.univ :=
      Set.eq_univ_of_forall h'
    simp [hh] at hd
  obtain ⟨x,hx⟩ := he
  exact ⟨_,admissible hx (B := 0) (by simpa [selectedBohrCoupling] using hM)⟩

theorem uniform_law (h : 0 < l) (hC : 0 < C) (hΦ : 0 < Φ) (g : ℝ) (hΩ : 0 < Ω)
    (hβ : 0 ≤ β) (hm : 0 < (bohrEquilibriumEnergyLaw h C : Measure ℝ) (Icc lo hi))
    (hu : Full h a C Φ K S) (hM : 0 ≤ M) (t : Tests) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ d in atTop, ∀ x : Frame d, Legal (canonicalHeatQ l) Φ M x → Near h C K S x →
      Paid h C Φ g Ω β lo hi ε t x :=
  all_choices (fun _ => Legal (canonicalHeatQ l) Φ M) (fun _ => Near h C K S)
    (fun _ => Paid h C Φ g Ω β lo hi ε t)
    (fill _ hΦ hM) (supported h hu hM)
    (fun x hl hn => on_sequence h hC hΦ g hΩ hβ hm hM t x hl hn hε)

#print axioms full
#print axioms supported
#print axioms uniform_law
end SixBirdsBH.Replica.Gravitational.TwinRecord
