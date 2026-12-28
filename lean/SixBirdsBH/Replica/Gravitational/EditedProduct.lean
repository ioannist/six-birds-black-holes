import SixBirdsBH.Replica.Gravitational.EditedProbability

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.MarkedLimit.Edited
open Matrix Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Matrix BigOperators Matrix.Norms.L2Operator
set_option maxHeartbeats 960000
open SoftClock TwinRecord HardRecord BohrSpectralQuantiles BohrBeyEquilibrium BohrThermalEmissionContinuumReturn BohrBeyRigidity
variable {l a C β lo hi Φ M K L q g Ω T F S : ℝ} {D : ℕ}
variable {W : Type*} [MeasurableSpace W]

open SourceLimit
variable {n : ℕ → ℕ} {δ ε η r : ℝ} {k m : ℕ}
variable {H : Type*} [MetricSpace H] [CompactSpace H]
open RecordKernel
variable {R : ℝ} {j : ℕ}


variable (s : Setup) (v : Side)

def weight (u : ℝ) (p : ℕ × World) :=
  tilt s.β (lower s) (upper s) u (v.E s.Φ (source s p))

def test (t : Tests) (β : ℝ) (p : ℕ × World) :=
  views (canonicalHeatQ s.l) s.g s.Ω β (lower s) (upper s) (t.δ p.1) (t.f p.1)
    (level s v p.1 p.2) (v.B (source s p))

theorem ratio_zero (bey : BeyTheorem24) (t : Tests) {u : ℝ} (hu : 0 ≤ u) :
    Tendsto (fun p => weight s v u p - weight s .base u p) (lawAt s) (𝓝 0) := by
  have ht := ((price_zero s bey t (s.β+u)).add (price_zero s bey t s.β)).div_const
    (ceiling s s.β)
  rw [add_zero,zero_div] at ht
  refine squeeze_zero_norm' ?_ ht
  filter_upwards [available s bey t s.hβ,typical s,
    (sizes_grow s).eventually (eventually_ge_atTop 2)] with p hf hw hd
  rw [Real.norm_eq_abs]
  exact ratio v hd (source s p) s.hΦ hw (fun i => (in_range s .base hw p.1 i).1)
    s.hβ hu (ceiling_pos s s.β) hf.1

theorem test_zero (bey : BeyTheorem24) (t : Tests) (hb : 0 ≤ β) :
    Tendsto (fun p => test s v t β p - test s .base t β p) (lawAt s) (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [get_paid s bey t hb hε] with p hp
  rw [Real.dist_eq,sub_zero]
  have he := hp.2.2
  unfold error at he
  cases v
  · simpa only [sub_self,abs_zero] using hε
  · exact lt_of_le_of_lt (le_add_of_nonneg_right (abs_nonneg _)) he
  · exact lt_of_le_of_lt (le_add_of_nonneg_left (abs_nonneg _)) he

def product (t : Tests) (u : ℝ) (p : ℕ × World) :=
  readout s v (t.δ p.1) (fun e z => Real.exp (-(u*e))*t.f p.1 z) p.1 p.2

theorem product_eq (bey : BeyTheorem24) (t : Tests) {u : ℝ} (hu : 0 ≤ u) :
    ∀ᶠ p in lawAt s, product s v t u p = weight s v u p * test s v t (s.β+u) p := by
  filter_upwards [available s bey t s.hβ,available s bey t (add_nonneg s.hβ hu),typical s]
    with p hf hh hw
  unfold product readout
  rw [prior_eq s v hw (hf.2 v)]
  exact read_tilt _ _ _ _ _ _ _ _ (hh.2 v)

#print axioms weight
#print axioms test
#print axioms ratio_zero
#print axioms test_zero
#print axioms product
#print axioms product_eq
end SixBirdsBH.Replica.Gravitational.MarkedLimit.Edited
