import SixBirdsBH.Replica.Gravitational.EditedSample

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

abbrev lawAt := draws (μ s) id
abbrev source (p : ℕ × World) := frame s p.1 p.2
abbrev ceiling (β : ℝ) := floorMass s.h s.C₀ β (lower s) (upper s) / 2

theorem ceiling_pos (β : ℝ) : 0 < ceiling s β := half_pos (mass_pos s.h (positive s) _)

theorem sizes_grow : Tendsto Prod.fst (lawAt s) atTop :=
  sizes _ tendsto_id

theorem typical : ∀ᶠ p in lawAt s, p.2.2 ∈ Icc 1 2 := by
  change Tendsto (fun d => (μ s d).real {w | ¬ w.2 ∈ Icc 1 2}) atTop (𝓝 0)
  exact tendsto_const_nhds.congr' (.of_forall fun d => by
    change (0:ℝ) = ((μ s d) {w | ¬ w.2 ∈ Icc 1 2}).toReal
    rw [show (μ s d) {w | ¬ w.2 ∈ Icc 1 2} = 0 from slope s d,ENNReal.toReal_zero])

theorem get_paid (bey : BeyTheorem24) (t : Tests) (hb : 0 ≤ β) (hε : 0 < ε) :
    ∀ᶠ p in lawAt s, Paid s.h s.C₀ s.Φ s.g s.Ω β (lower s) (upper s) ε t (source s p) :=
  TwinRecord.in_probability bey s.h s.ha s.pos s.hΦ s.g s.hΩ hb (positive s) t s.R hε

theorem available (bey : BeyTheorem24) (t : Tests) (hb : 0 ≤ β) :
    ∀ᶠ p in lawAt s, Floors s.Φ β (lower s) (upper s) (ceiling s β) (source s p) ∧
      ∀ v : Side, 0 < massAt β (lower s) (upper s) (v.E s.Φ (source s p)) := by
  filter_upwards [get_paid s bey t hb zero_lt_one,
    (sizes_grow s).eventually (eventually_gt_atTop 0)] with p hp hd
  exact ⟨hp.1,fun v => (mul_pos (ceiling_pos s β) (Nat.cast_pos.mpr hd)).trans_le
    (floor v hp.1)⟩

theorem price_zero (bey : BeyTheorem24) (t : Tests) (β : ℝ) :
    Tendsto (fun p => price s.Φ β (lower s) (upper s) (source s p)) (lawAt s) (𝓝 0) := by
  have hc : Tendsto (fun p => Crossing (lower s) (upper s) s.Φ (source s p))
      (lawAt s) (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [get_paid s bey t s.hβ hε] with p hp
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (by unfold Crossing;positivity)]
    exact hp.2.1
  have he := ((plusBohrEpsilon_tendsto_zero.comp (sizes_grow s)).const_mul
    (1/(2*s.Φ))).const_mul β
  have hh := (tendsto_const_nhds (x:=(2:ℝ))).div_atTop
    (tendsto_natCast_atTop_atTop.comp (sizes_grow s))
  simpa only [mul_zero,add_zero] using ((he.add hc).add hh)

#print axioms lawAt
#print axioms ceiling
#print axioms ceiling_pos
#print axioms sizes_grow
#print axioms typical
#print axioms get_paid
#print axioms available
#print axioms price_zero
end SixBirdsBH.Replica.Gravitational.MarkedLimit.Edited
