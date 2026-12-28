import SixBirdsBH.Replica.Gravitational.HardRecordWindow

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.HardRecord
open Matrix Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Matrix BigOperators Matrix.Norms.L2Operator
set_option maxHeartbeats 320000
open SoftClock BohrThermalEmissionContinuumReturn BohrBeyRigidity
variable {l a C β lo hi : ℝ} {D : ℕ}

def exceptional (l a C β z K : ℝ) (J : Band) (D : ℕ) : Set (ListOf D) :=
  {x | ¬ Safe l a C K x} ∪ {x | ¬ Rich β z (energy l a C x) J}

def accepted (h : 0 < l) (ha : 0 < a) (C β z K : ℝ) (J : Band) (D : ℕ) :=
  (toMeasurable (law h ha D) ((readRaw D) ⁻¹' exceptional l a C β z K J D))ᶜ

theorem kept {K z : ℝ} {h : 0 < l} {ha : 0 < a} {J : Band} {w : Sample}
    (hw : w ∈ accepted h ha C β z K J D) :
    Safe l a C K (readRaw D w) ∧ Rich β z (energy l a C (readRaw D w)) J := by
  have hh : readRaw D w ∉ exceptional l a C β z K J D :=
    fun ht => hw (subset_toMeasurable (law h ha D) _ ht)
  simpa [exceptional] using hh

theorem good_law (bey : BeyTheorem24) (h : 0 < l) (ha : 0 < a) (hC : 0 < C) (hβ : 0 ≤ β)
    {J : Band} (hm : Admitted h C J) :
    ∃ z K : ℝ, 0 < z ∧ 0 ≤ K ∧ Tendsto (fun D => (law h ha D).real
      (accepted h ha C β z K J D)ᶜ) atTop (𝓝 0) := by
  obtain ⟨K,hK,hs⟩ := safe_law bey h ha hC
  obtain ⟨z,hz,hr⟩ := rich_law bey h ha hC hβ hm
  have ht := hs.add hr
  rw [add_zero] at ht
  refine ⟨z,K,hz,hK,squeeze_zero_norm' ?_ ht⟩
  filter_upwards [eventually_ge_atTop (2:ℕ)] with d hd
  rw [Real.norm_of_nonneg measureReal_nonneg,accepted,compl_compl,measureReal_def,
      measure_toMeasurable]
  haveI := wall_prob h hd
  refine (ENNReal.toReal_mono (measure_ne_top (wallLaw l d) _)
    ((raw_law h ha hd).measure_preimage_le _)).trans ?_
  rw [show dim d = d from max_eq_right hd]
  exact measureReal_union_le _ _

#print axioms kept
#print axioms good_law
end SixBirdsBH.Replica.Gravitational.HardRecord
