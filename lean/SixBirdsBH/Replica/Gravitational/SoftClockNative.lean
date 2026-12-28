import SixBirdsBH.Replica.Gravitational.SoftClockBudget
import SixBirdsBH.Replica.Gravitational.SoftClockOriginalLaw
import SixBirdsBH.Replica.Gravitational.SoftClockReference
import SixBirdsBH.Replica.Gravitational.SoftClockCompression

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.SoftClock
open Matrix Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Matrix BigOperators Matrix.Norms.L2Operator
set_option maxHeartbeats 320000

open SixBirdsQGGR SixBirdsBH.Decoding SixBirdsBH.Evaporation SixBirdsBH.Recovery
open SixBirdsBH.Limits.NativeWordSource SixBirdsBH.Replica.Scrambling

open ProbabilityTheory
variable {l a : ℝ} {D : ℕ}

def fixedM (l a : ℝ) := budget l a (offPrice l) (diagCap l a)

theorem native_tail (h : 0 < l) (ha : 0 < a) (hd : 2 ≤ D)
    (r e : ListOf D) (W : Matrix.unitaryGroup (Fin D) ℂ) :
    let v := diagonalVector h ha (lt_of_lt_of_le (by decide : 0 < 2) hd)
    let μ := selected h ha v
    Tail μ (byValues μ (oldLevel l r) (off l e W) l a) (fixedM l a) := by
  intro v μ
  haveI : IsProbabilityMeasure μ := (measured_source h ha hd v).1
  have hm := values_meas (b₀ := a) μ (oldLevel l r) (off l e W) h (reference_unit h r)
  apply markov μ (by omega) _ (measured_norm _ hm) (budget_pos _ _ _ _)
  exact moment h ha hd v _ _ (diagCap_nn l a) (diagonal_le h ha _) (reference_unit h r)
    (off_le l e W)

/-- One fixed M for the original signed interaction at every dimension,
and a charged radiation decoder at a tick chosen before the raw draw,
both Gaussian vectors and the independent uniform scalar. No tail or
covariance hypothesis is supplied. -/
theorem native_clock {Φ g Ω δ ε : ℝ} (h : 0 < l) (ha : 0 < a)
    (hΦ : 0 < Φ) (hg : 0 < g) (hΩ : 0 < Ω) (hδ : 0 < δ)
    (hε : 0 < ε) (hε' : ε ≤ 1) :
    0 < fixedM l a ∧ ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℕ in atTop,
      let D := 2 ^ d
      ∃ hd : 2 ≤ D, ∀ (r e : ListOf D) (W : Matrix.unitaryGroup (Fin D) ℂ),
        let v := diagonalVector h ha (lt_of_lt_of_le (by decide : 0 < 2) hd)
        let μ := selected h ha v
        letI : IsProbabilityMeasure μ := (measured_source h ha hd v).1
        let B := byValues μ (oldLevel l r) (off l e W) l a
        Tail μ B (fixedM l a) ∧ OnSource C l a Φ g Ω ε hδ μ (readRaw D) B := by
  have hM : 0 < fixedM l a := budget_pos _ _ _ _
  obtain ⟨C,hC,hc⟩ := of_tail (W := Sample) h ha hΦ hg hΩ hδ hε hε'
  have hp : Tendsto (fun d : ℕ => 2^d) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b => ⟨b,fun d hd => hd.trans Nat.lt_two_pow_self.le⟩
  refine ⟨hM,C,hC,?_⟩
  filter_upwards [hc,hp.eventually (eventually_ge_atTop 2),
    hp.eventually (bohr_native_soft_spectral_gap (W := Sample) h ha hΦ),
    hp.eventually (bohr_native_soft_ground_rates (W := Sample) h ha hΦ hg hΩ)]
    with d hc' hD hs hr
  intro D
  have hd : 2 ≤ D := hD
  refine ⟨hd,?_⟩
  intro r e W v μ B
  haveI : IsProbabilityMeasure μ := (measured_source h ha hd v).1
  let raw := readRaw D
  have hm := read_meas D
  have he := (measured_source h ha hd v).2
  have hB := values_meas (b₀ := a) μ (oldLevel l r) (off l e W) h (reference_unit h r)
  let entries (w : Sample) : Entries D := fun i j => B w i j
  let K := condDistrib entries raw μ
  let T (w : Sample) := record (raw w,entries w)
  obtain ⟨hj,hu,ht⟩ := conditional_law l μ raw hm he B hB
  have htail := native_tail h ha hd r e W
  refine ⟨htail,hj,hu,?_,(hs μ raw hm he).1,hr μ raw hm he B hB,
    hc' μ raw hm he B hB (fixedM l a) hM htail⟩
  intro w
  refine ⟨(ht w).1,(ht w).2,?_⟩
  exact (center l a Φ μ raw hm he w).trans (by
    have hh := center l a Φ (joint l K) (rawAt D) (raw_meas D) (original h hd K).2 (T w)
    rw [show rawAt D (T w) = raw w from (ht w).1] at hh
    exact hh.symm)

#print axioms native_tail
#print axioms native_clock
end SixBirdsBH.Replica.Gravitational.SoftClock
