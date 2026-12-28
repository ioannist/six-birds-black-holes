import SixBirdsBH.Replica.Gravitational.EditedRatio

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
abbrev World := Sample × ℝ
abbrev μ (d : ℕ) := MeasureSpaceOf s.h s.ha d
abbrev frame (d : ℕ) (w : World) := trial s.h s.ha s.C₀ (s.R d) w
abbrev level (d : ℕ) (w : World) := v.E s.Φ (frame s d w)
abbrev link (d : ℕ) (w : World) := selectedBohrCoupling (canonicalHeatQ s.l) (v.B (frame s d w))
abbrev prior (d : ℕ) (w : World) := gibbs s.β (level s v d w) s.J

def readout (δ : ℝ) (f : ℝ → Tape m → ℝ) (d : ℕ) (w : World) :=
  jointBorn (level s v d w) (link s v d w) s.g s.Ω δ (prior s v d w) f

def lower := match s.J with | .none => 0 | .some z => z.1
def upper := match s.J with | .none => cap s.C₀ s.Φ | .some z => z.2

theorem positive :
    0 < (bohrEquilibriumEnergyLaw s.h s.C₀ : Measure ℝ) (Icc (lower s) (upper s)) := by
  have hm := s.hm
  unfold lower upper
  cases hJ : s.J with
  | none => rw [full_measure s.h s.pos s.hΦ];exact zero_lt_one
  | some z => rw [hJ] at hm;exact hm

theorem in_range {w : World} (hw : w.2 ∈ Icc 1 2) (d : ℕ) :
    ∀ i, level s v d w i ∈ Icc 0 (cap s.C₀ s.Φ) := by
  obtain ⟨hb,hd,hp⟩ := full_source s.h s.pos s.a (readRaw d w.1) s.hΦ hw
  cases v
  · exact hb
  · exact hd
  · exact hp

theorem slope (d : ℕ) : ∀ᵐ w ∂μ s d, w.2 ∈ Icc 1 2 :=
  (measurePreserving_snd (μ := s.μ d) (ν := plusBohrSplitMeasure)).quasiMeasurePreserving.ae
    (show ∀ᵐ ξ ∂plusBohrSplitMeasure, ξ ∈ Icc (1:ℝ) 2 from ae_restrict_mem measurableSet_Icc)

theorem prior_eq {w : World} (hw : w.2 ∈ Icc 1 2)
    (hz : 0 < massAt s.β (lower s) (upper s) (level s v D w)) :
    prior s v D w = thermal s.β (lower s) (upper s) (level s v D w) := by
  unfold prior lower upper
  unfold lower upper at hz
  cases hJ : s.J with
  | none => exact (whole s.β _ _ (in_range s v hw D)).symm
  | some z =>
    rw [hJ] at hz
    let E := level s v D w
    have hu : (slots E (some z)).Nonempty := by
      by_contra he
      apply hz.ne'
      refine Finset.sum_eq_zero fun i _ => if_neg fun hi' =>
        he ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi'⟩⟩
    rw [gibbs,filled,if_pos hu]
    ext i
    simp only [BohrSourcePriors.population,slots,Finset.mem_filter,
      Finset.mem_univ,true_and,Finset.sum_filter,wt,thermal,massAt,stub]
    by_cases h : level s v D w i ∈ Icc z.1 z.2 <;> simp only [h, if_true,if_false,zero_div]

#print axioms readout
#print axioms lower
#print axioms upper
#print axioms positive
#print axioms in_range
#print axioms slope
#print axioms prior_eq
end SixBirdsBH.Replica.Gravitational.MarkedLimit.Edited
