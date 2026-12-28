import SixBirdsBH.Replica.Gravitational.MarkedSlots

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.MarkedLimit
open Matrix Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Matrix BigOperators Matrix.Norms.L2Operator
set_option maxHeartbeats 480000
open SoftClock TwinRecord HardRecord BohrSpectralQuantiles BohrBeyEquilibrium BohrThermalEmissionContinuumReturn BohrBeyRigidity
variable {l a C β lo hi Φ M K L q g Ω T F S : ℝ} {D : ℕ}
variable {W : Type*} [MeasurableSpace W]

open SourceLimit
variable {n : ℕ → ℕ} {δ ε η r : ℝ} {k m : ℕ}
variable {H : Type*} [MetricSpace H] [CompactSpace H]
variable {R : ℝ} (hR : 0 ≤ R)

def rawSlot (T δ : ℝ) (j : ℕ) : {m : ℕ} → Tape m → ℝ × ℝ
  | 0,_ => (0,0)
  | m+1,r =>
    match r 0 with
    | none => rawSlot T δ j (Fin.tail r)
    | some ω => if events (Fin.tail r) = j then (T-m*δ,ω)
                else rawSlot T δ j (Fin.tail r)

def tapeIn (R : ℝ) (r : Tape m) := ∀ i ω, r i = some ω → |ω| ≤ R

theorem slot_eq {x : ℝ} (hx : |x| ≤ R) : (slot hR x).val = x := by
  rw [slot,projIcc_of_mem _ (show x ∈ Icc (-R) R from abs_le.mp hx)]

theorem reverse_raw (hδ : 0 ≤ δ) (hT : T ≤ R) (j : ℕ) (r : Tape m)
    (ht : m*δ ≤ T) (hr : tapeIn R r) :
    ((reverseSlot hR T δ j r).1.val, (reverseSlot hR T δ j r).2.val) = rawSlot T δ j r := by
  induction m with
  | zero => simp [reverseSlot,rawSlot,slot_eq hR (show |(0:ℝ)| ≤ R by simpa)]
  | succ m ih =>
    rw [Nat.cast_succ,add_mul,one_mul] at ht
    have hu := ih (Fin.tail r) (by linarith) (fun i => hr i.succ)
    rw [reverseSlot,rawSlot]
    cases he : r 0 with
    | none => exact hu
    | some ω =>
      have hw : |T-m*δ| ≤ R := by
        have := mul_nonneg (Nat.cast_nonneg (α := ℝ) m) hδ
        rw [abs_of_nonneg (by linarith : 0 ≤ T-m*δ)]
        linarith
      by_cases hj : events (Fin.tail r) = j
      · simp [hj,slot_eq hR hw,slot_eq hR (hr 0 _ he)]
      · simpa only [hj,if_false] using hu

namespace Setup
variable (s : Setup)

def radius := max s.T (2 * s.C₀)

theorem radius_pos : 0 ≤ s.radius := le_max_of_le_left s.hT

theorem physical_range (x : Cell s.l) :
    energyAt s.l s.Φ x ∈ Icc 0 s.radius := by
  have ha := (bohr_raw_radius_lt_wall s.h).1
  have he : energyAt s.l s.Φ x = (1-x.val/bohrRawRadius s.l)*s.C₀ := by
    unfold energyAt bohrSpectralEnergy C₀ SourceLimit.unitCost
    ring
  have hu : x.val / bohrRawRadius s.l ≤ 1 := (div_le_one ha).mpr x.2.2
  have hv : -1 ≤ x.val / bohrRawRadius s.l := (le_div_iff₀ ha).mpr (by simpa using x.2.1)
  rw [he]
  exact ⟨mul_nonneg (by linarith) s.pos.le,le_max_of_le_right
    (mul_le_mul_of_nonneg_right (by linarith) s.pos.le)⟩

theorem energy_range (w : Sample) (i : Fin D) : s.E D w i ∈ Icc 0 s.radius := by
  have he := s.physical_range (live s.h s.a D w i)
  rwa [physical_value] at he

theorem frequency_range (w : Sample) (f : BohrRadiation (s.E D w) m) :
    tapeIn s.radius (fun i => (f i).map Subtype.val) := by
  intro i ω he
  cases h : f i with
  | none => simp [h] at he
  | some v =>
    have hv := mem_emission_frequencies.mp v.2
    obtain ⟨j,k,hk⟩ := hv.2
    simp only [h,Option.map_some,Option.some.injEq] at he
    rw [← he,abs_of_pos hv.1,← hk]
    exact (sub_le_self _ (s.energy_range w k).1).trans (s.energy_range w j).2

end Setup

#print axioms slot_eq
#print axioms reverse_raw
#print axioms Setup.physical_range
#print axioms Setup.energy_range
#print axioms Setup.frequency_range
end SixBirdsBH.Replica.Gravitational.MarkedLimit
