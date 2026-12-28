import SixBirdsBH.Prediction.GridMargins.Source

noncomputable section
namespace SixBirdsBH.Prediction.GridMargins
open SixBirdsBH.Evaporation SixBirdsBH.Information SixBirdsBH.Prediction

/-- Literal refinement commutes with the original unit-entropy Hawking map. -/
theorem hawk_scaled_commutes (N r : ℕ) (i : EntropyGrid N) :
    hawkEntropy (scaledIndex N r (i.val:ℝ))=
      scaledIndex N r ((hawkingEntropy i).val:ℝ) := by
  apply Fin.ext
  simp only [hawkEntropy,scaledIndex]
  rw [entropyIndex_nat N i.val (by omega),
    entropyIndex_nat N (hawkingEntropy i).val (by omega)]
  change min (r*i.val+r) (r*N)=r*min (i.val+1) N
  by_cases h : i.val+1≤N
  · rw [min_eq_left h,min_eq_left (by nlinarith : r*i.val+r≤r*N)]
    ring
  · rw [min_eq_right (by omega : N ≤ i.val+1),min_eq_right (by nlinarith : r*N≤r*i.val+r)]

theorem hawk_readout (N r : ℕ) (hr : 0<r) (s : ℝ)
    (hs : ((entropyIndex N s).val:ℝ)=s) :
    ((hawkEntropy (scaledIndex N r s)).val:ℝ)/(r:ℝ)=min (s+1) (N:ℝ) := by
  have hrpos : (0:ℝ)<r := by exact_mod_cast hr
  change ((min (r*(entropyIndex N s).val+r) (r*N):ℕ):ℝ)/(r:ℝ)=_
  rw [Nat.cast_min,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,hs]
  rw [show (r:ℝ)*s+r=r*(s+1) by ring,← mul_min_of_nonneg _ _ (le_of_lt hrpos)]
  field_simp

variable {D F Z : Type*} {N : ℕ} [Fintype D] [DecidableEq D]
  [Fintype F] [DecidableEq F] [Fintype Z] [DecidableEq Z]
  {order : ClassicalWires D F Z ≃ Fin N}

theorem classical_hawk_readout (S : LegalSchedule order) (r : ℕ) (hr : 0<r)
    (d : D→Bool) (f : F→Bool) (t : EvaporationClock N) :
    ((hawkEntropy (classical S r (t,(d,f))).2).val:ℝ)/(r:ℝ)=
      min (S.entropy (classicalScheduleInitial d f) t.val+1) (N:ℝ) :=
  hawk_readout N r hr _ (classical_grid_exact S d f t.val)

theorem quantum_hawk_readout (S : LegalSchedule order) (r : ℕ) (hr : 0<r)
    (f : F→Bool) (t : EvaporationClock N) :
    ((hawkEntropy (quantum S r (t,f)).2).val:ℝ)/(r:ℝ)=
      min (S.entropy (quantumScheduleInitial f) t.val+1) (N:ℝ) :=
  hawk_readout N r hr _ (quantum_grid_exact S f t.val)

theorem zero_refinement (N : ℕ) (s : ℝ) : scaledIndex N 0 s=0 := by
  apply Fin.ext
  simp [scaledIndex]

#print axioms hawk_scaled_commutes
#print axioms hawk_readout
#print axioms classical_hawk_readout
#print axioms quantum_hawk_readout
#print axioms zero_refinement
end SixBirdsBH.Prediction.GridMargins
