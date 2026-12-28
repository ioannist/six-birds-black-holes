import SixBirdsBH.Replica.Gravitational.EditedTilt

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


abbrev History (R : ℝ) (k : ℕ) := Fin k → Entry R
def history (hR : 0 ≤ R) (k : ℕ) (T δ : ℝ) (z : Tape m) : History R k :=
  fun i => reverseSlot hR T δ i.rev.val z

def travel (z y : Tape m) := ∑ i, bohrOptFreqDist (z i) (y i)
theorem travel_nn (z y : Tape m) : 0 ≤ travel z y := by
  refine Finset.sum_nonneg fun i _ => ?_
  cases z i <;> cases y i <;> simp [bohrOptFreqDist]

theorem same_slots (hR : 0 ≤ R) (T δ : ℝ) (z y : Tape m)
    (he : ∀ i, (z i).isSome = (y i).isSome) :
    events z = events y ∧
    ∀ j, dist (reverseSlot hR T δ j z) (reverseSlot hR T δ j y) ≤ travel z y := by
  induction m with
  | zero => simp [events,reverseSlot,travel]
  | succ m ih =>
    obtain ⟨hc,hs⟩ := ih (Fin.tail z) (Fin.tail y) (fun i => he i.succ)
    have ht : travel z y = bohrOptFreqDist (z 0) (y 0) + travel (Fin.tail z) (Fin.tail y) :=
      Fin.sum_univ_succ _
    have h := he 0
    rw [events_cons z,events_cons y,hc,ht]
    cases hz : z 0 <;> cases hy : y 0 <;> simp [hz,hy] at h
    · simp only [reverseSlot,hz,hy,bohrOptFreqDist,zero_add]
      exact ⟨trivial,hs⟩
    rename_i u v
    refine ⟨by simp,fun j => ?_⟩
    simp only [reverseSlot,hz,hy,hc,bohrOptFreqDist]
    split
    · rw [Prod.dist_eq,dist_self,max_eq_right dist_nonneg]
      refine le_trans ?_ (le_add_of_nonneg_right (travel_nn _ _))
      simpa only [Real.dist_eq,NNReal.coe_one,one_mul] using
        (LipschitzWith.projIcc (neg_le_self hR)).dist_le_mul u v
    exact (hs j).trans (le_add_of_nonneg_left (abs_nonneg _))

def fixedCount (hR : 0 ≤ R) (T δ : ℝ) (f : C(History R k,ℝ)) (z : Tape m) : ℝ :=
  if k = events z then f (history hR k T δ z) else 0

theorem fixed_bound (hR : 0 ≤ R) (T δ : ℝ) (f : C(History R k,ℝ)) (z : Tape m) :
    |fixedCount hR T δ f z| ≤ ‖f‖ := by
  unfold fixedCount;split
  · exact f.norm_coe_le_norm _
  simpa using norm_nonneg f

theorem fixed_lip (hR : 0 ≤ R) (T δ : ℝ) {f : C(History R k,ℝ)}
    {A : ℝ≥0} (hf : LipschitzWith A f) (m : ℕ) :
    IsBohrRecordLipschitz A (fixedCount (m:=m) hR T δ f) := by
  intro z y he
  obtain ⟨hc,hs⟩ := same_slots hR T δ z y he
  simp only [fixedCount,hc]
  split
  · rw [←Real.dist_eq]
    exact (hf.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left
      ((dist_pi_le_iff (travel_nn z y)).mpr fun i => hs _) A.coe_nonneg)
  simpa using mul_nonneg A.coe_nonneg (travel_nn z y)

#print axioms history
#print axioms travel
#print axioms travel_nn
#print axioms same_slots
#print axioms fixedCount
#print axioms fixed_bound
#print axioms fixed_lip
end SixBirdsBH.Replica.Gravitational.MarkedLimit.Edited
