import SixBirdsBH.Replica.Gravitational.MarkedTail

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
open RecordKernel
namespace Setup
variable (s : Setup) (c : Mesh s.T)

variable {Z : ℕ → Type*} [∀ k, MetricSpace (Z k)] [∀ k, CompactSpace (Z k)]
  (b : ∀ k, Meter (Z k))

def part (K j : ℕ) (e : ℝ) (r : Tape (c.N j)) :=
  ∑ k ∈ Finset.range K, s.one c (b k) k j e r

def full (j : ℕ) := s.part c b (c.N j+1) j

def prediction (K : ℕ) := ∑ k ∈ Finset.range K, s.nativeValue (b k) k

omit [∀ k, CompactSpace (Z k)] in
theorem part_eq (K j : ℕ) (e : ℝ) (r : Tape (c.N j)) :
    s.part c b K j e r =
      if events r < K then s.one c (b (events r)) (events r) j e r else 0 := by
  unfold part
  split
  · rename_i h
    exact Finset.sum_eq_single_of_mem _ (Finset.mem_range.mpr h) fun k _ hne =>
      supported_count _ _ _ _ _ _ _ hne
  · rename_i h
    exact Finset.sum_eq_zero fun k hk =>
      supported_count _ _ _ _ _ _ _ (ne_of_lt ((Finset.mem_range.mp hk).trans_le (not_lt.mp h)))

omit [∀ k, CompactSpace (Z k)] in
theorem full_eq (j : ℕ) (e : ℝ) (r : Tape (c.N j)) :
    s.full c b j e r = s.one c (b (events r)) (events r) j e r := by
  rw [full,part_eq,if_pos (Nat.lt_succ_iff.mpr (events_le r))]

omit [∀ k, CompactSpace (Z k)] in
theorem part_borel (K j : ℕ) : JointBorel (s.part c b K j) :=
  fun p => Finset.measurable_fun_sum _ fun k _ => s.one_borel c (b k) k j p

theorem all_bound (hF : 0 ≤ F) (hb : ∀ k, ‖(b k).score‖ ≤ F)
    (K j : ℕ) (e : ℝ) (r : Tape (c.N j)) : |s.part c b K j e r| ≤ F := by
  rw [part_eq]
  split
  · exact (s.one_bound c _ _ _ _ _).trans (hb _)
  · rwa [abs_zero]

theorem full_change (hF : 0 ≤ F) (hb : ∀ k, ‖(b k).score‖ ≤ F)
    {K : ℕ} (hK : 0 < K) (j : ℕ) (e : ℝ) (r : Tape (c.N j)) :
    |s.full c b j e r - s.part c b K j e r| ≤ (F / (K:ℝ)) * events r := by
  rw [full_eq,part_eq]
  split
  · rw [sub_self,abs_zero]; positivity
  · rename_i h
    rw [sub_zero]
    refine ((s.one_bound c _ _ _ _ _).trans (hb _)).trans ?_
    have he : (K:ℝ) ≤ events r := by exact_mod_cast not_lt.mp h
    exact (le_of_eq (div_mul_cancel₀ _ (by positivity : (K : ℝ) ≠ 0)).symm).trans
      (mul_le_mul_of_nonneg_left he (by positivity))

end Setup

#print axioms Setup.part_eq
#print axioms Setup.full_eq
#print axioms Setup.part_borel
#print axioms Setup.all_bound
#print axioms Setup.full_change
end SixBirdsBH.Replica.Gravitational.MarkedLimit
