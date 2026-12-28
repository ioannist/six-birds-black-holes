import SixBirdsBH.Replica.Gravitational.WallArcSelected

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.WallInverse
open Filter MeasureTheory MeasureTheory.Measure Set Real
open scoped ENNReal Topology Interval
set_option maxHeartbeats 650000

open BohrThermalEmissionContinuumReturn BohrBeyEquilibrium
variable {lam : ℝ} {f g : ℝ → ℝ}

open BohrSpectralQuantiles
variable {D : ℕ} {a b C K : ℝ} (hl : 0 < lam) (hd : 0 < D)

def rank (_hd : 0 < D) (n : ℕ) := ((min n D:ℕ):ℝ)/D

theorem rank_mem (n : ℕ) : rank hd n ∈ Icc 0 1 := by
  have hp : (0:ℝ) < D := by exact_mod_cast hd
  refine ⟨by unfold rank;positivity,(div_le_one hp).mpr ?_⟩
  exact_mod_cast min_le_right n D

def cut (n : ℕ) := quantile hl (rank_mem hd n)

theorem cut_mem (n : ℕ) : cut hl hd n ∈ Icc (-bohrRawRadius lam) (bohrRawRadius lam) :=
  abs_le.mp (quantile_spec hl (rank_mem hd n)).1

theorem cut_at (n : ℕ) (hn : n ≤ D) : cumulative lam (cut hl hd n) = (n:ℝ)/D := by
  exact (quantile_spec hl (rank_mem hd n)).2.trans (by rw [rank,min_eq_left hn])

theorem cut_zero : cut hl hd 0 = -bohrRawRadius lam := by
  have ha := (bohr_raw_radius_lt_wall hl).1
  apply (cumulative_geometry hl).2.1.injOn (cut_mem hl hd 0)
    (left_mem_Icc.mpr (by linarith))
  rw [cut_at hl hd _ (Nat.zero_le _),(cumulative_geometry hl).2.2.1]
  simp

theorem cut_last : cut hl hd D = bohrRawRadius lam := by
  have ha := (bohr_raw_radius_lt_wall hl).1
  apply (cumulative_geometry hl).2.1.injOn (cut_mem hl hd D)
    (right_mem_Icc.mpr (by linarith))
  rw [cut_at hl hd _ le_rfl,(cumulative_geometry hl).2.2.2,div_self (by positivity)]

theorem cut_classical (i : Fin D) : cut hl hd (i.val+1) = classicalLocation hl i := by
  apply (cumulative_geometry hl).2.1.injOn (cut_mem hl hd _)
    (abs_le.mp (raw_locations hl i).1)
  rw [cut_at hl hd _ i.isLt,(raw_locations hl i).2.1]
  push_cast
  rfl

theorem adjacent (i : Fin D) :
    cut hl hd i.val < cut hl hd (i.val+1) ∧
    (∫ x in cut hl hd i.val..cut hl hd (i.val+1), bohrRawQDensity lam x) = (D:ℝ)⁻¹ := by
  have lt : cut hl hd i.val < cut hl hd (i.val+1) := by
    apply ((cumulative_geometry hl).2.1.lt_iff_lt (cut_mem hl hd _) (cut_mem hl hd _)).mp
    rw [cut_at hl hd _ i.isLt.le,cut_at hl hd _ i.isLt]
    apply div_lt_div_of_pos_right _ (by positivity)
    exact_mod_cast Nat.lt_succ_self _
  have hi := (density_cont hl).intervalIntegrable (μ := volume)
  refine ⟨lt,?_⟩
  rw [←intervalIntegral.integral_interval_sub_left
    (hi (-bohrRawRadius lam) (cut hl hd (i.val+1))) (hi _ (cut hl hd i.val))]
  change cumulative lam _ - cumulative lam _ = _
  rw [cut_at hl hd _ i.isLt,cut_at hl hd _ i.isLt.le]
  push_cast
  ring

#print axioms rank
#print axioms rank_mem
#print axioms cut
#print axioms cut_mem
#print axioms cut_at
#print axioms cut_zero
#print axioms cut_last
#print axioms cut_classical
#print axioms adjacent
end SixBirdsBH.Replica.Gravitational.WallInverse
