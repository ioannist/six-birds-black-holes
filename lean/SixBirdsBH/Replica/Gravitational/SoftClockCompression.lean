import SixBirdsBH.Replica.Gravitational.SoftClockTransform
import SixBirdsBH.Replica.Gravitational.SoftClockDiagonal

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.SoftClock
open Matrix Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Matrix BigOperators Matrix.Norms.L2Operator
set_option maxHeartbeats 320000

open Real SixBirdsBH.Replica BohrThermalEmissionContinuumReturn

variable {l a : ℝ} {D : ℕ}

/-- The diagonal covariance in the raw probability chart. The
cancellation of the two leg scales leaves w(b) db, with no b multiplier. -/
def density (h : 0 < l) (hd : 0 < D) (i j : Fin D) (b : ℝ) :=
  bohrEmptyScalarPartition b * geom b *
  (∫ u, transfer h hd i b u) * (∫ u, transfer h hd j b u)

theorem one_cell (h : 0 < l) (ha : 0 < a) (hd : 0 < D) (i : Fin D) {b : ℝ} (hb : a ≤ b) :
    diagPoint h a hd i b =
      √(bohrEmptyScalarPartition b) * (√(geom b) * (∫ u, transfer h hd i b u)) := by
  rw [diagPoint,window,indicator_of_mem (mem_Ici.mpr hb),
    (transfer_integral h hd i (ha.trans_le hb)).2,mul_assoc]

theorem compressed (h : 0 < l) (ha : 0 < a) (hd : 0 < D) (i j : Fin D) :
    IntegrableOn (density h hd i j) (Ici a) ∧
    inner ℝ (diagonalVector h ha hd i) (diagonalVector h ha hd j) =
      ∫ b in Ici a, density h hd i j b := by
  have he : (Ici a).indicator (density h hd i j) =
      fun b => diagPoint h a hd i b * diagPoint h a hd j b := by
    funext b
    by_cases hb : a ≤ b
    · have hp := sinh_pos_iff.mpr (by linarith : 0 < b/4)
      have hh := cosh_pos (b/4)
      have hn := zero_le_one.trans (bohr_empty_scalar_partition_bound ha hb).1
      have hw : 0 ≤ geom b := by unfold geom; positivity
      rw [indicator_of_mem (mem_Ici.mpr hb),density,one_cell h ha hd i hb,one_cell h ha hd j hb]
      generalize (∫ u, transfer h hd i b u) = s
      generalize (∫ u, transfer h hd j b u) = t
      calc
        _ = (√(bohrEmptyScalarPartition b))^2 * (√(geom b))^2 * s * t := by
          rw [Real.sq_sqrt hn,Real.sq_sqrt hw]
        _ = _ := by ring
    · simp [hb,diagPoint,window]
  rw [← integrable_indicator_iff measurableSet_Ici,← integral_indicator measurableSet_Ici,
    he,diag_inner]
  exact ⟨(diag_point_estimate h ha hd i).1.integrable_mul
    (diag_point_estimate h ha hd j).1,rfl⟩

#print axioms one_cell
#print axioms compressed
end SixBirdsBH.Replica.Gravitational.SoftClock
