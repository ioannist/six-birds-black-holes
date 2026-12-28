import SixBirdsBH.Replica.Gravitational.SoftClockScaled

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.SoftClock
open Matrix Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Matrix BigOperators Matrix.Norms.L2Operator
set_option maxHeartbeats 320000

open Real SixBirdsBH.Replica BohrThermalEmissionContinuumReturn

variable {l a : ℝ} {D : ℕ}

/-- The selected spectral response before integrating in u.  The
raw-to-physical density ratio multiplies the normalized cell. -/
def nativeCell (h : 0 < l) (hd : 0 < D) (i : Fin D) (u : ℝ) :=
  (cell h hd i).indicator (fun z =>
    √(canonicalQEdgeProbabilityDensity l z / rho z) * sigma l z * √(D:ℝ)) u

def transfer (h : 0 < l) (hd : 0 < D) (i : Fin D) (b u : ℝ) :=
  rho u * jacobi u b * nativeCell h hd i u

theorem in_band (h : 0 < l) (hd : 0 < D) {i : Fin D} {u : ℝ}
    (hu : u ∈ cell h hd i) : u ∈ Ioc (0:ℝ) (π/l) :=
  ⟨(quantile_at h hd _ i.isLt).1.1.trans_lt hu.1,
    hu.2.trans (quantile_at h hd _ i.isLt.le).1.2⟩

theorem transport_eq (h : 0 < l) (hd : 0 < D) (i : Fin D) (u : ℝ) :
    √(rho u)*nativeCell h hd i u = chartCell h hd i u := by
  by_cases hu : u ∈ cell h hd i
  · have hs := sqrt_pos.mpr (rho_pos (in_band h hd hu).1)
    rw [nativeCell,chartCell,indicator_of_mem hu,indicator_of_mem hu,profile,
        Real.sqrt_div (chart_nn h _)]
    field_simp
  · simp [nativeCell,chartCell,hu]

theorem transfer_eq (h : 0 < l) (hd : 0 < D) (i : Fin D) {b : ℝ} (hb : 0 < b) (u : ℝ) :
    √(geom b) * transfer h hd i b u =
      amplitude * (cotan (b/2) * (sin (u*b) * scaledCell h hd i sinWeight u)
        - cos (u*b) * scaledCell h hd i cosWeight u) := by
  by_cases hu : u ∈ cell h hd i
  · have hp := (in_band h hd hu).1
    calc
      _ = (√(rho u)*√(geom b)*jacobi u b) * chartCell h hd i u := by
        rw [← transport_eq h hd i u,transfer]
        linear_combination -√(geom b)*jacobi u b*nativeCell h hd i u * Real.sq_sqrt (rho_pos hp).le
      _ = _ := by
        rw [weighted_jacobi hp hb]
        unfold scaledCell
        ring
  · simp [transfer,nativeCell,scaledCell,chartCell,hu]

theorem transfer_integral (h : 0 < l) (hd : 0 < D) (i : Fin D) {b : ℝ} (hb : 0 < b) :
    Integrable (transfer h hd i b) ∧
    √(geom b) * (∫ u, transfer h hd i b u) =
      amplitude * (cotan (b/2) * (-(wave (scaledCell h hd i sinWeight) b).im)
        - (wave (scaledCell h hd i cosWeight) b).re) := by
  have hf := (scale_estimate h hd i small_sin).1
  have hg := (scale_estimate h hd i small_cos).1
  have hs := small_mul hf (m := fun u => sin (u*b)) ⟨by fun_prop,fun _ => abs_sin_le_one _⟩
  have hc := small_mul hg (m := fun u => cos (u*b)) ⟨by fun_prop,fun _ => abs_cos_le_one _⟩
  constructor
  · have ht := ((hs.const_mul (cotan (b/2))).sub hc).const_mul amplitude
    have hu := sinh_pos_iff.mpr (by positivity : 0 < b/4)
    have hv := cosh_pos (b/4)
    have hx : 0 < √(geom b) := by unfold geom; positivity
    refine (ht.const_mul (√(geom b))⁻¹).congr ?_
    filter_upwards with u
    dsimp only [Pi.sub_apply]
    rw [← transfer_eq h hd i hb u,inv_mul_cancel_left₀ hx.ne']
  · rw [(wave_components hf b).2,(wave_components hg b).1,
      ← integral_const_mul,← integral_const_mul,← integral_sub (hs.const_mul _) hc,← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ (transfer_eq h hd i hb))

#print axioms in_band
#print axioms transport_eq
#print axioms transfer_eq
#print axioms transfer_integral
end SixBirdsBH.Replica.Gravitational.SoftClock
