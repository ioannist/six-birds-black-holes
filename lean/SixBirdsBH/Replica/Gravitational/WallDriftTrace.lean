import SixBirdsBH.Replica.Gravitational.WallDriftFamily

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.WallInverse
open Filter MeasureTheory MeasureTheory.Measure Set Real
open scoped ENNReal Topology Interval
set_option maxHeartbeats 650000

open BohrThermalEmissionContinuumReturn BohrBeyEquilibrium
variable {lam : ℝ} {f g : ℝ → ℝ}

open BohrSpectralQuantiles
variable {D : ℕ} {a b C K : ℝ} (hl : 0 < lam) (hd : 0 < D)

variable {X : Fin D → ℝ}

variable {V v : ℝ → ℝ}

open BohrBeyRigidity

variable (bey : BeyTheorem24)


variable {b₀ : ℝ} (hb₀ : 0 < b₀) (m : ℕ)

variable {P Q : ℕ → ℝ} {R : ℝ}

open Polynomial.Chebyshev


include hl

theorem ward_growth : familyGrowth (bohrRawRadius lam) (bohrWardMode lam) ∧
    familyGrowth (bohrRawRadius lam) (fun m => deriv (bohrWardMode lam m)) := by
  obtain ⟨R,C₀,C₁,CL,hr,hC₀,hC₁,hCL,hL,hφ⟩ := bohr_ward_native_envelopes hl
  have he {x : ℝ} (hx : |x| ≤ bohrRawRadius lam) : x ∈ Ioo (-R) R :=
    abs_lt.mp (hx.trans_lt ((band_inside hl).trans hr))
  exact ⟨⟨_,(growth_const C₀).mul (growth_exp (lam/2)),fun m x hx => (hφ m x (he hx)).2.1⟩,
    ⟨_,((growth_const C₁).mul (growth_index.pow 2)).mul (growth_exp (lam/2)),
      fun m x hx => (hφ m x (he hx)).2.2⟩⟩

theorem trace_growth :
    familyGrowth (bohrRawRadius lam) (fun m => deriv (bohrWardTraceMode lam m)) ∧
    familyGrowth (bohrRawRadius lam) (fun m => deriv (deriv (bohrWardTraceMode lam m))) := by
  have hg : safeGrowth (fun m => (m+1:ℝ)^2/4) := by
    simp_rw [div_eq_mul_inv]
    exact (growth_index.pow 2).mul (growth_const _)
  have he := hg.family (bohrRawRadius lam)
  have hp := bohr_raw_q_profile_smooth hl
  have h := familyGrowth.fixed hp.continuous (bohrRawRadius lam)
  have k := familyGrowth.fixed (hp.continuous_deriv (by simp)) (bohrRawRadius lam)
  obtain ⟨hu,hv⟩ := ward_growth hl
  exact ⟨(he.mul (hu.mul h)).restrictEq (fun m _ hx =>
    trace_factor hl m (bohr_raw_q_profile_positive hl hx).ne'),
    (he.mul ((hv.mul h).add (hu.mul k))).restrictEq (fun m _ hx => trace_second hl m hx)⟩

theorem clip_ge : 1 ≤ bohrWardModeClipPrice lam m := by
  let F (z : ℝ) := |deriv (bohrWardTraceMode lam m) z|
  have hF : Continuous F := ((trace_smooth m lam).continuous_deriv le_rfl).abs
  change 1 ≤ 1 + sSup (F '' Icc (-wall lam) (wall lam))
  have hz : (0:ℝ) ∈ Icc (-wall lam) (wall lam) := ⟨by linarith [wall_pos hl],(wall_pos hl).le⟩
  exact le_add_of_nonneg_right ((abs_nonneg _).trans
    (le_csSup (isCompact_Icc.image hF).bddAbove ⟨0,hz,rfl⟩))

theorem level_ge : (m+1:ℝ) ≤ level lam m := by
  have hn : (1:ℝ) ≤ m+1 := by simp
  exact (by nlinarith : (m+1:ℝ) ≤ (m+1:ℝ)^2).trans
    (le_mul_of_one_le_right (sq_nonneg _) (clip_ge hl m))

#print axioms ward_growth
#print axioms trace_growth
#print axioms clip_ge
#print axioms level_ge
end SixBirdsBH.Replica.Gravitational.WallInverse
