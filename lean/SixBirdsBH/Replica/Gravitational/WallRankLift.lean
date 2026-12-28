import SixBirdsBH.Replica.Gravitational.WallRankIntegral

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

variable {P Q : ℝ → ℝ → ℝ} {n : ℕ}

theorem Family.base (hf : Continuous f) (n : ℕ) : Family n (fun t _ => f t) := by
  have hh : Continuous (Function.uncurry (fun t (_ : ℝ) => f t)) := hf.comp continuous_fst
  cases n with
  | zero => exact hh
  | succ n =>
    refine ⟨hh,fun _ => differentiable_const _,?_⟩
    simp only [deriv_const']
    exact Family.fixed contDiff_const

include hl

theorem Family.lifts (h : Family 4 P) : Family 3 (fun t => lift lam (P t)) := by
  let c (x : ℝ) := W (wall lam) x^2 * bohrRawQProfile lam x / safe lam x
  have hq : ContDiff ℝ 3 (bohrRawQProfile lam) :=
    (bohr_raw_q_profile_smooth hl).of_le (by norm_num)
  have hw : ContDiff ℝ 3 (W (wall lam)) := by unfold W;fun_prop
  have ht : ContDiff ℝ 3 (gap lam) :=
    (show ContDiff ℝ 3 smoothTransition from smoothTransition.contDiff (n := 3)).comp
      (show ContDiff ℝ 3 (fun x : ℝ => x^2-(bohrRawRadius lam)^2) by fun_prop)
  have hc : ContDiff ℝ 3 c := ((hw.pow 2).mul hq).div
    (((hw.mul hq).pow 2).add ht) (fun x => (safe_pos hl x).ne')
  rw [show (fun t => lift lam (P t)) = fun t x => c x*arcs lam (P t) x by
    funext t x;unfold c lift; ring]
  exact (Family.fixed (n := 3) (by simpa using hc : ContDiff ℝ (3:ℕ) c)).mul
    (h.chords (on_arc _))

theorem Family.score (h : Family 3 P) : Family 2 (fun t => xi hl (potential lam) (P t)) := by
  have hp : ContDiff ℝ (↑(2:ℕ)+1) (potential lam) := (regular hl).of_le (by norm_num)
  exact ((Family.fixed (n := 2) hp.deriv').mul h.lower).sub
    ((Family.fixed contDiff_const).mul (h.chords (on_q hl)))

theorem Family.defects (h : Family 4 P) : Family 2 (fun t => defect hl (P t)) :=
  ((h.lifts hl).score hl).sub
    (h.lower.lower.sub (Family.base ((on_arc _).cont h.cont) 2))

#print axioms Family.base
#print axioms Family.lifts
#print axioms Family.score
#print axioms Family.defects
end SixBirdsBH.Replica.Gravitational.WallInverse
