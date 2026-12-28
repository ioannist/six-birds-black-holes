import SixBirdsBH.Replica.Gravitational.WallLatentVariation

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

variable {vD : ℕ → ℝ → ℝ} {S : ℝ} {x y z : ℝ}

variable (hf : ContDiff ℝ 2 f) (hr : Row b K (deriv f))

variable (hv : driftSmall lam vD) {F G F' G' : ℝ → ℝ → ℝ}


def warpedGoal (b₀ : ℝ) (vD : ℕ → ℝ → ℝ) (F G : ℝ → ℝ → ℝ) (g : ℝ → ℝ) :=
  Tendsto (fun d : ℕ => (d:ℝ)*(avgRate hl (displaced lam b₀ vD d) F G g - population hl F G g))
    atTop (𝓝 0)

include hb₀ hv

include bey in
theorem Projected.warped (h : Projected hl F) (k : Projected hl G)
    (hg : ContDiff ℝ 2 g) (ht : ∀ x, 0 < g x) :
    warpedGoal hl b₀ vD F G g := by
  let R := wall lam+1
  have hw : wall lam < R := by unfold R;linarith
  have hr := ((wall_pos hl).trans hw).le
  obtain ⟨A,hA⟩ := h.price R hr
  obtain ⟨B,hB⟩ := k.price R hr
  obtain ⟨C,hC⟩ := smooth_row (first hg) R
  obtain ⟨m,hm,hj⟩ := cap_price hg.continuous ht hr
  obtain ⟨S,hS⟩ := spatial_exists hl hb₀
  refine joint_limit hl bey ((band_inside hl).trans hw).le hA hB hC hm hj
    (displaced lam b₀ vD) (L := 2*S+1) (by linarith [hS.1])
    (hv.mono (fun d hu => displaced_measurable hl b₀ hu.1))
    (displaced_fits hl hb₀ hv hw) ?_
    (displaced_variation hl bey hb₀ (h.regular hl k hg) hv)
  filter_upwards [eventually_gt_atTop (0:ℕ),grain_fits S hw,hv] with d hd hu hvd
  exact (inside lam d).mono fun _ hx => shift_close hl hd hS hvd.2 hu.1 hx

theorem warped_congr (hF : matchOn b F F') (hG : matchOn b G G')
    (hb : wall lam < b) (h : warpedGoal hl b₀ vD F G g) :
    warpedGoal hl b₀ vD F' G' g := by
  unfold warpedGoal at *
  refine h.congr' ?_
  filter_upwards [displaced_fits hl hb₀ hv hb] with d hd
  rw [avg_eq hl hF hG hd,population_eq hl hF hG ((band_inside hl).trans hb).le]

#print axioms warpedGoal
#print axioms Projected.warped
#print axioms warped_congr
end SixBirdsBH.Replica.Gravitational.WallInverse
