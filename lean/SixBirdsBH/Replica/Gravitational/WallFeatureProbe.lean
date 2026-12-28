import SixBirdsBH.Replica.Gravitational.WallFeatureFourier
import SixBirdsBH.Replica.Gravitational.SoftClockPairSpace

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.WallInverse
open Filter MeasureTheory MeasureTheory.Measure Set Real
open scoped ENNReal Topology Interval
set_option maxHeartbeats 650000

variable {lam b₀ B b x y t K M : ℝ} {n : ℕ}
variable {W : Type*} [MeasurableSpace W]
variable (hl : 0 < lam) (h₀ : 0 < b₀) (hB : 0 < B) (hb : b ∈ Icc b₀ B)

open SoftClock

theorem transfer_eq (b : ℝ) (n : ℕ) : transferWeight b n = alpha b n := rfl

/-- Literal pair feature on the full square, including the imaginary
order sliver. Its extension outside the common chamber is irrelevant. -/
def probe (lam b₀ x y : ℝ) (p : Channel) :=
  if |x| ≤ chamber lam ∧ |y| ≤ chamber lam then
    density p.1 * √(bohrEmptyScalarPartition (max b₀ p.1) * transferWeight p.1 p.2) /
      (2*diskScale lam) * waveKernel lam p.1 p.2 x y * kernelInverse lam x y
  else 0

def rawProbe (lam x y : ℝ) (p : Channel) :=
  density p.1 * √(bohrEmptyScalarPartition p.1 * transferWeight p.1 p.2) /
    (2*diskScale lam) * waveKernel lam p.1 p.2 x y / nativeGamma lam x y

theorem wave_meas {r X Y : W → ℝ} {m : W → ℕ} (lam : ℝ)
    (hr : Measurable r) (hm : Measurable m) (hx : Measurable X) (hy : Measurable Y) :
    Measurable (fun w => waveKernel lam (r w) (m w) (X w) (Y w)) := by
  refine angular_meas lam (P := fun w d => cos (2*π*m w*d/(r w))) hr hx hy ?_
  unfold Function.uncurry
  fun_prop

include hl

theorem probe_exact {p : Channel} (hb : b₀ ≤ p.1)
    (hx : |x| ≤ chamber lam) (hy : |y| ≤ chamber lam) :
    probe lam b₀ x y p = rawProbe lam x y p := by
  rw [probe, if_pos ⟨hx,hy⟩,max_eq_right hb,inverse_exact hl hx hy]
  exact (div_eq_mul_inv _ _).symm

include h₀
theorem probe_meas {u v : W → ℝ} {p : W → Channel}
    (hu : Measurable u) (hv : Measurable v) (hp : Measurable p) :
    Measurable (fun w => probe lam b₀ (u w) (v w) (p w)) := by
  have hr := hp.fst
  have hm := hp.snd
  have hd := (SoftClock.det_meas h₀).comp hr
  have he : Measurable fun w => density (p w).1 := by unfold density;fun_prop
  have hf := wave_meas lam hr hm hu hv
  have hi := (inverse_smooth hl).continuous.measurable.comp (hu.prodMk hv)
  unfold probe
  simp_rw [transfer_eq]
  refine Measurable.ite ((measurableSet_le hu.abs measurable_const).inter
    (measurableSet_le hv.abs measurable_const)) ?_ measurable_const
  exact ((((he.mul (hd.mul (alpha_meas hr hm)).sqrt).div_const _).mul hf).mul hi)

#print axioms transfer_eq
#print axioms probe
#print axioms rawProbe
#print axioms wave_meas
#print axioms probe_exact
#print axioms probe_meas
end SixBirdsBH.Replica.Gravitational.WallInverse
