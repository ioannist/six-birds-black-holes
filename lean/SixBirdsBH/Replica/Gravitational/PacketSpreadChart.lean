import SixBirdsBH.Replica.Gravitational.PacketSpreadGram
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Topology.Instances.Matrix

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.PacketSpread
open Matrix MeasureTheory Set Filter
open scoped ENNReal Topology Matrix BigOperators
set_option maxHeartbeats 1300000

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def Band.joint (b : Band) (ι : Type*) [Fintype ι] : Measure (ι → ℝ) :=
  Measure.pi fun _ => b.μ

omit [DecidableEq ι] in
theorem Band.joint_eq (b : Band) : b.joint ι =
    volume.restrict (Set.univ.pi (fun _ : ι => b.I)) := by
  rw [volume_pi,Measure.restrict_pi_pi]
  rfl

theorem Band.joint_ok (b : Band) {f : (ι → ℝ) → ℝ} (hf : Continuous f) :
    Integrable f (b.joint ι) := by
  rw [b.joint_eq]
  exact hf.continuousOn.integrableOn_compact (isCompact_univ_pi fun _ => b.compact)

def detAt (p : ι → ℝ → ℝ) (x : ι → ℝ) :=
  (Matrix.of fun i j => p i (x j)).det

theorem detAt_cont {p : ι → ℝ → ℝ} (hp : ∀ i, Continuous (p i)) :
    Continuous (detAt p) := by
  unfold detAt
  apply Continuous.matrix_det
  exact continuous_matrix fun i j => (hp i).comp (continuous_apply j)

theorem detAt_mix (p : ι → ℝ → ℝ) (C : Matrix ι ι ℝ) (x : ι → ℝ) :
    detAt (Band.mix p C) x = C.det * detAt p x := by
  have he : (Matrix.of fun i j => Band.mix p C i (x j)) =
      Cᵀ * (Matrix.of fun i j => p i (x j)) := by
    ext i j
    simp [Matrix.mul_apply,Band.mix,mul_comm]
  rw [detAt,he,det_mul,det_transpose,detAt]

structure Chart (ι : Type*) [Fintype ι] [DecidableEq ι] where
  b : Band
  p : ι → ℝ → ℝ
  f : ℝ → ℝ
  m : ι → ℝ
  hp : ∀ i, Continuous (p i)
  hf : Continuous f
  h0 : b.mass p = 1
  h1 : b.moments p f = diagonal m

namespace Chart

variable (A : Chart ι)

def statistic (x : ι → ℝ) := ∑ i, A.f (x i)
def center := ∑ i, A.m i
def dev (i : ι) (x : ℝ) := A.f x - A.m i
def price (i : ι) := ∫ x, A.p i x * A.p i x * (A.dev i x)^2 ∂A.b.μ
def spread := ∑ i, A.price i

theorem total_cont : Continuous A.statistic := by
  unfold statistic
  exact continuous_finset_sum _ (fun i _ => A.hf.comp (continuous_apply i))

theorem dev_cont (i : ι) : Continuous (A.dev i) := A.hf.sub continuous_const

theorem one (i j : ι) :
    (∫ x, A.p i x * A.p j x ∂A.b.μ) = if i=j then 1 else 0 := by
  simpa [Band.mass,Band.moments,Matrix.one_apply] using
    congrArg (fun M => M i j) A.h0

theorem mark (i j : ι) :
    (∫ x, A.p i x * A.p j x * A.dev i x ∂A.b.μ) = 0 := by
  have he : (∫ x, A.p i x * A.p j x * A.f x ∂A.b.μ) =
      if i=j then A.m i else 0 := by
    simpa [Band.moments,diagonal_apply] using congrArg (fun M => M i j) A.h1
  simp only [dev,mul_sub]
  have hu : Integrable (fun x => A.p i x * A.p j x * A.f x) A.b.μ :=
    A.b.ok (((A.hp i).mul (A.hp j)).mul A.hf)
  have hv : Integrable (fun x => A.p i x * A.p j x * A.m i) A.b.μ :=
    A.b.ok (((A.hp i).mul (A.hp j)).mul continuous_const)
  rw [integral_sub hu hv,integral_mul_const,he,A.one]
  split <;> ring

end Chart

#print axioms Band.joint_eq
#print axioms Band.joint_ok
#print axioms detAt_cont
#print axioms detAt_mix
#print axioms Chart.total_cont
#print axioms Chart.dev_cont
#print axioms Chart.one
#print axioms Chart.mark
end SixBirdsBH.Replica.Gravitational.PacketSpread
