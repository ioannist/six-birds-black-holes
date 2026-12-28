import SixBirdsBH.Replica.Gravitational.PacketSpreadBasis
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.PacketSpread
open Matrix MeasureTheory Set Filter
open scoped ENNReal Topology Matrix BigOperators
set_option maxHeartbeats 1300000

/-- The measure on the full one-particle box. The square root of the
potential weight is included in the polynomial frame. -/
structure Band where
  I : Set ℝ
  compact : IsCompact I

namespace Band
variable (b : Band)
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def μ : Measure ℝ := volume.restrict b.I

instance fin : IsFiniteMeasure b.μ :=
  ⟨by rw [μ,Measure.restrict_apply_univ]; exact b.compact.measure_lt_top⟩

theorem ok {f : ℝ → ℝ} (hf : Continuous f) : Integrable f b.μ :=
  hf.continuousOn.integrableOn_compact b.compact

def moments (p : ι → ℝ → ℝ) (f : ℝ → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j => ∫ x, p i x * p j x * f x ∂b.μ

def mass (p : ι → ℝ → ℝ) := b.moments p (fun _ => 1)

def mix (p : ι → ℝ → ℝ) (C : Matrix ι ι ℝ) (i : ι) (x : ℝ) :=
  ∑ j, p j x * C j i

omit [DecidableEq ι] in
theorem mix_cont {p : ι → ℝ → ℝ} (hp : ∀ i, Continuous (p i)) (C : Matrix ι ι ℝ)
    (i : ι) : Continuous (mix p C i) := by
  unfold mix
  fun_prop

omit [DecidableEq ι] [Fintype ι] in
theorem symmetric (p : ι → ℝ → ℝ) (f : ℝ → ℝ) : (b.moments p f).IsHermitian := by
  ext i j
  simp [moments,mul_comm (p j _)]

theorem change_frame {p : ι → ℝ → ℝ} (hp : ∀ i, Continuous (p i)) {f : ℝ → ℝ}
    (hf : Continuous f) (C : Matrix ι ι ℝ) :
    b.moments (mix p C) f = Cᵀ*b.moments p f*C := by
  ext i j
  rw [Matrix.mul_assoc,Matrix.mul_apply]
  have hi (k l : ι) :
      Integrable (fun x => p k x*C k i * (p l x*C l j) * f x) b.μ := b.ok (by fun_prop)
  change (∫ x, (∑ k, p k x*C k i)*(∑ l, p l x*C l j)*f x ∂b.μ) = _
  simp only [Finset.sum_mul,Finset.mul_sum]
  conv_lhs => enter [2, x]; rw [Finset.sum_comm]
  rw [integral_finset_sum _ (fun k _ => integrable_finset_sum _ (fun l _ => hi k l))]
  apply Finset.sum_congr rfl
  intro k _
  rw [integral_finset_sum _ (fun l _ => hi k l),Matrix.mul_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  simp only [transpose_apply,moments,Matrix.of_apply,← integral_mul_const,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  ring

theorem positive {p : ι → ℝ → ℝ} (hp : ∀ i, Continuous (p i)) :
    (b.mass p).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg (b.symmetric _ _) ?_
  intro v
  by_cases h : Nonempty ι
  · obtain ⟨i⟩ := h
    let C : Matrix ι ι ℝ := Matrix.of fun k _ => v k
    have hc := congrArg (fun M => M i i) (b.change_frame hp (f := fun _ => 1) continuous_const C)
    change (∫ x, mix p C i x * mix p C i x * 1 ∂b.μ) = (Cᵀ*b.mass p*C) i i at hc
    have he : 0 ≤ (Cᵀ*b.mass p*C) i i := by
      rw [← hc]
      exact integral_nonneg fun x => mul_nonneg (mul_self_nonneg _) zero_le_one
    rw [Matrix.mul_assoc,Matrix.mul_apply] at he
    simpa only [C,transpose_apply, Matrix.of_apply, Matrix.mul_apply,star_trivial,
      dotProduct,mulVec] using he
  · letI := not_nonempty_iff.mp h
    simp [dotProduct]

theorem normalized {p : ι → ℝ → ℝ} (hp : ∀ i, Continuous (p i))
    (hdet : (b.mass p).det ≠ 0) {f : ℝ → ℝ} (hf : Continuous f) :
    ∃ (C : Matrix ι ι ℝ) (m : ι → ℝ), b.mass (mix p C) = 1 ∧
      b.moments (mix p C) f = diagonal m := by
  have hh : (b.mass p).PosDef :=
    (b.positive hp).posDef_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2
      (isUnit_iff_ne_zero.2 hdet))
  obtain ⟨C,m,h0,h1⟩ := simultaneous hh (b.symmetric p f)
  refine ⟨C,m,?_,?_⟩
  · rw [mass,b.change_frame hp continuous_const]; exact h0
  · rw [b.change_frame hp hf]; exact h1

end Band

#print axioms Band.ok
#print axioms Band.mix_cont
#print axioms Band.symmetric
#print axioms Band.change_frame
#print axioms Band.positive
#print axioms Band.normalized
end SixBirdsBH.Replica.Gravitational.PacketSpread
