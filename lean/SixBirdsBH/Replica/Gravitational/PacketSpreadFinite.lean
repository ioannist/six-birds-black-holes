import SixBirdsBH.Replica.Gravitational.PacketSpreadLaw
import SixBirdsBH.Replica.Gravitational.PacketSpreadMoments
import SixBirdsBH.Replica.Gravitational.PacketSpreadTilt

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.PacketSpread
open Matrix MeasureTheory Set Filter
open scoped ENNReal Topology Matrix BigOperators
set_option maxHeartbeats 1300000

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def centered {X : Type*} [MeasurableSpace X] (μ : Measure X) (L : X → ℝ) (x : X) :=
  L x - ∫ y, L y ∂μ

def var {X : Type*} [MeasurableSpace X] (μ : Measure X) (L : X → ℝ) :=
  ∫ x, (centered μ L x)^2 ∂μ

theorem finite_spread (b : Band) {p : ι → ℝ → ℝ} (hp : ∀ i, Continuous (p i))
    [IsProbabilityMeasure (b.gas p)] {f : ℝ → ℝ} (hf : Continuous f)
    {t R : ℝ} (hR : ∀ x, f x ∈ Icc 0 R) (ht : |t| * R ≤ 1) :
    let L (x : ι → ℝ) := ∑ i, f (x i)
    (∫ x, Real.exp (t*centered (b.gas p) L x) ∂b.gas p) ≤
      Real.exp (t^2*var (b.gas p) L) := by
  obtain ⟨A,hf',he⟩ := b.chart hp hf
  subst f
  intro L
  let c : ℝ := (Fintype.card ι).factorial
  have hc : 0 < c := by unfold c; positivity
  have hm : (∫ x, A.statistic x ∂b.gas p) = A.center := by
    have hu := he (fun x => A.statistic x-A.center)
    rw [A.mean, integral_sub (b.finite_mark p A.total_cont) (integrable_const _),
      integral_const,probReal_univ,one_smul] at hu
    exact sub_eq_zero.1 ((mul_eq_zero.1 hu).resolve_left hc.ne')
  have hh (x : ι → ℝ) : centered (b.gas p) L x = A.statistic x - A.center := by
    change A.statistic x - (∫ z, A.statistic z ∂b.gas p) = _
    rw [hm]
  have hv : var (b.gas p) L = A.spread := by
    apply mul_left_cancel₀ hc.ne'
    unfold var
    simp_rw [hh]
    exact (he _).trans A.variance
  rw [hv]
  apply (mul_le_mul_iff_right₀ hc).1
  unfold c
  rw [he]
  simp_rw [hh,A.tilt_sq]
  rw [normalization A.b (A.tilt_cont t)]
  exact mul_le_mul_of_nonneg_left (A.tilt_cost hR ht) hc.le

#print axioms finite_spread
end SixBirdsBH.Replica.Gravitational.PacketSpread
