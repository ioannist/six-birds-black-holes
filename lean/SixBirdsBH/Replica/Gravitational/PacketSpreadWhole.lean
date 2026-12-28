import SixBirdsBH.Replica.Gravitational.PacketSpreadFinite
import SixBirdsBH.Replica.Gravitational.PacketSpreadNative
import SixBirdsBH.Replica.Gravitational.PacketSpreadRange

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.PacketSpread
open Matrix MeasureTheory Set Filter
open scoped ENNReal Topology Matrix BigOperators
set_option maxHeartbeats 1300000

open CanonicalPacketFrame CanonicalPacketTilt BohrThermalEmissionContinuumReturn

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem finite_variance (b : Band) {p : ι → ℝ → ℝ} (hp : ∀ i, Continuous (p i))
    [IsProbabilityMeasure (b.gas p)] {f : ℝ → ℝ} (hf : Continuous f)
    {R : ℝ} (hR : ∀ x, f x ∈ Icc 0 R) :
    let L (x : ι → ℝ) := ∑ i, f (x i)
    var (b.gas p) L ≤ R * ∫ x, L x ∂b.gas p := by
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
  exact (A.upper hR).trans_eq (congrArg (R*·) hm.symm)

variable {q t : ℝ} {M : ℕ}

theorem native_cont (q : ℝ) (M : ℕ) (j : Fin 8) :
    Continuous (observed (M := M) q j) :=
  continuous_finset_sum _ (fun i _ => (test_cont q j).comp (continuous_apply i))

theorem native_integrable (h0 : 0 < q) (h1 : q < 1) (hm : 0 < M)
    {G : (Fin M → ℝ) → ℝ} (hG : Continuous G) :
    Integrable G (nativeWallLaw q M) := by
  haveI hp := native_wall_probability h0 h1 hm
  rw [← whole_box] at hp ⊢
  exact Band.finite_mark _ _ hG

theorem native_variance (h0 : 0 < q) (h1 : q < 1) (hm : 0 < M) (j : Fin 8) :
    var (nativeWallLaw q M) (observed q j) ≤ bound * ∫ x, observed q j x ∂nativeWallLaw q M := by
  haveI hp := native_wall_probability h0 h1 hm
  rw [← whole_box] at hp ⊢
  exact finite_variance _ (roots_cont h0 h1 M) (test_cont q j) (test_range q j)

theorem native_spread (h0 : 0 < q) (h1 : q < 1) (hm : 0 < M) (j : Fin 8)
    (ht : |t| * bound ≤ 1) :
    (∫ x, Real.exp (t*centered (nativeWallLaw q M) (observed q j) x) ∂nativeWallLaw q M) ≤
      Real.exp (t^2*var (nativeWallLaw q M) (observed q j)) := by
  haveI hp := native_wall_probability h0 h1 hm
  rw [← whole_box] at hp ⊢
  exact finite_spread _ (roots_cont h0 h1 M) (test_cont q j) (test_range q j) ht

#print axioms finite_variance
#print axioms native_cont
#print axioms native_integrable
#print axioms native_variance
#print axioms native_spread
end SixBirdsBH.Replica.Gravitational.PacketSpread
